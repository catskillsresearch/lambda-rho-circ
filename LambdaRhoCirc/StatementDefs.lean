module

public import LambdaRhoCirc.Quantum.PauliLemmas
public import LambdaRhoCirc.Semantics.Reduction
public import LambdaRhoCirc.Semantics.Typing
public import LambdaRhoCirc.Semantics.Values
public import LambdaRhoCirc.Semantics.Denotational
public import LambdaRhoCirc.Semantics.Repaired.Denotational
public import LambdaRhoCirc.Semantics.SubstitutionLemma

/-!
# Statement definitions used by the library

The definitions that occur in the Palomar challenge statements live here for
the library. The library modules that used to declare them import this module.
The Palomar Challenge, `LambdaRhoCircComparator/Challenge.lean`, imports only
Mathlib and contains its own copies of these definitions. Readers should audit
the definitions in the pinned Challenge. The comparator checks that those
copies agree with the definitions used by the Solution.
-/

@[expose] public section

open Matrix
open scoped Kronecker Classical ComplexOrder ComplexConjugate BigOperators

namespace LambdaRhoCirc

/-- The leading qubit of an `(n+1)`-qubit index, in the high bits. -/
theorem succPow (n : Nat) : 2 ^ (n + 1) = 2 ^ (1 + n) :=
  congrArg (fun k => 2 ^ k) (Nat.add_comm n 1)

/-- Split an `(n+1)`-qubit basis index into the leading qubit and the rest. -/
def succIndexEquiv (n : Nat) : Qubit (n + 1) ≃ Fin 2 × Qubit n where
  toFun i := (prodIndexEquiv 1 n).symm (i.cast (succPow n))
  invFun p := ((prodIndexEquiv 1 n) p).cast (succPow n).symm
  left_inv i := by
    simp [Fin.cast_cast]
  right_inv p := by
    simp [Fin.cast_cast]

/-- The matrix reconstructed from one combined-decomposition summand.
The factors are tensored in list order, matching `kronFun`. -/
noncomputable def combinedMatrix (n : Nat) (factors : List (Op 1)) : Op n :=
  if h : factors.length = n then
    kronFun n fun i => factors[i.1]'(by simp [h])
  else
    0

/-- The matrix reconstructed by the combined decomposition of `ρ`. -/
noncomputable def reconstructed (n : Nat) (ρ : Op n) : Op n :=
  ((combinedDecomposition n ρ).map fun p => (p.1 : ℂ) • combinedMatrix n p.2).sum

/-- Partial trace over the first (leading) qubit of an `(n + 1)`-qubit
operator, Section 5.1. -/
noncomputable def partialTrace1 {n : Nat} (ρ : Op (n + 1)) : Op n :=
  Matrix.of fun i j =>
    ∑ a : Fin 2,
      ρ ((succIndexEquiv n).symm (a, i)) ((succIndexEquiv n).symm (a, j))

/-- The two-qubit Bell state `β_00 = |Φ^+⟩⟨Φ^+|`, Example 5.1. -/
noncomputable def bell00 : Op 2 :=
  Matrix.of fun i j =>
    if (i.val = 0 ∨ i.val = 3) ∧ (j.val = 0 ∨ j.val = 3) then (1 / ((2 : ℕ) : ℂ)) else 0

/-- A de Bruijn index is free when no enclosing binder captures it. -/
inductive Free : Nat → Term → Prop where
  | var (i : Nat) : Free i (.var i)
  | lam {A B : Ty} {body : Term} {i : Nat} :
      Free (i + 1) body → Free i (.lam A B body)
  | appL {fn arg : Term} {i : Nat} : Free i fn → Free i (.app fn arg)
  | appR {fn arg : Term} {i : Nat} : Free i arg → Free i (.app fn arg)
  | unitary {m : Nat} {U : Op m} {t : Term} {i : Nat} :
      Free i t → Free i (.unitary m U t)
  | meas {m : Nat} {t : Term} {i : Nat} : Free i t → Free i (.meas m t)
  | tensorL {t r : Term} {i : Nat} : Free i t → Free i (.tensor t r)
  | tensorR {t r : Term} {i : Nat} : Free i r → Free i (.tensor t r)
  | sum {xs : List (ℝ × Term)} {p : ℝ × Term} {i : Nat} :
      p ∈ xs → Free i p.2 → Free i (.sum xs)
  | letcaseScrut {m : Nat} {scrut : Term} {branches : List Term} {i : Nat} :
      Free i scrut → Free i (.letcase m scrut branches)
  | letcaseBranch {m : Nat} {scrut : Term} {branches : List Term} {b : Term}
      {i : Nat} :
      b ∈ branches → Free (i + 1) b → Free i (.letcase m scrut branches)
  | qletSrc {n : Nat} {src body : Term} {i : Nat} :
      Free i src → Free i (.qlet n src body)
  | qletBody {n : Nat} {src body : Term} {i : Nat} :
      Free (i + n) body → Free i (.qlet n src body)

/-- Strong normalisation under the operational reduction relation `Step`. -/
def SNStep (t : Term) : Prop :=
  Acc (fun r t => Step t r) t

/-- Contexts: terms with a single hole, Definition 5.1. A hole under a binder
is filled without lifting, which is harmless because Definition 5.1 plugs in
closed terms. -/
inductive Ctx' where
  | hole : Ctx'
  | lam (A B : Ty) (body : Ctx') : Ctx'
  | appL (fn : Ctx') (arg : Term) : Ctx'
  | appR (fn : Term) (arg : Ctx') : Ctx'
  | unitary (m : Nat) (U : Op m) (t : Ctx') : Ctx'
  | meas (m : Nat) (t : Ctx') : Ctx'
  | tensorL (t : Ctx') (r : Term) : Ctx'
  | tensorR (t : Term) (r : Ctx') : Ctx'
  | sumAt (pref : List (ℝ × Term)) (p : ℝ) (t : Ctx') (suff : List (ℝ × Term)) : Ctx'
  | letcaseScrut (m : Nat) (scrut : Ctx') (branches : List Term) : Ctx'
  | letcaseBranch (m : Nat) (scrut : Term) (pref : List Term) (b : Ctx') (suff : List Term) : Ctx'
  | qletSrc (n : Nat) (src : Ctx') (body : Term) : Ctx'
  | qletBody (n : Nat) (src : Term) (body : Ctx') : Ctx'

/-- Plug a term into the hole. -/
def Ctx'.plug : Ctx' → Term → Term
  | .hole, t => t
  | .lam A B body, t => .lam A B (body.plug t)
  | .appL fn arg, t => .app (fn.plug t) arg
  | .appR fn arg, t => .app fn (arg.plug t)
  | .unitary m U s, t => .unitary m U (s.plug t)
  | .meas m s, t => .meas m (s.plug t)
  | .tensorL s r, t => .tensor (s.plug t) r
  | .tensorR s r, t => .tensor s (r.plug t)
  | .sumAt pref p s suff, t => .sum (pref ++ (p, s.plug t) :: suff)
  | .letcaseScrut m s bs, t => .letcase m (s.plug t) bs
  | .letcaseBranch m s pref b suff, t => .letcase m s (pref ++ b.plug t :: suff)
  | .qletSrc n s body, t => .qlet n (s.plug t) body
  | .qletBody n s body, t => .qlet n s (body.plug t)

/-- Replace the hole by the variable `k`, lifting under binders. Used to type
the context: `[·] : A ⊢ C : n`. -/
def Ctx'.fillVar : Ctx' → Nat → Term
  | .hole, k => .var k
  | .lam A B body, k => .lam A B (body.fillVar (k + 1))
  | .appL fn arg, k => .app (fn.fillVar k) arg
  | .appR fn arg, k => .app fn (arg.fillVar k)
  | .unitary m U s, k => .unitary m U (s.fillVar k)
  | .meas m s, k => .meas m (s.fillVar k)
  | .tensorL s r, k => .tensor (s.fillVar k) r
  | .tensorR s r, k => .tensor s (r.fillVar k)
  | .sumAt pref p s suff, k => .sum (pref ++ (p, s.fillVar k) :: suff)
  | .letcaseScrut m s bs, k => .letcase m (s.fillVar k) bs
  | .letcaseBranch m s pref b suff, k => .letcase m s (pref ++ b.fillVar (k + 1) :: suff)
  | .qletSrc n s body, k => .qlet n (s.fillVar k) body
  | .qletBody n s body, k => .qlet n s (body.fillVar (k + n))

/-- Observational equivalence, Definition 5.1. -/
def ObsEq (A : Ty) (t r : Term) : Prop :=
  ∀ (C : Ctx') (n : Nat),
    Typing (Ctx.single A) (C.fillVar 0) (.dens n) →
    ∃ (k : Nat) (ρ : Op k), IsDensity ρ ∧
      Steps (C.plug t) (.dens k ρ) ∧ Steps (C.plug r) (.dens k ρ)

/-- Theorem 5.5 (Adequacy), as stated, for the original semantics. -/
def AdequacyStatement : Prop :=
  ∀ (A : Ty) (t r : Term) (θ : Env),
    Typing Ctx.empty t A → Typing Ctx.empty r A →
    denote θ t = denote θ r → ObsEq A t r

end LambdaRhoCirc

namespace LambdaRhoCirc.Repaired

/-- `θ` respects `Γ` when every used index carries a value of the declared type. -/
def Models (θ : Env) (Γ : Ctx) : Prop :=
  ∀ i A, Γ i = some A → (θ i).ty = A

/-- A matrix is unit-trace Hermitian if it is Hermitian and has trace `1`.
This class is closed under every matrix rewrite rule, including affine real
linear combinations with negative weights. -/
def IsUnitHerm {n : Nat} (ρ : Op n) : Prop :=
  ρ.IsHermitian ∧ ρ.trace = 1

/-- Non-linear typing invariant parameterised by `b : Bool`:
- `b = true` enforces `IsUnitHerm ρ` on matrix constants and
  `(xs.map Prod.fst).sum = 1` on sums, with `b = true` on nonzero-weight
  summands and `b = false` on zero-weight summands.
- `b = false` drops those scalar/matrix invariants (used inside zero-weight
  branches). -/
inductive WTyping : Bool → Ctx → Term → Ty → Prop where
  | ax {b : Bool} {Γ : Ctx} {i : Nat} {A : Ty} :
      Γ i = some A → WTyping b Γ (.var i) A
  | lolliI {b : Bool} {Γ : Ctx} {body : Term} {A B : Ty} :
      WTyping b (Ctx.cons (some A) Γ) body B →
      WTyping b Γ (.lam A B body) (.lolli A B)
  | lolliE {b : Bool} {Γ : Ctx} {fn arg : Term} {A B : Ty} :
      WTyping b Γ fn (.lolli A B) →
      WTyping b Γ arg A →
      WTyping b Γ (.app fn arg) B
  | densAx {b : Bool} {Γ : Ctx} {n : Nat} {ρ : Op n} :
      (b = true → IsUnitHerm ρ) →
      WTyping b Γ (.dens n ρ) (.dens n)
  | unitary {b : Bool} {Γ : Ctx} {m n : Nat} {U : Op m} {t : Term} :
      m ≤ n → IsUnitary U →
      WTyping b Γ t (.dens n) →
      WTyping b Γ (.unitary m U t) (.dens n)
  | meas {b : Bool} {Γ : Ctx} {m n : Nat} {t : Term} :
      m ≤ n →
      WTyping b Γ t (.dens n) →
      WTyping b Γ (.meas m t) (.meas m n)
  | tensor {b : Bool} {Γ : Ctx} {t r : Term} {n m : Nat} :
      WTyping b Γ t (.dens n) →
      WTyping b Γ r (.dens m) →
      WTyping b Γ (.tensor t r) (.dens (n + m))
  | sum {b : Bool} {Γ : Ctx} {A : Ty} {xs : List (ℝ × Term)} :
      xs ≠ [] →
      (b = true → (xs.map Prod.fst).sum = 1) →
      (∀ p ∈ xs, WTyping (b && decide (p.1 ≠ 0)) Γ p.2 A) →
      WTyping b Γ (.sum xs) A
  | letcase {b : Bool} {Γ : Ctx} {m n : Nat} {r : Term} {branches : List Term} {A : Ty} :
      branches.length = 2 ^ m →
      (∀ t ∈ branches, WTyping b (Ctx.single (.dens n)) t A) →
      WTyping b Γ r (.meas m n) →
      WTyping b Γ (.letcase m r branches) A
  | qlet {b : Bool} {Γ : Ctx} {n : Nat} {t s : Term} {A : Ty} :
      WTyping b Γ t (.dens n) →
      WTyping b (Ctx.consN n (some (.dens 1)) Γ) s A →
      WTyping b Γ (.qlet n t s) A

/-- A context `C` does not mention the hole's de Bruijn index `k` outside the
hole itself (only relevant for additive `sumAt`, where sibling summands share
the typing context). -/
def HoleFresh : Ctx' → Nat → Prop
  | .hole, _ => True
  | .lam _ _ body, k => HoleFresh body (k + 1)
  | .appL fn _, k => HoleFresh fn k
  | .appR _ arg, k => HoleFresh arg k
  | .unitary _ _ s, k => HoleFresh s k
  | .meas _ s, k => HoleFresh s k
  | .tensorL s _, k => HoleFresh s k
  | .tensorR _ r, k => HoleFresh r k
  | .sumAt pref _ s suff, k =>
      (∀ q ∈ pref, ¬ Free k q.2) ∧ HoleFresh s k ∧ (∀ q ∈ suff, ¬ Free k q.2)
  | .letcaseScrut _ s _, k => HoleFresh s k
  | .letcaseBranch _ _ _ b _, k => HoleFresh b (k + 1)
  | .qletSrc _ s _, k => HoleFresh s k
  | .qletBody n _ body, k => HoleFresh body (k + n)

/-- Observational equivalence up to unit-trace Hermitian matrix normal forms
(the natural refinement of Definition 5.1 for Section 3.4's affine real
combinations). -/
def ObsEqHerm (A : Ty) (t r : Term) : Prop :=
  ∀ (C : Ctx') (n : Nat),
    HoleFresh C 0 →
    Typing (Ctx.single A) (C.fillVar 0) (.dens n) →
    ∃ ρ : Op n, IsUnitHerm ρ ∧
      Steps (C.plug t) (.dens n ρ) ∧ Steps (C.plug r) (.dens n ρ)

end LambdaRhoCirc.Repaired

namespace LambdaRhoCirc

/-- The matrix `2 |0⟩⟨0| + (-1) |1⟩⟨1|`. -/
noncomputable def subjectReductionCounterMatrix : Op 1 :=
  weightedSum [(((2 : ℕ) : ℝ), proj0), (-1, proj1)]

/-- The closed term `2 |0⟩⟨0| + (-1) |1⟩⟨1|`. -/
noncomputable def subjectReductionCounterTerm : Term :=
  .sum [(((2 : ℕ) : ℝ), .dens 1 proj0), (-1, .dens 1 proj1)]

end LambdaRhoCirc

namespace LambdaRhoCirc.Examples

/-- The computational-basis state `|0⟩⟨0|`, the ancilla `β` of Section 6.2. -/
def ket0 : Op 1 :=
  Matrix.of fun i j => if i.val = 0 ∧ j.val = 0 then 1 else 0

/-- The computational-basis state `|1⟩⟨1|`. -/
def ket1 : Op 1 :=
  Matrix.of fun i j => if i.val = 1 ∧ j.val = 1 then 1 else 0

/-- The constant `1 / √2`. -/
noncomputable def invSqrt2 : ℂ := ((Real.sqrt ((2 : ℕ) : ℝ))⁻¹ : ℝ)

/-- The Hadamard gate. -/
noncomputable def hadamard : Op 1 :=
  Matrix.of fun i j => if i.val = 1 ∧ j.val = 1 then -invSqrt2 else invSqrt2

/-- The Pauli `X` gate. -/
noncomputable def pauliX : Op 1 := pauliMat .X

/-- The Pauli `Z` gate. -/
noncomputable def pauliZ : Op 1 := pauliMat .Z

/-- Permutation matrix of a function on basis indices: column `j` has a
single `1` in row `f j`. -/
def permOp {n : Nat} (f : Qubit n → Qubit n) : Op n :=
  Matrix.of fun i j => if i = f j then 1 else 0

/-- The bit of a basis index at position `k`, counted from the left. -/
def bit (n : Nat) (k : Nat) (i : Qubit n) : Nat :=
  i.val / 2 ^ (n - 1 - k) % 2

/-- Basis index from a list of bits, most significant first. -/
def ofBits (bs : List Nat) : Nat :=
  bs.foldl (fun acc b => 2 * acc + b) 0

/-- Controlled-NOT on basis indices: flip the second bit when the first is set. -/
def cnotIdx (j : Qubit 2) : Qubit 2 :=
  ⟨if j.val < 2 then j.val else 5 - j.val, by revert j; decide⟩

/-- The controlled-NOT gate, control on the first qubit. -/
def cnot : Op 2 := permOp cnotIdx

/-- Encoding permutation `|x, a, b⟩ ↦ |x, a ⊕ x, b ⊕ x⟩`. -/
def enc3Idx (j : Qubit 3) : Qubit 3 :=
  let x := bit 3 0 j
  let a := bit 3 1 j
  let b := bit 3 2 j
  ⟨ofBits [x, (a + x) % 2, (b + x) % 2] % 8, Nat.mod_lt _ (by decide)⟩

/-- The encoding circuit `Enc_3`. -/
def enc3 : Op 3 := permOp enc3Idx

/-- The decoding circuit `Dec_3 = Enc_3†`. -/
def dec3 : Op 3 := enc3.conjTranspose

/-- Syndrome permutation
`|a₁, a₂, c₁, c₂, c₃⟩ ↦ |a₁ ⊕ c₁ ⊕ c₂, a₂ ⊕ c₂ ⊕ c₃, c₁, c₂, c₃⟩`. -/
def synd5Idx (j : Qubit 5) : Qubit 5 :=
  let a1 := bit 5 0 j
  let a2 := bit 5 1 j
  let c1 := bit 5 2 j
  let c2 := bit 5 3 j
  let c3 := bit 5 4 j
  ⟨ofBits [(a1 + c1 + c2) % 2, (a2 + c2 + c3) % 2, c1, c2, c3] % 32,
    Nat.mod_lt _ (by decide)⟩

/-- The syndrome circuit `Synd_5`. -/
def synd5 : Op 5 := permOp synd5Idx

/-- `β₀₀`, the Bell state shared by Alice and Bob. -/
noncomputable def beta00 : Term := .dens 2 bell00

/-- `β = |0⟩⟨0|`. -/
def beta : Term := .dens 1 ket0

/-- Alice's part of teleportation, `alice : 1 ⊸ (2, 3)`. -/
noncomputable def alice : Term :=
  .lam (.dens 1) (.meas 2 3)
    (.meas 2 (.unitary 1 hadamard
      (.unitary 2 cnot (.tensor (.var 0) beta00))))

/-- A Bob branch `let q^⊗3 = y in U q₃`, optionally preceded by `X`.
The `letcase` binder `y` is index 3 under the three `let` binders, and
`q₃` is index 2. -/
noncomputable def bobBranch (pre : Option (Op 1)) (U : Option (Op 1)) : Term :=
  let q3 : Term := .var 2
  let body : Term :=
    match U with
    | none => q3
    | some V => .unitary 1 V q3
  let body : Term :=
    match pre with
    | none => body
    | some V => .unitary 1 V body
  .qlet 3 (.var 0) body

/-- Bob's part as printed in Section 6.1, with branches `I, Z, X, ZX`. -/
noncomputable def bob : Term :=
  .lam (.meas 2 3) (.dens 1)
    (.letcase 2 (.var 0)
      [bobBranch none none, bobBranch none (some pauliZ),
       bobBranch none (some pauliX), bobBranch (some pauliX) (some pauliZ)])

/-- Bob's part with the standard branch order `I, X, Z, ZX`. -/
noncomputable def bobStd : Term :=
  .lam (.meas 2 3) (.dens 1)
    (.letcase 2 (.var 0)
      [bobBranch none none, bobBranch none (some pauliX),
       bobBranch none (some pauliZ), bobBranch (some pauliX) (some pauliZ)])

/-- `teleport = λx. bob (alice x)`, as printed. -/
noncomputable def teleport : Term :=
  .lam (.dens 1) (.dens 1) (.app bob (.app alice (.var 0)))

/-- `teleport` with the standard branch order. -/
noncomputable def teleportStd : Term :=
  .lam (.dens 1) (.dens 1) (.app bobStd (.app alice (.var 0)))

/-- `encode = λx. Enc₃ (x ⊗ β ⊗ β)`. -/
noncomputable def encode : Term :=
  .lam (.dens 1) (.dens 3)
    (.unitary 3 enc3 (.tensor (.tensor (.var 0) beta) beta))

/-- A correction branch `let q^⊗5 = z in c₃ ⊗ c₄ ⊗ c₅`, where the optional
arguments say which of the three code qubits receives `X`. Under the five
`let` binders, `q₃, q₄, q₅` are indices 2, 3, 4. -/
noncomputable def corrBranch (x3 x4 x5 : Bool) : Term :=
  let corr (b : Bool) (i : Nat) : Term :=
    if b then .unitary 1 pauliX (.var i) else .var i
  .qlet 5 (.var 0) (.tensor (.tensor (corr x3 2) (corr x4 3)) (corr x5 4))

/-- `correct`, with the standard syndrome-to-branch assignment. -/
noncomputable def correct : Term :=
  .lam (.dens 3) (.dens 3)
    (.letcase 2
      (.meas 2 (.unitary 5 synd5 (.tensor (.tensor beta beta) (.var 0))))
      [corrBranch false false false, corrBranch false false true,
       corrBranch true false false, corrBranch false true false])

/-- `decode = λw. let q^⊗3 = Dec₃ w in q₁`. -/
noncomputable def decode : Term :=
  .lam (.dens 3) (.dens 1) (.qlet 3 (.unitary 3 dec3 (.var 0)) (.var 0))

/-- `bitflip = λx. decode (correct (encode x))`. -/
noncomputable def bitflip : Term :=
  .lam (.dens 1) (.dens 1)
    (.app decode (.app correct (.app encode (.var 0))))

end LambdaRhoCirc.Examples

namespace LambdaRhoCirc.Circuit

/-- Dynamic circuits. `measureCase m c bs` measures the leading `m` qubits
of `c` and selects branch `bs[i]` on outcome `i`; `split n c b` binds the
`n` single-qubit factors of the combined decomposition of `c` in `b`. -/
inductive Circ where
  | var (i : Nat) : Circ
  | prep (n : Nat) (ρ : Op n) : Circ
  | gate (m : Nat) (U : Op m) (c : Circ) : Circ
  | tensor (c d : Circ) : Circ
  | mix (xs : List (ℝ × Circ)) : Circ
  | measureCase (m : Nat) (c : Circ) (branches : List Circ) : Circ
  | measureTag (m : Nat) (c : Circ) : Circ
  | split (n : Nat) (c body : Circ) : Circ

/-! ## Lifting and substitution on circuits -/

def Circ.liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => ρ i + 1

def Circ.liftRenN : Nat → (Nat → Nat) → Nat → Nat
  | 0, ρ => ρ
  | n + 1, ρ => Circ.liftRen (Circ.liftRenN n ρ)

mutual
  def Circ.rename (ρ : Nat → Nat) : Circ → Circ
    | .var i => .var (ρ i)
    | .prep n σ => .prep n σ
    | .measureTag m c => .measureTag m (Circ.rename ρ c)
    | .gate m U c => .gate m U (Circ.rename ρ c)
    | .tensor c d => .tensor (Circ.rename ρ c) (Circ.rename ρ d)
    | .mix xs => .mix (Circ.renameSum ρ xs)
    | .measureCase m c bs =>
        .measureCase m (Circ.rename ρ c) (Circ.renameList (Circ.liftRen ρ) bs)
    | .split n c b => .split n (Circ.rename ρ c) (Circ.rename (Circ.liftRenN n ρ) b)

  def Circ.renameList (ρ : Nat → Nat) : List Circ → List Circ
    | [] => []
    | c :: cs => Circ.rename ρ c :: Circ.renameList ρ cs

  def Circ.renameSum (ρ : Nat → Nat) : List (ℝ × Circ) → List (ℝ × Circ)
    | [] => []
    | p :: ps => (p.1, Circ.rename ρ p.2) :: Circ.renameSum ρ ps
end

def Circ.lift (c : Circ) : Circ := Circ.rename Nat.succ c

def Circ.liftN (n : Nat) (c : Circ) : Circ := Circ.rename (· + n) c

def Circ.liftSubst (σ : Nat → Circ) : Nat → Circ
  | 0 => .var 0
  | i + 1 => Circ.lift (σ i)

def Circ.liftSubstN : Nat → (Nat → Circ) → Nat → Circ
  | 0, σ => σ
  | n + 1, σ => Circ.liftSubst (Circ.liftSubstN n σ)

mutual
  def Circ.subst (σ : Nat → Circ) : Circ → Circ
    | .var i => σ i
    | .prep n ρ => .prep n ρ
    | .measureTag m c => .measureTag m (Circ.subst σ c)
    | .gate m U c => .gate m U (Circ.subst σ c)
    | .tensor c d => .tensor (Circ.subst σ c) (Circ.subst σ d)
    | .mix xs => .mix (Circ.substSum σ xs)
    | .measureCase m c bs =>
        .measureCase m (Circ.subst σ c) (Circ.substList (Circ.liftSubst σ) bs)
    | .split n c b => .split n (Circ.subst σ c) (Circ.subst (Circ.liftSubstN n σ) b)

  def Circ.substList (σ : Nat → Circ) : List Circ → List Circ
    | [] => []
    | c :: cs => Circ.subst σ c :: Circ.substList σ cs

  def Circ.substSum (σ : Nat → Circ) : List (ℝ × Circ) → List (ℝ × Circ)
    | [] => []
    | p :: ps => (p.1, Circ.subst σ p.2) :: Circ.substSum σ ps
end

/-- Substitute `r` for index `0`. -/
def Circ.subst0 (r : Circ) : Nat → Circ
  | 0 => r
  | i + 1 => .var i

/-- Substitute `rs` for indices `0, …, rs.length - 1`. -/
def Circ.substMany (rs : List Circ) (i : Nat) : Circ :=
  if h : i < rs.length then rs[i] else .var (i - rs.length)

/-! ## Circuit semantics -/

/-- Scale a semantic value by a real coefficient. -/
noncomputable def scaleVal (p : ℝ) : Repaired.Val → Repaired.Val
  | ⟨.dens n, ρ⟩ => ⟨.dens n, (p : ℂ) • ρ⟩
  | ⟨.meas m n, μ⟩ => ⟨.meas m n, p • μ⟩
  | v => v

/-- Add two semantic values of the same kind. -/
noncomputable def addVal : Repaired.Val → Repaired.Val → Repaired.Val
  | ⟨.dens n, ρ⟩, ⟨.dens k, σ⟩ =>
      if h : k = n then ⟨.dens n, ρ + castOp h σ⟩ else ⟨.dens n, ρ⟩
  | ⟨.meas m n, μ⟩, ⟨.meas _ k, ν⟩ =>
      if h : k = n then ⟨.meas m n, μ + Finsupp.mapDomain (castOp h) ν⟩
      else ⟨.meas m n, μ⟩
  | v, _ => v

/-- Weighted sum of semantic values, `none` for the empty sum. -/
noncomputable def valMix : List (ℝ × Repaired.Val) → Option Repaired.Val
  | [] => none
  | (p, v) :: rest =>
      match valMix rest with
      | none => some (scaleVal p v)
      | some w => some (addVal (scaleVal p v) w)

/-- Weighted sum of density-matrix values. -/
noncomputable def densMix (xs : List (ℝ × Repaired.Val)) : Repaired.Val :=
  (valMix xs).getD Repaired.defaultVal

mutual
  /-- Born-weighted sum of the branches, starting at outcome index `i`. -/
  noncomputable def branchFold (θ : Repaired.Env) (m n : Nat) (ρ : Op n) :
      List Circ → Nat → Option Repaired.Val
    | [], _ => none
    | b :: bs, i =>
        let π := padProj m n ⟨i % (2 ^ m), Nat.mod_lt _ (Nat.pow_pos Nat.zero_lt_two)⟩
        let p := bornProb π ρ
        let v := Circ.run (θ.cons ⟨.dens n, postMeas π ρ⟩) b
        match branchFold θ m n ρ bs (i + 1) with
        | none => some (scaleVal p v)
        | some w => some (addVal (scaleVal p v) w)

  /-- Semantics of a circuit, as a repaired semantic value. -/
  noncomputable def Circ.run (θ : Repaired.Env) : Circ → Repaired.Val
    | .var i => θ i
    | .prep n ρ => ⟨.dens n, ρ⟩
    | .measureTag m c =>
        Option.casesOn (Circ.run θ c).asDens Repaired.defaultVal fun s =>
          if m ≤ s.1 then ⟨.meas m s.1, Finsupp.single s.2 (1 : ℝ)⟩ else Repaired.defaultVal
    | .gate m U c =>
        Option.casesOn (Circ.run θ c).asDens Repaired.defaultVal fun s =>
          if h : m ≤ s.1 then ⟨.dens s.1, evolve (padRight h U) s.2⟩ else Repaired.defaultVal
    | .tensor c d =>
        Option.casesOn (Circ.run θ c).asDens Repaired.defaultVal fun s₁ =>
          Option.casesOn (Circ.run θ d).asDens Repaired.defaultVal fun s₂ =>
            ⟨.dens (s₁.1 + s₂.1), kronOp s₁.2 s₂.2⟩
    | .mix xs => Circ.runMix θ xs
    | .measureCase m c bs =>
        match Circ.run θ c with
        | ⟨.lolli _ _, _⟩ => Repaired.defaultVal
        | ⟨.meas m' n, μ⟩ =>
            if m' = m then
              match μ.support.toList with
              | [] =>
                  -- The zero combination: read the result type off the branches.
                  scaleVal 0 ((branchFold θ m n 0 bs 0).getD Repaired.defaultVal)
              | ρ :: ρs =>
                  (valMix ((ρ :: ρs).map fun ρ =>
                    (μ ρ, (branchFold θ m n ρ bs 0).getD Repaired.defaultVal))).getD
                    Repaired.defaultVal
            else Repaired.defaultVal
        | ⟨.dens n, ρ⟩ =>
            (branchFold θ m n ρ bs 0).getD Repaired.defaultVal
    | .split n c b =>
        Option.casesOn (Circ.run θ c).asDens Repaired.defaultVal fun s =>
          if h : s.1 = n then
            let ρn := castOp h s.2
            densMix ((combinedDecomposition n ρn).map fun p =>
              (p.1, Circ.run (θ.consList (p.2.map fun σ => ⟨.dens 1, σ⟩)) b))
          else Repaired.defaultVal

  noncomputable def Circ.runMix (θ : Repaired.Env) : List (ℝ × Circ) → Repaired.Val
    | [] => Repaired.defaultVal
    | p :: ps =>
        match ps with
        | [] => scaleVal p.1 (Circ.run θ p.2)
        | _ :: _ => addVal (scaleVal p.1 (Circ.run θ p.2)) (Circ.runMix θ ps)
end

/-- One step of host-side evaluation in function position. The result is a
one-step reduct of the input, so the host follows the operational rules of
the calculus: beta, distributivity of application over sums, the
`letcase` and `let` rules, and congruence in function position. -/
noncomputable def hostStep : Nat → Term → Option Term
  | 0, _ => none
  | fuel' + 1, t =>
    match t with
    | .app g b =>
        match g with
        | .lam _ _ body => some (Term.subst (Term.subst0 b) body)
        | .sum xs => some (.sum (xs.map fun p => (p.1, .app p.2 b)))
        | _ => (hostStep fuel' g).map fun g' => .app g' b
    | .unitary m U u =>
        match u with
        | .dens n ρ =>
            if h : m ≤ n then some (.dens n (evolve (padRight h U) ρ))
            else (hostStep fuel' u).map fun u' => .unitary m U u'
        | _ => (hostStep fuel' u).map fun u' => .unitary m U u'
    | .meas m u => (hostStep fuel' u).map fun u' => .meas m u'
    | .tensor u r =>
        match u, r with
        | .dens n ρ, .dens k σ => some (.dens (n + k) (kronOp ρ σ))
        | _, _ =>
          match hostStep fuel' u with
          | some u' => some (.tensor u' r)
          | none => (hostStep fuel' r).map fun r' => .tensor u r'
    | .letcase m scrut bs =>
        match scrut with
        | .meas m₂ (.dens n ρ) =>
            if m₂ = m then
              if h : m ≤ n then
                if bs.length = 2 ^ m then
                  some (.sum ((List.finRange (2 ^ m)).map fun i =>
                    let π := padRight h (basisProj m i)
                    let p := bornProb π ρ
                    let ρi := postMeas π ρ
                    (p, Term.subst (Term.subst0 (.dens n ρi))
                      (bs.getD i.val (.dens n ρi)))))
                else none
              else none
            else (hostStep fuel' scrut).map fun s' => .letcase m s' bs
        | .sum xs =>
            if xs ≠ [] ∧ (xs.map Prod.snd).Nodup ∧ ∀ p ∈ xs, HatValue p.2 then
              some (.sum (xs.map fun p => (p.1, .letcase m p.2 bs)))
            else (hostStep fuel' scrut).map fun s' => .letcase m s' bs
        | _ => (hostStep fuel' scrut).map fun s' => .letcase m s' bs
    | .qlet n src body =>
        match src with
        | .dens n' ρ =>
            if h : n' = n then
              some (.sum ((combinedDecomposition n (castOp h ρ)).map fun p =>
                (p.1, Term.subst (Term.substMany (p.2.map fun σ => .dens 1 σ)) body)))
            else (hostStep fuel' src).map fun s' => .qlet n s' body
        | _ => (hostStep fuel' src).map fun s' => .qlet n s' body
    | _ => none

mutual
  /-- Translate a term to a circuit. Beta redexes and function-position
  redexes are evaluated on the classical host, following the blueprint;
  the remaining constructs are translated structurally. Bound variables of
  `letcase` and `let` become circuit variables. `none` means the host
  evaluation ran out of fuel or reached a term outside the circuit
  fragment. -/
  noncomputable def toCircuit : Nat → Term → Option Circ
    | 0, _ => none
    | fuel' + 1, t =>
      match t with
      | .var i => some (.var i)
      | .lam _ _ _ => none
      | .app f a =>
          match f with
          | .lam _ _ body => toCircuit fuel' (Term.subst (Term.subst0 a) body)
          | .sum xs => toCircuit fuel' (.sum (xs.map fun p => (p.1, .app p.2 a)))
          | _ =>
            Option.casesOn (hostStep fuel' f) none fun f' => toCircuit fuel' (.app f' a)
      | .dens n ρ => some (.prep n ρ)
      | .unitary m U u => (toCircuit fuel' u).map fun c => .gate m U c
      | .meas m u => (toCircuit fuel' u).map fun c => .measureTag m c
      | .tensor u r =>
          match toCircuit fuel' u, toCircuit fuel' r with
          | some c, some d => some (.tensor c d)
          | none, _ => none
          | some _, none => none
      | .sum xs => (toCircuitSum fuel' xs).map fun cs => .mix cs
      | .letcase m scrut bs =>
          match toCircuit fuel' scrut, toCircuitBranches fuel' bs with
          | some c, some cs => some (.measureCase m c cs)
          | none, _ => none
          | some _, none => none
      | .qlet n src body =>
          match toCircuit fuel' src, toCircuit fuel' body with
          | some c, some b => some (.split n c b)
          | none, _ => none
          | some _, none => none

  noncomputable def toCircuitSum : Nat → List (ℝ × Term) → Option (List (ℝ × Circ))
    | _, [] => some []
    | 0, _ :: _ => none
    | fuel' + 1, p :: ps =>
        match toCircuit fuel' p.2, toCircuitSum fuel' ps with
        | some c, some cs => some ((p.1, c) :: cs)
        | none, _ => none
        | some _, none => none

  noncomputable def toCircuitBranches : Nat → List Term → Option (List Circ)
    | _, [] => some []
    | 0, _ :: _ => none
    | fuel' + 1, b :: bs =>
        match toCircuit fuel' b, toCircuitBranches fuel' bs with
        | some c, some cs => some (c :: cs)
        | none, _ => none
        | some _, none => none
end

/-- Default fuel for `toCircuitClosed`. Strong normalisation guarantees that
host-side reduction terminates, but this structural bound is not proved
sufficient for every well-typed term, so totality of `toCircuitClosed` is not
claimed. -/
def toCircuitFuel (t : Term) : Nat := 2 ^ (Term.size t + 1) * (Term.size t + 1)

/-- Translate a closed term to a circuit with the default fuel. -/
noncomputable def toCircuitClosed (t : Term) : Option Circ := toCircuit (toCircuitFuel t) t

/-! ## Soundness of host evaluation -/

/-- Ground types: density matrices and measurement combinations. -/
def IsGround : Ty → Prop
  | .lolli _ _ => False
  | .meas _ _ => True
  | .dens _ => True

/-! ## Combination lemmas -/

def CorrectC (fuel : Nat) : Prop :=
  ∀ (t : Term) (c : Circ) (Γ : Ctx) (A : Ty),
    toCircuit fuel t = some c → ∀ b : Bool, Repaired.WTyping b Γ t A → IsGround A →
    ∀ θ : Repaired.Env, Repaired.Models θ Γ →
    Circ.run θ c = Repaired.denote θ t

def CorrectS (fuel : Nat) : Prop :=
  ∀ (xs : List (ℝ × Term)) (cs : List (ℝ × Circ)) (Γ : Ctx) (A : Ty),
    toCircuitSum fuel xs = some cs →
    ∀ b : Bool, (∀ p ∈ xs, Repaired.WTyping b Γ p.2 A) → IsGround A →
    ∀ θ : Repaired.Env, Repaired.Models θ Γ →
    Circ.runMix θ cs = Repaired.denoteSum θ xs

def CorrectB (fuel : Nat) : Prop :=
  ∀ (bs : List Term) (cs : List Circ) (n : Nat) (A : Ty),
    toCircuitBranches fuel bs = some cs →
    ∀ bb : Bool, (∀ b ∈ bs, Repaired.WTyping bb (Ctx.single (.dens n)) b A) → IsGround A →
    ∀ θ : Repaired.Env, ∀ ρ : Op n,
    List.Forall₂ (fun b c => Circ.run (θ.cons ⟨.dens n, ρ⟩) c =
      Repaired.denote (θ.cons ⟨.dens n, ρ⟩) b) bs cs

mutual
  /-- Translation from circuits to λρ∘ terms. -/
  def ofCircuit : Circ → Term
    | .var i => .var i
    | .prep n ρ => .dens n ρ
    | .gate m U c => .unitary m U (ofCircuit c)
    | .tensor c d => .tensor (ofCircuit c) (ofCircuit d)
    | .mix xs => .sum (ofCircuitSum xs)
    | .measureCase m c bs => .letcase m (ofCircuit c) (ofCircuitList bs)
    | .measureTag m c => .meas m (ofCircuit c)
    | .split n c b => .qlet n (ofCircuit c) (ofCircuit b)

  def ofCircuitList : List Circ → List Term
    | [] => []
    | c :: cs => ofCircuit c :: ofCircuitList cs

  def ofCircuitSum : List (ℝ × Circ) → List (ℝ × Term)
    | [] => []
    | p :: ps => (p.1, ofCircuit p.2) :: ofCircuitSum ps
end

/-- Well-formed circuits, with the type of their result. Gate side
conditions match the typing rules of λρ∘; the physical side conditions
on constants are not imposed, as in `WTyping false`. -/
inductive CTyping : Ctx → Circ → Ty → Prop where
  | var {Γ : Ctx} {i : Nat} {A : Ty} : Γ i = some A → CTyping Γ (.var i) A
  | prep {Γ : Ctx} {n : Nat} {ρ : Op n} : CTyping Γ (.prep n ρ) (.dens n)
  | gate {Γ : Ctx} {m n : Nat} {U : Op m} {c : Circ} :
      m ≤ n → IsUnitary U → CTyping Γ c (.dens n) → CTyping Γ (.gate m U c) (.dens n)
  | tensor {Γ : Ctx} {c d : Circ} {n m : Nat} :
      CTyping Γ c (.dens n) → CTyping Γ d (.dens m) → CTyping Γ (.tensor c d) (.dens (n + m))
  | mix {Γ : Ctx} {A : Ty} {xs : List (ℝ × Circ)} :
      xs ≠ [] → (∀ p ∈ xs, CTyping Γ p.2 A) → CTyping Γ (.mix xs) A
  | measureTag {Γ : Ctx} {m n : Nat} {c : Circ} :
      m ≤ n → CTyping Γ c (.dens n) → CTyping Γ (.measureTag m c) (.meas m n)
  | measureCase {Γ : Ctx} {m n : Nat} {c : Circ} {bs : List Circ} {A : Ty} :
      bs.length = 2 ^ m → CTyping Γ c (.meas m n) →
      (∀ d ∈ bs, CTyping (Ctx.single (.dens n)) d A) → CTyping Γ (.measureCase m c bs) A
  | split {Γ : Ctx} {n : Nat} {c b : Circ} {A : Ty} :
      CTyping Γ c (.dens n) → CTyping (Ctx.consN n (some (.dens 1)) Γ) b A →
      CTyping Γ (.split n c b) A

/-- Contexts whose declared types are ground. -/
def CtxGround (Γ : Ctx) : Prop := ∀ i B, Γ i = some B → IsGround B

mutual
  /-- Structural depth of a circuit. -/
  def Circ.depth : Circ → Nat
    | .var _ => 1
    | .prep _ _ => 1
    | .gate _ _ c => c.depth + 1
    | .tensor c d => max c.depth d.depth + 1
    | .mix xs => Circ.depthSum xs + 1
    | .measureCase _ c bs => max c.depth (Circ.depthList bs) + 1
    | .measureTag _ c => c.depth + 1
    | .split _ c b => max c.depth b.depth + 1
  def Circ.depthList : List Circ → Nat
    | [] => 0
    | c :: cs => max c.depth (Circ.depthList cs) + 1
  def Circ.depthSum : List (ℝ × Circ) → Nat
    | [] => 0
    | p :: ps => max p.2.depth (Circ.depthSum ps) + 1
end

mutual
  /-- Terms produced by `ofCircuit`: no application and no lambda. -/
  def NoHost : Term → Prop
    | .var _ => True
    | .lam _ _ _ => False
    | .app _ _ => False
    | .dens _ _ => True
    | .unitary _ _ t => NoHost t
    | .meas _ t => NoHost t
    | .tensor t r => NoHost t ∧ NoHost r
    | .sum xs => NoHostSum xs
    | .letcase _ s bs => NoHost s ∧ NoHostList bs
    | .qlet _ s b => NoHost s ∧ NoHost b
  def NoHostList : List Term → Prop
    | [] => True
    | t :: ts => NoHost t ∧ NoHostList ts
  def NoHostSum : List (ℝ × Term) → Prop
    | [] => True
    | p :: ps => NoHost p.2 ∧ NoHostSum ps
end

def MonoC (fuel : Nat) : Prop :=
  ∀ fuel', fuel ≤ fuel' → ∀ t c, NoHost t → toCircuit fuel t = some c → toCircuit fuel' t = some c

def MonoS (fuel : Nat) : Prop :=
  ∀ fuel', fuel ≤ fuel' → ∀ xs cs, NoHostSum xs → toCircuitSum fuel xs = some cs →
    toCircuitSum fuel' xs = some cs

def MonoB (fuel : Nat) : Prop :=
  ∀ fuel', fuel ≤ fuel' → ∀ bs cs, NoHostList bs → toCircuitBranches fuel bs = some cs →
    toCircuitBranches fuel' bs = some cs

/-- Closed ground terms that translate to a circuit. -/
structure CTerm where
  term : Term
  ty : Ty
  typed : Repaired.WTyping false Ctx.empty term ty
  ground : IsGround ty
  translates : ∃ fuel c, toCircuit fuel term = some c

/-- Closed well-formed circuits. -/
structure CCirc where
  circ : Circ
  ty : Ty
  typed : CTyping Ctx.empty circ ty
  ground : IsGround ty

def TermEq (t u : CTerm) : Prop :=
  ∀ θ, Repaired.denote θ t.term = Repaired.denote θ u.term

def CircEq (c d : CCirc) : Prop :=
  ∀ θ, Circ.run θ c.circ = Circ.run θ d.circ

mutual
  /-- A circuit is physical when every preparation is positive semidefinite
  and every mixture coefficient is nonnegative. -/
  def Circ.Physical : Circ → Prop
    | .var _ => True
    | .prep _ ρ => Matrix.PosSemidef ρ
    | .gate _ _ c => c.Physical
    | .tensor c d => c.Physical ∧ d.Physical
    | .mix xs => (∀ p ∈ xs, 0 ≤ p.1) ∧ Circ.PhysicalSum xs
    | .measureCase _ c bs => c.Physical ∧ Circ.PhysicalList bs
    | .measureTag _ c => c.Physical
    | .split _ c b => c.Physical ∧ b.Physical
  def Circ.PhysicalList : List Circ → Prop
    | [] => True
    | c :: cs => c.Physical ∧ Circ.PhysicalList cs
  def Circ.PhysicalSum : List (ℝ × Circ) → Prop
    | [] => True
    | p :: ps => p.2.Physical ∧ Circ.PhysicalSum ps
end

/-- A semantic value is physical when it is a positive semidefinite matrix,
or a measurement combination with nonnegative coefficients on positive
semidefinite matrices. -/
def PhysicalVal : Repaired.Val → Prop
  | ⟨.lolli _ _, _⟩ => False
  | ⟨.meas _ _, μ⟩ => ∀ ρ, 0 ≤ μ ρ ∧ (μ ρ ≠ 0 → Matrix.PosSemidef ρ)
  | ⟨.dens _, ρ⟩ => Matrix.PosSemidef ρ

/-- Closed ground terms of the physical fragment: they translate to a circuit
and denote a physical value in every environment. -/
structure PTerm where
  base : CTerm
  physical : ∀ θ, PhysicalVal (Repaired.denote θ base.term)

/-- Closed well-formed circuits of the physical fragment: the circuit
semantics is a physical value in every environment. -/
structure PCirc where
  base : CCirc
  physical : ∀ θ, PhysicalVal (Circ.run θ base.circ)

def PTermEq (t u : PTerm) : Prop := TermEq t.base u.base

def PCircEq (c d : PCirc) : Prop := CircEq c.base d.base

end LambdaRhoCirc.Circuit
