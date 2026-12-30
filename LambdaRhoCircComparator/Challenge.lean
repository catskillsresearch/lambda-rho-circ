module
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Data.Finsupp.Single
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
@[expose] public section
open Matrix
open scoped Kronecker Classical ComplexOrder ComplexConjugate BigOperators
namespace LambdaRhoCirc
inductive Ty where
  | dens (n : Nat) : Ty | meas (m n : Nat) : Ty | lolli (A B : Ty) : Ty
  deriving DecidableEq, Repr
namespace Ty
def WellFormed : Ty → Prop
  | dens _ => True | meas m n => m ≤ n | lolli A B => WellFormed A ∧ WellFormed B
end Ty
abbrev Qubit (n : Nat) := Fin (2 ^ n)
abbrev Op (n : Nat) := Matrix (Qubit n) (Qubit n) ℂ
def IsDensity {n : Nat} (ρ : Op n) : Prop := ρ.IsHermitian ∧ ρ.PosSemidef ∧ ρ.trace = 1
def IsUnitary {n : Nat} (U : Op n) : Prop := U.conjTranspose * U = 1
noncomputable def maximallyMixed (n : Nat) : Op n := ((((2 : ℕ) : ℂ) ^ n)⁻¹) • (1 : Op n)
def prodIndexEquiv (n m : Nat) : Qubit n × Qubit m ≃ Qubit (n + m) where
  toFun := fun ⟨i, j⟩ =>
    ⟨i.val * 2 ^ m + j.val, by
      have hi : i.val < 2 ^ n := i.isLt
      have hj : j.val < 2 ^ m := j.isLt
      have hpow : 2 ^ (n + m) = 2 ^ n * 2 ^ m := Nat.pow_add 2 n m
      have h1 : i.val * 2 ^ m + j.val < i.val * 2 ^ m + 2 ^ m :=
        Nat.add_lt_add_left hj _
      have h2 : i.val * 2 ^ m + 2 ^ m = (i.val + 1) * 2 ^ m := by
        rw [Nat.add_mul, Nat.one_mul]
      have h3 : (i.val + 1) * 2 ^ m ≤ 2 ^ n * 2 ^ m :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hi)
      calc
        i.val * 2 ^ m + j.val < (i.val + 1) * 2 ^ m := by
          rwa [← h2]
        _ ≤ 2 ^ n * 2 ^ m := h3
        _ = 2 ^ (n + m) := hpow.symm⟩
  invFun := fun k =>
    let q := 2 ^ m
    (⟨k.val / q, by
        have hk : k.val < 2 ^ (n + m) := k.isLt
        have hpow : 2 ^ (n + m) = 2 ^ n * 2 ^ m := Nat.pow_add 2 n m
        have hq : 0 < q := Nat.pow_pos (by decide : 0 < 2)
        have hk' : k.val < 2 ^ n * q := by
          simpa [q, hpow] using hk
        exact (Nat.div_lt_iff_lt_mul hq).2 hk'⟩,
      ⟨k.val % q, Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))⟩)
  left_inv := by
    intro p
    have hq : 0 < 2 ^ m := Nat.pow_pos Nat.zero_lt_two
    have hj : p.2.val < 2 ^ m := p.2.isLt
    apply Prod.ext
    · apply Fin.ext
      change (p.1.val * 2 ^ m + p.2.val) / 2 ^ m = p.1.val
      rw [Nat.mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt hj, Nat.add_zero]
    · apply Fin.ext
      change (p.1.val * 2 ^ m + p.2.val) % 2 ^ m = p.2.val
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  right_inv := by
    intro k
    apply Fin.ext
    have hq : 0 < 2 ^ m := Nat.pow_pos (by decide : 0 < 2)
    change (k.val / 2 ^ m) * 2 ^ m + k.val % 2 ^ m = k.val
    rw [Nat.mul_comm, Nat.div_add_mod]
noncomputable def kronOp {n m : Nat} (A : Op n) (B : Op m) : Op (n + m) := reindex (prodIndexEquiv n m) (prodIndexEquiv n m) (A ⊗ₖ B)
def castOp {n n' : Nat} (h : n = n') (A : Op n) : Op n' := h ▸ A
def idOp (k : Nat) : Op k := 1
noncomputable def padRight {m n : Nat} (h : m ≤ n) (U : Op m) : Op n := castOp (Nat.add_sub_of_le h) (kronOp U (idOp (n - m)))
noncomputable def evolve {n : Nat} (U ρ : Op n) : Op n := U * ρ * U.conjTranspose
def basisProj (m : Nat) (i : Qubit m) : Op m := Matrix.diagonal fun j => if j = i then (1 : ℂ) else 0
noncomputable def bornProb {n : Nat} (π ρ : Op n) : ℝ := (π.conjTranspose * π * ρ).trace.re
noncomputable def postMeas {n : Nat} (π ρ : Op n) : Op n :=
  let p := bornProb π ρ
  if p = 0 then maximallyMixed n
  else ((p : ℂ)⁻¹) • (π * ρ * π.conjTranspose)
noncomputable def weightedSum {n : Nat} (xs : List (ℝ × Op n)) : Op n := (xs.map fun p => (p.1 : ℂ) • p.2).sum
inductive Pauli where
  | I | X | Y | Z
  deriving DecidableEq, Repr
instance : Fintype Pauli where
  elems := {.I, .X, .Y, .Z}
  complete := fun x => by cases x <;> simp
noncomputable def pauliMat : Pauli → Op 1
  | .I => Matrix.of fun i j => if i = j then 1 else 0
  | .X => Matrix.of fun i j => if i = j then 0 else 1
  | .Y => Matrix.of fun i j => if i = j then 0 else if i.val = 0 then -Complex.I else Complex.I
  | .Z => Matrix.of fun i j => if i ≠ j then 0 else if i.val = 0 then 1 else -1
noncomputable def pauliProj (P : Pauli) (l : Fin 2) : Op 1 := match P, l.val with
  | .I, 0 | .Z, 0 => Matrix.of fun i j => if i.val = 0 ∧ j.val = 0 then 1 else 0
  | .I, _ | .Z, _ => Matrix.of fun i j => if i.val = 1 ∧ j.val = 1 then 1 else 0
  | .X, 0 => Matrix.of fun _ _ => (1 / ((2 : ℕ) : ℂ))
  | .X, _ => Matrix.of fun i j => if i = j then (1 / ((2 : ℕ) : ℂ)) else (-1 / ((2 : ℕ) : ℂ))
  | .Y, 0 => Matrix.of fun i j => if i = j then (1 / ((2 : ℕ) : ℂ)) else if i.val = 0 then -Complex.I / ((2 : ℕ) : ℂ) else Complex.I / ((2 : ℕ) : ℂ)
  | .Y, _ => Matrix.of fun i j => if i = j then (1 / ((2 : ℕ) : ℂ)) else if i.val = 0 then Complex.I / ((2 : ℕ) : ℂ) else -Complex.I / ((2 : ℕ) : ℂ)
def pauliEig (P : Pauli) (l : Fin 2) : ℝ := match P with
  | .I => 1
  | _ => if l.val = 0 then 1 else -1
noncomputable def pauliCoeff {n : Nat} (P ρ : Op n) : ℝ := ((P * ρ).trace.re) / (((2 : ℕ) : ℝ) ^ n)
def castSuccOp (n : Nat) (A : Op (1 + n)) : Op (n + 1) := castOp (Nat.add_comm 1 n) A
noncomputable def kronFun : (n : Nat) → (Fin n → Op 1) → Op n
  | 0, _ => (1 : Op 0) | n + 1, f => castSuccOp n (kronOp (f 0) (kronFun n fun i => f i.succ))
noncomputable def pauliStringOp (n : Nat) (s : Fin n → Pauli) : Op n := kronFun n fun k => pauliMat (s k)
noncomputable def projStringOp (n : Nat) (s : Fin n → Pauli) (ls : Fin n → Fin 2) : Op n := kronFun n fun k => pauliProj (s k) (ls k)
noncomputable def eigProdFun (n : Nat) (s : Fin n → Pauli) (ls : Fin n → Fin 2) : ℝ := ∏ k : Fin n, pauliEig (s k) (ls k)
noncomputable def combinedFactors (n : Nat) (s : Fin n → Pauli) (ls : Fin n → Fin 2) : List (Op 1) := List.ofFn fun k => pauliProj (s k) (ls k)
def pauliList : List Pauli := [.I, .X, .Y, .Z]
def bitList : List (Fin 2) := [0, 1]
def allPauliStrings : (n : Nat) → List (Fin n → Pauli)
  | 0 => [Fin.elim0] | n + 1 => pauliList.flatMap fun P => (allPauliStrings n).map (Fin.cons P)
def allChoices : (n : Nat) → List (Fin n → Fin 2)
  | 0 => [Fin.elim0] | n + 1 => bitList.flatMap fun l => (allChoices n).map (Fin.cons l)
noncomputable def combinedDecomposition (n : Nat) (ρ : Op n) : List (ℝ × List (Op 1)) := (allPauliStrings n).flatMap fun s => (allChoices n).map fun ls =>
      let α := pauliCoeff (pauliStringOp n s) ρ
      (α * eigProdFun n s ls, combinedFactors n s ls)
noncomputable def proj0 : Op 1 := Matrix.of fun i j => if i.val = 0 ∧ j.val = 0 then 1 else 0
noncomputable def proj1 : Op 1 := Matrix.of fun i j => if i.val = 1 ∧ j.val = 1 then 1 else 0
inductive Term where
  | var (i : Nat) : Term | lam (A B : Ty) (body : Term) : Term | app (fn arg : Term) : Term | dens (n : Nat) (ρ : Op n) : Term
  | unitary (m : Nat) (U : Op m) (t : Term) : Term | meas (m : Nat) (t : Term) : Term | tensor (t r : Term) : Term
  | sum (summands : List (ℝ × Term)) : Term | letcase (m : Nat) (scrut : Term) (branches : List Term) : Term | qlet (n : Nat) (src body : Term) : Term
namespace Term
def isDens (t : Term) : Bool := Term.casesOn t (fun _ => false) (fun _ _ _ => false) (fun _ _ => false)
    (fun _ _ => true) (fun _ _ _ => false) (fun _ _ => false) (fun _ _ => false)
    (fun _ => false) (fun _ _ _ => false) (fun _ _ _ => false)
mutual
  def size : Term → Nat
    | meas _ t => size t + 1 | var _ => 1 | lam _ _ body => size body + 1 | app fn arg => size fn + size arg + 1 | dens _ _ => 1
    | unitary _ _ t => size t + 1 | tensor t r => size t + size r + 1 | sum xs => sizeSum xs + 1
    | letcase _ scrut branches => size scrut + sizeList branches + 1 | qlet _ src body => size src + size body + 1
  def sizeList : List Term → Nat
    | [] => 0 | t :: ts => size t + sizeList ts
  def sizeSum : List (ℝ × Term) → Nat
    | [] => 0 | p :: ps => size p.2 + sizeSum ps
end
end Term
mutual
  inductive HatValue : Term → Prop where
    | lam (A B : Ty) (t : Term) : HatValue (.lam A B t) | measDens (m n : Nat) (ρ : Op n) : HatValue (.meas m (.dens n ρ)) | sum {xs : List (ℝ × Term)} :
        xs ≠ [] →
        (∀ p ∈ xs, HatValue p.2) →
        (xs.map Prod.snd).Nodup →
        HatValue (.sum xs)
  inductive Value : Term → Prop where
    | hat {t : Term} : HatValue t → Value t | dens (n : Nat) (ρ : Op n) : Value (.dens n ρ)
end
namespace Term
def liftRen (ρ : Nat → Nat) (i : Nat) : Nat := Nat.casesOn i 0 fun j => ρ j + 1
def liftRenN : Nat → (Nat → Nat) → Nat → Nat
  | 0, ρ => ρ | n + 1, ρ => liftRen (liftRenN n ρ)
mutual
  def rename (ρ : Nat → Nat) : Term → Term
    | lam A B body => lam A B (rename (liftRen ρ) body) | var i => var (ρ i) | app fn arg => app (rename ρ fn) (rename ρ arg) | dens n ρm => dens n ρm
    | unitary m U t => unitary m U (rename ρ t) | meas m t => meas m (rename ρ t) | tensor t r => tensor (rename ρ t) (rename ρ r)
    | sum xs => sum (renameSum ρ xs) | letcase m scrut branches => letcase m (rename ρ scrut) (renameList (liftRen ρ) branches)
    | qlet n src body => qlet n (rename ρ src) (rename (liftRenN n ρ) body)
  def renameList (ρ : Nat → Nat) : List Term → List Term
    | t :: ts => rename ρ t :: renameList ρ ts | [] => []
  def renameSum (ρ : Nat → Nat) : List (ℝ × Term) → List (ℝ × Term)
    | p :: ps => (p.1, rename ρ p.2) :: renameSum ρ ps | [] => []
end
def lift (t : Term) : Term := rename Nat.succ t
def liftSubst (σ : Nat → Term) (i : Nat) : Term := Nat.casesOn i (var 0) fun j => lift (σ j)
def liftSubstN : Nat → (Nat → Term) → Nat → Term
  | 0, σ => σ | n + 1, σ => liftSubst (liftSubstN n σ)
mutual
  def subst (σ : Nat → Term) : Term → Term
    | lam A B body => lam A B (subst (liftSubst σ) body) | var i => σ i | app fn arg => app (subst σ fn) (subst σ arg) | dens n ρ => dens n ρ
    | unitary m U t => unitary m U (subst σ t) | meas m t => meas m (subst σ t) | tensor t r => tensor (subst σ t) (subst σ r)
    | sum xs => sum (substSum σ xs) | letcase m scrut branches => letcase m (subst σ scrut) (substList (liftSubst σ) branches)
    | qlet n src body => qlet n (subst σ src) (subst (liftSubstN n σ) body)
  def substList (σ : Nat → Term) : List Term → List Term
    | t :: ts => subst σ t :: substList σ ts | [] => []
  def substSum (σ : Nat → Term) : List (ℝ × Term) → List (ℝ × Term)
    | p :: ps => (p.1, subst σ p.2) :: substSum σ ps | [] => []
end
def subst0 (r : Term) (i : Nat) : Term := Nat.casesOn i r fun j => var j
def substMany (rs : List Term) (i : Nat) : Term := if h : i < rs.length then rs[i] else var (i - rs.length)
end Term
inductive Step : Term → Term → Prop where
  | beta (A B : Ty) (t r : Term) :
      Step (.app (.lam A B t) r) (Term.subst (Term.subst0 r) t)
  | unitaryDens {m n : Nat} (h : m ≤ n) (U : Op m) (ρ : Op n) :
      Step (.unitary m U (.dens n ρ))
        (.dens n (evolve (padRight h U) ρ))
  | tensorDens {n m : Nat} (ρ : Op n) (σ : Op m) :
      Step (.tensor (.dens n ρ) (.dens m σ)) (.dens (n + m) (kronOp ρ σ))
  | sumDens {n : Nat} (xs : List (ℝ × Op n)) :
      Step (.sum (xs.map fun p => (p.1, .dens n p.2)))
        (.dens n (weightedSum xs))
  | sumSame (p : ℝ) (t : Term) (ps : List ℝ) :
      Step (.sum ((p, t) :: ps.map fun q => (q, t))) t
  | sumMerge (pref mid suff : List (ℝ × Term)) (p q : ℝ) (t : Term) :
      Step (.sum (pref ++ (p, t) :: mid ++ (q, t) :: suff))
        (.sum (pref ++ (p + q, t) :: mid ++ suff))
  | sumApp (xs : List (ℝ × Term)) (r : Term) :
      Step (.app (.sum xs) r) (.sum (xs.map fun p => (p.1, .app p.2 r)))
  | letcaseMeas (m n : Nat) (h : m ≤ n) (ρ : Op n)
      (branches : List Term) :
      branches.length = 2 ^ m →
      Step (.letcase m (.meas m (.dens n ρ)) branches)
        (.sum ((List.finRange (2 ^ m)).map fun i =>
          let π := padRight h (basisProj m i)
          let p := bornProb π ρ
          let ρi := postMeas π ρ
          (p, Term.subst (Term.subst0 (.dens n ρi))
            (branches.getD i.val (.dens n ρi)))))
  | letcaseSum (m : Nat) (xs : List (ℝ × Term))
      (branches : List Term) :
      (∀ p ∈ xs, HatValue p.2) →
      Step (.letcase m (.sum xs) branches)
        (.sum (xs.map fun p => (p.1, .letcase m p.2 branches)))
  | qletDens (n : Nat) (ρ : Op n) (body : Term) :
      Step (.qlet n (.dens n ρ) body)
        (.sum ((combinedDecomposition n ρ).map fun p =>
          (p.1, Term.subst (Term.substMany (p.2.map fun σ => .dens 1 σ)) body)))
  | appL {t t' r : Term} : Step t t' → Step (.app t r) (.app t' r) | appR {t r r' : Term} : Step r r' → Step (.app t r) (.app t r')
  | unitary {m : Nat} {U : Op m} {t t' : Term} :
      Step t t' → Step (.unitary m U t) (.unitary m U t')
  | meas {m : Nat} {t t' : Term} :
      Step t t' → Step (.meas m t) (.meas m t')
  | tensorL {t t' r : Term} : Step t t' → Step (.tensor t r) (.tensor t' r) | tensorR {t r r' : Term} : Step r r' → Step (.tensor t r) (.tensor t r')
  | sumAt (pref : List (ℝ × Term)) (p : ℝ) {t t' : Term}
      (suff : List (ℝ × Term)) :
      Step t t' →
      Step (.sum (pref ++ (p, t) :: suff)) (.sum (pref ++ (p, t') :: suff))
  | letcaseScrut {m : Nat} {r r' : Term} {branches : List Term} :
      Step r r' → Step (.letcase m r branches) (.letcase m r' branches)
  | qletSrc {n : Nat} {t t' body : Term} :
      Step t t' → Step (.qlet n t body) (.qlet n t' body)
abbrev Steps := Relation.ReflTransGen Step
def Join (t r : Term) : Prop := ∃ u, Steps t u ∧ Steps r u
abbrev Ctx := Nat → Option Ty
namespace Ctx
def empty : Ctx := fun _ => none
def cons (a : Option Ty) (Γ : Ctx) : Ctx := fun i => Nat.casesOn i a Γ
def consN : Nat → Option Ty → Ctx → Ctx
  | 0, _, Γ => Γ | n + 1, a, Γ => cons a (consN n a Γ)
def single (A : Ty) : Ctx := cons (some A) empty
end Ctx
def Split (Γ Γ1 Γ2 : Ctx) : Prop := ∀ i, (Γ1 i = Γ i ∧ Γ2 i = none) ∨ (Γ2 i = Γ i ∧ Γ1 i = none)
def Weakens (Δ Γ : Ctx) : Prop := ∀ i A, Γ i = some A → Δ i = some A
def splitLeft (Γ1 Γ2 Δ : Ctx) : Ctx := fun i => match Γ1 i, Γ2 i with
    | some _, _ => Δ i | none, some _ => none | none, none => Δ i
def splitRight (Γ2 Δ : Ctx) : Ctx := fun i => match Γ2 i with
    | some _ => Δ i | none => none
inductive Typing : Ctx → Term → Ty → Prop where
  | ax {Γ : Ctx} {i : Nat} {A : Ty} :
      Γ i = some A →
      Typing Γ (.var i) A
  | lolliI {Γ : Ctx} {t : Term} {A B : Ty} :
      Typing (Ctx.cons (some A) Γ) t B →
      Typing Γ (.lam A B t) (.lolli A B)
  | lolliE {Γ Γ1 Γ2 : Ctx} {t r : Term} {A B : Ty} :
      Split Γ Γ1 Γ2 →
      Typing Γ1 t (.lolli A B) →
      Typing Γ2 r A →
      Typing Γ (.app t r) B
  | densAx {Γ : Ctx} {n : Nat} {ρ : Op n} :
      IsDensity ρ →
      Typing Γ (.dens n ρ) (.dens n)
  | unitary {Γ : Ctx} {m n : Nat} {U : Op m} {t : Term} :
      m ≤ n →
      IsUnitary U →
      Typing Γ t (.dens n) →
      Typing Γ (.unitary m U t) (.dens n)
  | meas {Γ : Ctx} {m n : Nat} {t : Term} :
      m ≤ n →
      Typing Γ t (.dens n) →
      Typing Γ (.meas m t) (.meas m n)
  | tensor {Γ Γ1 Γ2 : Ctx} {t r : Term} {n m : Nat} :
      Split Γ Γ1 Γ2 →
      Typing Γ1 t (.dens n) →
      Typing Γ2 r (.dens m) →
      Typing Γ (.tensor t r) (.dens (n + m))
  | letcase {Γ : Ctx} {m n : Nat} {r : Term} {branches : List Term} {A : Ty} :
      branches.length = 2 ^ m →
      (∀ t ∈ branches, Typing (Ctx.single (.dens n)) t A) →
      Typing Γ r (.meas m n) →
      Typing Γ (.letcase m r branches) A
  | sum {Γ : Ctx} {xs : List (ℝ × Term)} {A : Ty} :
      xs ≠ [] →
      (xs.map Prod.fst).sum = 1 →
      (∀ p ∈ xs, Typing Γ p.2 A) →
      Typing Γ (.sum xs) A
  | qlet {Γ Γ1 Γ2 : Ctx} {n : Nat} {t s : Term} {A : Ty} :
      Split Γ Γ1 Γ2 →
      Typing Γ1 t (.dens n) →
      Typing (Ctx.consN n (some (.dens 1)) Γ2) s A →
      Typing Γ (.qlet n t s) A
def RenOk (ρ : Nat → Nat) (Γ Δ : Ctx) : Prop := ∀ i A, Γ i = some A → Δ (ρ i) = some A
@[reducible] def Sem : Ty → Type
  | .meas _ n => Op n | .dens n => Op n | .lolli A B => Sem A → Sem B
noncomputable instance instModuleRealOp (n : Nat) : Module ℝ (Op n) := Module.compHom (Op n) (algebraMap ℝ ℂ)
noncomputable instance instAddCommGroupSem : (A : Ty) → AddCommGroup (Sem A)
  | .dens n => inferInstanceAs (AddCommGroup (Op n)) | .meas _ n => inferInstanceAs (AddCommGroup (Op n))
  | .lolli _ B =>
      let _ := instAddCommGroupSem B
      inferInstance
noncomputable instance instModuleRealSem : (A : Ty) → Module ℝ (Sem A)
  | .dens n => instModuleRealOp n | .meas _ n => instModuleRealOp n
  | .lolli _ B =>
      let _ := instAddCommGroupSem B
      let _ := instModuleRealSem B
      inferInstance
noncomputable def semZero : (A : Ty) → Sem A
  | .meas _ _ => 0 | .dens _ => 0 | .lolli _ B => fun _ => semZero B
noncomputable def semAdd : (A : Ty) → Sem A → Sem A → Sem A
  | .dens _, ρ, σ => ρ + σ | .meas _ _, ρ, σ => ρ + σ | .lolli _ B, f, g => fun x => semAdd B (f x) (g x)
noncomputable def semSmul : (A : Ty) → ℝ → Sem A → Sem A
  | .dens _, c, ρ => c • ρ | .meas _ _, c, ρ => c • ρ | .lolli _ B, c, f => fun x => semSmul B c (f x)
noncomputable def semSum (A : Ty) : List (ℝ × Sem A) → Sem A
  | [] => semZero A | p :: ps => semAdd A (semSmul A p.1 p.2) (semSum A ps)
structure Val where
  ty : Ty
  val : Sem ty
noncomputable def defaultVal : Val := ⟨.dens 0, (0 : Op 0)⟩
noncomputable def Val.proj (A : Ty) (v : Val) : Sem A := if h : v.ty = A then h ▸ v.val else semZero A
def Val.asOp : Val → Option ((n : Nat) × Op n)
  | ⟨.dens n, ρ⟩ => some ⟨n, ρ⟩ | ⟨.meas _ n, ρ⟩ => some ⟨n, ρ⟩ | ⟨.lolli _ _, _⟩ => none
def Val.asDens : Val → Option ((n : Nat) × Op n)
  | ⟨.dens n, ρ⟩ => some ⟨n, ρ⟩ | ⟨.meas _ _, _⟩ => none | ⟨.lolli _ _, _⟩ => none
noncomputable def Val.apply (f a : Val) : Val := match f with
  | ⟨.lolli A B, fn⟩ => if a.ty = A then ⟨B, fn (a.proj A)⟩ else defaultVal
  | ⟨.dens _, _⟩ => defaultVal | ⟨.meas _ _, _⟩ => defaultVal
def Env := Nat → Val
noncomputable def Env.empty : Env := fun _ => defaultVal
def Env.cons (v : Val) (θ : Env) : Env := fun i => Nat.casesOn i v θ
def Env.consList (vs : List Val) (θ : Env) : Env := fun i => if h : i < vs.length then vs[i] else θ (i - vs.length)
noncomputable def padProj (m n : Nat) (i : Fin (2 ^ m)) : Op n := if h : m ≤ n then padRight h (basisProj m i) else 0
noncomputable def measureOp {m n : Nat} (h : m ≤ n) (ρ : Op n) : Op n := ∑ i : Qubit m,
    let π := padRight h (basisProj m i)
    π * ρ * π.conjTranspose
noncomputable def qletSem (A : Ty) (n : Nat) (ρ : Op n) (vals : List (Op 1) → Sem A) : Sem A :=
  semSum A ((combinedDecomposition n ρ).map fun p => (p.1, vals p.2))
mutual
  noncomputable def branchTy (θ : Env) (n : Nat) (bs : List Term) : Ty := List.casesOn bs (.dens 0) fun b _ => (denote (θ.cons ⟨.dens n, (0 : Op n)⟩) b).ty
  noncomputable def denote (θ : Env) : Term → Val
    | .app fn arg => (denote θ fn).apply (denote θ arg) | .var i => θ i | .lam A B body => ⟨.lolli A B, fun x => (denote (θ.cons ⟨A, x⟩) body).proj B⟩
    | .dens n ρ => ⟨.dens n, ρ⟩
    | .unitary m U t => match (denote θ t).asDens with
        | some ⟨n, ρ⟩ => if h : m ≤ n then ⟨.dens n, evolve (padRight h U) ρ⟩ else defaultVal
        | none => defaultVal
    | .meas m t => match (denote θ t).asDens with
        | some ⟨n, ρ⟩ => if h : m ≤ n then ⟨.meas m n, measureOp h ρ⟩ else defaultVal
        | none => defaultVal
    | .tensor t r => match (denote θ t).asDens, (denote θ r).asDens with
        | some ⟨n, ρ⟩, some ⟨k, σ⟩ => ⟨.dens (n + k), kronOp ρ σ⟩ | none, _ => defaultVal | some _, none => defaultVal
    | .sum xs => denoteSum θ xs
    | .letcase m scrut branches => match denote θ scrut with
        | ⟨.meas m' n, ρ⟩ => if m' = m then
              let A := branchTy θ n branches
              ⟨A, semSum A (letcaseBranchVals θ m n A ρ 0 branches)⟩
            else defaultVal
        | ⟨.dens _, _⟩ => defaultVal | ⟨.lolli _ _, _⟩ => defaultVal
    | .qlet n src body => match (denote θ src).asDens with
        | some ⟨n', ρ⟩ => if h : n' = n then
              let ρn := castOp h ρ
              let zeros := List.replicate n (⟨.dens 1, (0 : Op 1)⟩ : Val)
              let A := (denote (θ.consList zeros) body).ty
              ⟨A, qletSem A n ρn fun fs => (denote (θ.consList (fs.map fun σ => ⟨.dens 1, σ⟩)) body).proj A⟩
            else defaultVal
        | none => defaultVal
  noncomputable def denoteSum (θ : Env) : List (ℝ × Term) → Val
    | [] => defaultVal
    | (c, t) :: ps =>
        let A := (denote θ t).ty
        if sameTy θ A ps then ⟨A, semSum A ((c, (denote θ t).proj A) :: summandSem θ A ps)⟩
        else defaultVal
  noncomputable def sameTy (θ : Env) (A : Ty) : List (ℝ × Term) → Bool
    | [] => true | (_, t) :: ps => (denote θ t).ty = A && sameTy θ A ps
  noncomputable def summandSem (θ : Env) (A : Ty) : List (ℝ × Term) → List (ℝ × Sem A)
    | [] => [] | (c, t) :: ps => (c, (denote θ t).proj A) :: summandSem θ A ps
  noncomputable def letcaseBranchVals (θ : Env) (m n : Nat) (A : Ty) (ρ : Op n) : Nat → List Term → List (ℝ × Sem A)
    | _, [] => []
    | i, b :: bs =>
        let π := padProj m n ⟨i % (2 ^ m), Nat.mod_lt _ (Nat.pow_pos Nat.zero_lt_two)⟩
        let ρi := postMeas π ρ
        (bornProb π ρ, (denote (θ.cons ⟨.dens n, ρi⟩) b).proj A) :: letcaseBranchVals θ m n A ρ (i + 1) bs
end
noncomputable def branchDenote (θ : Env) (n : Nat) (A : Ty) (branch : Term) : Op n → Sem A := fun ρ => (denote (θ.cons ⟨.dens n, ρ⟩) branch).proj A
noncomputable def denoteTy (A : Ty) (θ : Env) (t : Term) : Sem A := (denote θ t).proj A
end LambdaRhoCirc
namespace LambdaRhoCirc.Repaired
@[reducible] def Sem : Ty → Type
  | .lolli A B => Sem A → Sem B | .dens n => Op n | .meas _ n => Op n →₀ ℝ
noncomputable instance instAddCommGroupSem : (A : Ty) → AddCommGroup (Sem A)
  | .lolli _ B =>
      let _ := instAddCommGroupSem B
      inferInstance
  | .dens n => inferInstanceAs (AddCommGroup (Op n)) | .meas _ n => inferInstanceAs (AddCommGroup (Op n →₀ ℝ))
noncomputable instance instModuleRealSem : (A : Ty) → Module ℝ (Sem A)
  | .lolli _ B =>
      let _ := instAddCommGroupSem B
      let _ := instModuleRealSem B
      inferInstance
  | .dens n => LambdaRhoCirc.instModuleRealOp n | .meas _ n => inferInstanceAs (Module ℝ (Op n →₀ ℝ))
noncomputable def semZero (A : Ty) : Sem A := 0
noncomputable def semAdd (A : Ty) (x y : Sem A) : Sem A := x + y
noncomputable def semSmul (A : Ty) (c : ℝ) (x : Sem A) : Sem A := c • x
noncomputable def semSum (A : Ty) : List (ℝ × Sem A) → Sem A
  | [] => semZero A | p :: ps => semAdd A (semSmul A p.1 p.2) (semSum A ps)
structure Val where
  ty : Ty
  val : Sem ty
noncomputable def defaultVal : Val := ⟨.dens 0, (0 : Op 0)⟩
noncomputable def Val.proj (A : Ty) (v : Val) : Sem A := if h : v.ty = A then h ▸ v.val else semZero A
def Val.asDens : Val → Option ((n : Nat) × Op n)
  | ⟨.dens n, ρ⟩ => some ⟨n, ρ⟩ | ⟨.meas _ _, _⟩ => none | ⟨.lolli _ _, _⟩ => none
noncomputable def Val.apply (f a : Val) : Val := match f with
  | ⟨.lolli A B, fn⟩ => if a.ty = A then ⟨B, fn (a.proj A)⟩ else defaultVal
  | ⟨.dens _, _⟩ => defaultVal | ⟨.meas _ _, _⟩ => defaultVal
def Env := Nat → Val
noncomputable def Env.empty : Env := fun _ => defaultVal
def Env.cons (v : Val) (θ : Env) : Env := fun i => Nat.casesOn i v θ
def Env.consList (vs : List Val) (θ : Env) : Env := fun i => if h : i < vs.length then vs[i] else θ (i - vs.length)
noncomputable def qletSem (A : Ty) (n : Nat) (ρ : Op n) (vals : List (Op 1) → Sem A) : Sem A :=
  semSum A ((combinedDecomposition n ρ).map fun p => (p.1, vals p.2))
mutual
  noncomputable def letcaseBranchVals (θ : Env) (m n : Nat) (A : Ty) (ρ : Op n) : Nat → List Term → List (ℝ × Sem A)
    | i, b :: bs =>
        let π := padProj m n ⟨i % (2 ^ m), Nat.mod_lt _ (Nat.pow_pos Nat.zero_lt_two)⟩
        let ρi := postMeas π ρ
        (bornProb π ρ, (denote (θ.cons ⟨.dens n, ρi⟩) b).proj A) :: letcaseBranchVals θ m n A ρ (i + 1) bs
    | _, [] => []
  noncomputable def branchTy (θ : Env) (n : Nat) (bs : List Term) : Ty := List.casesOn bs (.dens 0) fun b _ => (denote (θ.cons ⟨.dens n, (0 : Op n)⟩) b).ty
  noncomputable def denote (θ : Env) : Term → Val
    | .dens n ρ => ⟨.dens n, ρ⟩ | .var i => θ i | .lam A B body => ⟨.lolli A B, fun x => (denote (θ.cons ⟨A, x⟩) body).proj B⟩
    | .app fn arg => (denote θ fn).apply (denote θ arg)
    | .unitary m U t => match (denote θ t).asDens with
        | none => defaultVal
        | some ⟨n, ρ⟩ => if h : m ≤ n then ⟨.dens n, evolve (padRight h U) ρ⟩ else defaultVal
    | .meas m t => match (denote θ t).asDens with
        | none => defaultVal
        | some ⟨n, ρ⟩ => if m ≤ n then ⟨.meas m n, Finsupp.single ρ (1 : ℝ)⟩ else defaultVal
    | .tensor t r => match (denote θ t).asDens, (denote θ r).asDens with
        | none, _ => defaultVal | some _, none => defaultVal | some ⟨n, ρ⟩, some ⟨k, σ⟩ => ⟨.dens (n + k), kronOp ρ σ⟩
    | .sum xs => denoteSum θ xs
    | .letcase m scrut branches => match denote θ scrut with
        | ⟨.dens _, _⟩ => defaultVal
        | ⟨.meas m' n, μ⟩ => if m' = m then
              let A := branchTy θ n branches
              ⟨A, μ.sum fun ρ w => w • semSum A (letcaseBranchVals θ m n A ρ 0 branches)⟩
            else defaultVal
        | ⟨.lolli _ _, _⟩ => defaultVal
    | .qlet n src body => match (denote θ src).asDens with
        | none => defaultVal
        | some ⟨n', ρ⟩ => if h : n' = n then
              let ρn := castOp h ρ
              let zeros := List.replicate n (⟨.dens 1, (0 : Op 1)⟩ : Val)
              let A := (denote (θ.consList zeros) body).ty
              ⟨A, qletSem A n ρn fun fs => (denote (θ.consList (fs.map fun σ => ⟨.dens 1, σ⟩)) body).proj A⟩
            else defaultVal
  noncomputable def denoteSum (θ : Env) : List (ℝ × Term) → Val
    | (c, t) :: ps =>
        let A := (denote θ t).ty
        if sameTy θ A ps then ⟨A, semSum A ((c, (denote θ t).proj A) :: summandSem θ A ps)⟩
        else defaultVal
    | [] => defaultVal
  noncomputable def sameTy (θ : Env) (A : Ty) : List (ℝ × Term) → Bool
    | (_, t) :: ps => (denote θ t).ty = A && sameTy θ A ps | [] => true
  noncomputable def summandSem (θ : Env) (A : Ty) : List (ℝ × Term) → List (ℝ × Sem A)
    | (c, t) :: ps => (c, (denote θ t).proj A) :: summandSem θ A ps | [] => []
end
noncomputable def clause (θ : Env) (m n : Nat) (A : Ty) (ρ : Op n) (branches : List Term) : Sem A := semSum A (letcaseBranchVals θ m n A ρ 0 branches)
noncomputable def letcaseSem (θ : Env) (m n : Nat) (A : Ty) (μ : Op n →₀ ℝ) (branches : List Term) : Sem A :=
  μ.sum fun ρ w => w • clause θ m n A ρ branches
end LambdaRhoCirc.Repaired
namespace LambdaRhoCirc
theorem succPow (n : Nat) : 2 ^ (n + 1) = 2 ^ (1 + n) := congrArg (fun k => 2 ^ k) (Nat.add_comm n 1)
def succIndexEquiv (n : Nat) : Qubit (n + 1) ≃ Fin 2 × Qubit n where
  toFun i := (prodIndexEquiv 1 n).symm (i.cast (succPow n))
  invFun p := ((prodIndexEquiv 1 n) p).cast (succPow n).symm
  left_inv i := by
    simp [Fin.cast_cast]
  right_inv p := by
    simp [Fin.cast_cast]
noncomputable def combinedMatrix (n : Nat) (factors : List (Op 1)) : Op n := if h : factors.length = n then kronFun n fun i => factors[i.1]'(by simp [h])
  else 0
noncomputable def reconstructed (n : Nat) (ρ : Op n) : Op n := ((combinedDecomposition n ρ).map fun p => (p.1 : ℂ) • combinedMatrix n p.2).sum
noncomputable def partialTrace1 {n : Nat} (ρ : Op (n + 1)) : Op n := Matrix.of fun i j => ∑ a : Fin 2,
      ρ ((succIndexEquiv n).symm (a, i)) ((succIndexEquiv n).symm (a, j))
noncomputable def bell00 : Op 2 := Matrix.of fun i j => if (i.val = 0 ∨ i.val = 3) ∧ (j.val = 0 ∨ j.val = 3) then (1 / ((2 : ℕ) : ℂ)) else 0
inductive Free : Nat → Term → Prop where
  | var (i : Nat) : Free i (.var i) | lam {A B : Ty} {body : Term} {i : Nat} :
      Free (i + 1) body → Free i (.lam A B body)
  | appL {fn arg : Term} {i : Nat} : Free i fn → Free i (.app fn arg) | appR {fn arg : Term} {i : Nat} : Free i arg → Free i (.app fn arg)
  | unitary {m : Nat} {U : Op m} {t : Term} {i : Nat} :
      Free i t → Free i (.unitary m U t)
  | meas {m : Nat} {t : Term} {i : Nat} : Free i t → Free i (.meas m t) | tensorL {t r : Term} {i : Nat} : Free i t → Free i (.tensor t r)
  | tensorR {t r : Term} {i : Nat} : Free i r → Free i (.tensor t r) | sum {xs : List (ℝ × Term)} {p : ℝ × Term} {i : Nat} :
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
def SNStep (t : Term) : Prop := Acc (fun r t => Step t r) t
inductive Ctx' where
  | hole : Ctx' | lam (A B : Ty) (body : Ctx') : Ctx' | appL (fn : Ctx') (arg : Term) : Ctx' | appR (fn : Term) (arg : Ctx') : Ctx'
  | unitary (m : Nat) (U : Op m) (t : Ctx') : Ctx' | meas (m : Nat) (t : Ctx') : Ctx' | tensorL (t : Ctx') (r : Term) : Ctx'
  | tensorR (t : Term) (r : Ctx') : Ctx' | sumAt (pref : List (ℝ × Term)) (p : ℝ) (t : Ctx') (suff : List (ℝ × Term)) : Ctx'
  | letcaseScrut (m : Nat) (scrut : Ctx') (branches : List Term) : Ctx'
  | letcaseBranch (m : Nat) (scrut : Term) (pref : List Term) (b : Ctx') (suff : List Term) : Ctx' | qletSrc (n : Nat) (src : Ctx') (body : Term) : Ctx'
  | qletBody (n : Nat) (src : Term) (body : Ctx') : Ctx'
def Ctx'.plug : Ctx' → Term → Term
  | .hole, t => t | .lam A B body, t => .lam A B (body.plug t) | .appL fn arg, t => .app (fn.plug t) arg | .appR fn arg, t => .app fn (arg.plug t)
  | .unitary m U s, t => .unitary m U (s.plug t) | .meas m s, t => .meas m (s.plug t) | .tensorL s r, t => .tensor (s.plug t) r
  | .tensorR s r, t => .tensor s (r.plug t) | .sumAt pref p s suff, t => .sum (pref ++ (p, s.plug t) :: suff)
  | .letcaseScrut m s bs, t => .letcase m (s.plug t) bs | .letcaseBranch m s pref b suff, t => .letcase m s (pref ++ b.plug t :: suff)
  | .qletSrc n s body, t => .qlet n (s.plug t) body | .qletBody n s body, t => .qlet n s (body.plug t)
def Ctx'.fillVar : Ctx' → Nat → Term
  | .hole, k => .var k | .lam A B body, k => .lam A B (body.fillVar (k + 1)) | .appL fn arg, k => .app (fn.fillVar k) arg
  | .appR fn arg, k => .app fn (arg.fillVar k) | .unitary m U s, k => .unitary m U (s.fillVar k) | .meas m s, k => .meas m (s.fillVar k)
  | .tensorL s r, k => .tensor (s.fillVar k) r | .tensorR s r, k => .tensor s (r.fillVar k)
  | .sumAt pref p s suff, k => .sum (pref ++ (p, s.fillVar k) :: suff) | .letcaseScrut m s bs, k => .letcase m (s.fillVar k) bs
  | .letcaseBranch m s pref b suff, k => .letcase m s (pref ++ b.fillVar (k + 1) :: suff) | .qletSrc n s body, k => .qlet n (s.fillVar k) body
  | .qletBody n s body, k => .qlet n s (body.fillVar (k + n))
def ObsEq (A : Ty) (t r : Term) : Prop := ∀ (C : Ctx') (n : Nat), Typing (Ctx.single A) (C.fillVar 0) (.dens n) → ∃ (k : Nat) (ρ : Op k), IsDensity ρ ∧
      Steps (C.plug t) (.dens k ρ) ∧ Steps (C.plug r) (.dens k ρ)
def AdequacyStatement : Prop := ∀ (A : Ty) (t r : Term) (θ : Env), Typing Ctx.empty t A → Typing Ctx.empty r A → denote θ t = denote θ r → ObsEq A t r
end LambdaRhoCirc
namespace LambdaRhoCirc.Repaired
def Models (θ : Env) (Γ : Ctx) : Prop := ∀ i A, Γ i = some A → (θ i).ty = A
def IsUnitHerm {n : Nat} (ρ : Op n) : Prop := ρ.IsHermitian ∧ ρ.trace = 1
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
def HoleFresh : Ctx' → Nat → Prop
  | .hole, _ => True | .lam _ _ body, k => HoleFresh body (k + 1) | .appL fn _, k => HoleFresh fn k | .appR _ arg, k => HoleFresh arg k
  | .unitary _ _ s, k => HoleFresh s k | .meas _ s, k => HoleFresh s k | .tensorL s _, k => HoleFresh s k | .tensorR _ r, k => HoleFresh r k
  | .sumAt pref _ s suff, k => (∀ q ∈ pref, ¬ Free k q.2) ∧ HoleFresh s k ∧ (∀ q ∈ suff, ¬ Free k q.2) | .letcaseScrut _ s _, k => HoleFresh s k
  | .letcaseBranch _ _ _ b _, k => HoleFresh b (k + 1) | .qletSrc _ s _, k => HoleFresh s k | .qletBody n _ body, k => HoleFresh body (k + n)
def ObsEqHerm (A : Ty) (t r : Term) : Prop := ∀ (C : Ctx') (n : Nat), HoleFresh C 0 → Typing (Ctx.single A) (C.fillVar 0) (.dens n) →
    ∃ ρ : Op n, IsUnitHerm ρ ∧ Steps (C.plug t) (.dens n ρ) ∧ Steps (C.plug r) (.dens n ρ)
end LambdaRhoCirc.Repaired
namespace LambdaRhoCirc
noncomputable def subjectReductionCounterMatrix : Op 1 := weightedSum [(((2 : ℕ) : ℝ), proj0), (-1, proj1)]
noncomputable def subjectReductionCounterTerm : Term := .sum [(((2 : ℕ) : ℝ), .dens 1 proj0), (-1, .dens 1 proj1)]
end LambdaRhoCirc
namespace LambdaRhoCirc.Examples
def ket0 : Op 1 := Matrix.of fun i j => if i.val = 0 ∧ j.val = 0 then 1 else 0
def ket1 : Op 1 := Matrix.of fun i j => if i.val = 1 ∧ j.val = 1 then 1 else 0
noncomputable def invSqrt2 : ℂ := ((Real.sqrt ((2 : ℕ) : ℝ))⁻¹ : ℝ)
noncomputable def hadamard : Op 1 := Matrix.of fun i j => if i.val = 1 ∧ j.val = 1 then -invSqrt2 else invSqrt2
noncomputable def pauliX : Op 1 := pauliMat .X
noncomputable def pauliZ : Op 1 := pauliMat .Z
def permOp {n : Nat} (f : Qubit n → Qubit n) : Op n := Matrix.of fun i j => if i = f j then 1 else 0
def bit (n : Nat) (k : Nat) (i : Qubit n) : Nat := i.val / 2 ^ (n - 1 - k) % 2
def ofBits (bs : List Nat) : Nat := bs.foldl (fun acc b => 2 * acc + b) 0
def cnotIdx (j : Qubit 2) : Qubit 2 := ⟨if j.val < 2 then j.val else 5 - j.val, by revert j; decide⟩
def cnot : Op 2 := permOp cnotIdx
def enc3Idx (j : Qubit 3) : Qubit 3 :=
  let x := bit 3 0 j
  let a := bit 3 1 j
  let b := bit 3 2 j
  ⟨ofBits [x, (a + x) % 2, (b + x) % 2] % 8, Nat.mod_lt _ (by decide)⟩
def enc3 : Op 3 := permOp enc3Idx
def dec3 : Op 3 := enc3.conjTranspose
def synd5Idx (j : Qubit 5) : Qubit 5 :=
  let a1 := bit 5 0 j
  let a2 := bit 5 1 j
  let c1 := bit 5 2 j
  let c2 := bit 5 3 j
  let c3 := bit 5 4 j
  ⟨ofBits [(a1 + c1 + c2) % 2, (a2 + c2 + c3) % 2, c1, c2, c3] % 32, Nat.mod_lt _ (by decide)⟩
def synd5 : Op 5 := permOp synd5Idx
noncomputable def beta00 : Term := .dens 2 bell00
def beta : Term := .dens 1 ket0
noncomputable def alice : Term := .lam (.dens 1) (.meas 2 3) (.meas 2 (.unitary 1 hadamard (.unitary 2 cnot (.tensor (.var 0) beta00))))
noncomputable def bobBranch (pre : Option (Op 1)) (U : Option (Op 1)) : Term :=
  let q3 : Term := .var 2
  let body : Term := match U with
    | none => q3 | some V => .unitary 1 V q3
  let body : Term := match pre with
    | none => body | some V => .unitary 1 V body
  .qlet 3 (.var 0) body
noncomputable def bob : Term := .lam (.meas 2 3) (.dens 1) (.letcase 2 (.var 0) [bobBranch none none, bobBranch none (some pauliZ),
       bobBranch none (some pauliX), bobBranch (some pauliX) (some pauliZ)])
noncomputable def bobStd : Term := .lam (.meas 2 3) (.dens 1) (.letcase 2 (.var 0) [bobBranch none none, bobBranch none (some pauliX),
       bobBranch none (some pauliZ), bobBranch (some pauliX) (some pauliZ)])
noncomputable def teleport : Term := .lam (.dens 1) (.dens 1) (.app bob (.app alice (.var 0)))
noncomputable def teleportStd : Term := .lam (.dens 1) (.dens 1) (.app bobStd (.app alice (.var 0)))
noncomputable def encode : Term := .lam (.dens 1) (.dens 3) (.unitary 3 enc3 (.tensor (.tensor (.var 0) beta) beta))
noncomputable def corrBranch (x3 x4 x5 : Bool) : Term :=
  let corr (b : Bool) (i : Nat) : Term := if b then .unitary 1 pauliX (.var i) else .var i
  .qlet 5 (.var 0) (.tensor (.tensor (corr x3 2) (corr x4 3)) (corr x5 4))
noncomputable def correct : Term := .lam (.dens 3) (.dens 3) (.letcase 2 (.meas 2 (.unitary 5 synd5 (.tensor (.tensor beta beta) (.var 0))))
      [corrBranch false false false, corrBranch false false true, corrBranch true false false, corrBranch false true false])
noncomputable def decode : Term := .lam (.dens 3) (.dens 1) (.qlet 3 (.unitary 3 dec3 (.var 0)) (.var 0))
noncomputable def bitflip : Term := .lam (.dens 1) (.dens 1) (.app decode (.app correct (.app encode (.var 0))))
end LambdaRhoCirc.Examples
namespace LambdaRhoCirc.Circuit
inductive Circ where
  | var (i : Nat) : Circ | prep (n : Nat) (ρ : Op n) : Circ | gate (m : Nat) (U : Op m) (c : Circ) : Circ | tensor (c d : Circ) : Circ
  | mix (xs : List (ℝ × Circ)) : Circ | measureCase (m : Nat) (c : Circ) (branches : List Circ) : Circ | measureTag (m : Nat) (c : Circ) : Circ
  | split (n : Nat) (c body : Circ) : Circ
def Circ.liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0 | i + 1 => ρ i + 1
def Circ.liftRenN : Nat → (Nat → Nat) → Nat → Nat
  | 0, ρ => ρ | n + 1, ρ => Circ.liftRen (Circ.liftRenN n ρ)
mutual
  def Circ.rename (ρ : Nat → Nat) : Circ → Circ
    | .var i => .var (ρ i) | .prep n σ => .prep n σ | .measureTag m c => .measureTag m (Circ.rename ρ c) | .gate m U c => .gate m U (Circ.rename ρ c)
    | .tensor c d => .tensor (Circ.rename ρ c) (Circ.rename ρ d) | .mix xs => .mix (Circ.renameSum ρ xs)
    | .measureCase m c bs => .measureCase m (Circ.rename ρ c) (Circ.renameList (Circ.liftRen ρ) bs)
    | .split n c b => .split n (Circ.rename ρ c) (Circ.rename (Circ.liftRenN n ρ) b)
  def Circ.renameList (ρ : Nat → Nat) : List Circ → List Circ
    | [] => [] | c :: cs => Circ.rename ρ c :: Circ.renameList ρ cs
  def Circ.renameSum (ρ : Nat → Nat) : List (ℝ × Circ) → List (ℝ × Circ)
    | [] => [] | p :: ps => (p.1, Circ.rename ρ p.2) :: Circ.renameSum ρ ps
end
def Circ.lift (c : Circ) : Circ := Circ.rename Nat.succ c
def Circ.liftN (n : Nat) (c : Circ) : Circ := Circ.rename (· + n) c
def Circ.liftSubst (σ : Nat → Circ) : Nat → Circ
  | 0 => .var 0 | i + 1 => Circ.lift (σ i)
def Circ.liftSubstN : Nat → (Nat → Circ) → Nat → Circ
  | 0, σ => σ | n + 1, σ => Circ.liftSubst (Circ.liftSubstN n σ)
mutual
  def Circ.subst (σ : Nat → Circ) : Circ → Circ
    | .var i => σ i | .prep n ρ => .prep n ρ | .measureTag m c => .measureTag m (Circ.subst σ c) | .gate m U c => .gate m U (Circ.subst σ c)
    | .tensor c d => .tensor (Circ.subst σ c) (Circ.subst σ d) | .mix xs => .mix (Circ.substSum σ xs)
    | .measureCase m c bs => .measureCase m (Circ.subst σ c) (Circ.substList (Circ.liftSubst σ) bs)
    | .split n c b => .split n (Circ.subst σ c) (Circ.subst (Circ.liftSubstN n σ) b)
  def Circ.substList (σ : Nat → Circ) : List Circ → List Circ
    | [] => [] | c :: cs => Circ.subst σ c :: Circ.substList σ cs
  def Circ.substSum (σ : Nat → Circ) : List (ℝ × Circ) → List (ℝ × Circ)
    | [] => [] | p :: ps => (p.1, Circ.subst σ p.2) :: Circ.substSum σ ps
end
def Circ.subst0 (r : Circ) : Nat → Circ
  | 0 => r | i + 1 => .var i
def Circ.substMany (rs : List Circ) (i : Nat) : Circ := if h : i < rs.length then rs[i] else .var (i - rs.length)
noncomputable def scaleVal (p : ℝ) : Repaired.Val → Repaired.Val
  | ⟨.dens n, ρ⟩ => ⟨.dens n, (p : ℂ) • ρ⟩ | ⟨.meas m n, μ⟩ => ⟨.meas m n, p • μ⟩ | v => v
noncomputable def addVal : Repaired.Val → Repaired.Val → Repaired.Val
  | ⟨.dens n, ρ⟩, ⟨.dens k, σ⟩ => if h : k = n then ⟨.dens n, ρ + castOp h σ⟩ else ⟨.dens n, ρ⟩
  | ⟨.meas m n, μ⟩, ⟨.meas _ k, ν⟩ => if h : k = n then ⟨.meas m n, μ + Finsupp.mapDomain (castOp h) ν⟩ else ⟨.meas m n, μ⟩
  | v, _ => v
noncomputable def valMix : List (ℝ × Repaired.Val) → Option Repaired.Val
  | [] => none
  | (p, v) :: rest => match valMix rest with
      | none => some (scaleVal p v) | some w => some (addVal (scaleVal p v) w)
noncomputable def densMix (xs : List (ℝ × Repaired.Val)) : Repaired.Val := (valMix xs).getD Repaired.defaultVal
mutual
  noncomputable def branchFold (θ : Repaired.Env) (m n : Nat) (ρ : Op n) : List Circ → Nat → Option Repaired.Val
    | [], _ => none
    | b :: bs, i =>
        let π := padProj m n ⟨i % (2 ^ m), Nat.mod_lt _ (Nat.pow_pos Nat.zero_lt_two)⟩
        let p := bornProb π ρ
        let v := Circ.run (θ.cons ⟨.dens n, postMeas π ρ⟩) b
        match branchFold θ m n ρ bs (i + 1) with
        | none => some (scaleVal p v) | some w => some (addVal (scaleVal p v) w)
  noncomputable def Circ.run (θ : Repaired.Env) : Circ → Repaired.Val
    | .var i => θ i | .prep n ρ => ⟨.dens n, ρ⟩
    | .measureTag m c => Option.casesOn (Circ.run θ c).asDens Repaired.defaultVal fun s =>
          if m ≤ s.1 then ⟨.meas m s.1, Finsupp.single s.2 (1 : ℝ)⟩ else Repaired.defaultVal
    | .gate m U c => Option.casesOn (Circ.run θ c).asDens Repaired.defaultVal fun s =>
          if h : m ≤ s.1 then ⟨.dens s.1, evolve (padRight h U) s.2⟩ else Repaired.defaultVal
    | .tensor c d => Option.casesOn (Circ.run θ c).asDens Repaired.defaultVal fun s₁ => Option.casesOn (Circ.run θ d).asDens Repaired.defaultVal fun s₂ =>
            ⟨.dens (s₁.1 + s₂.1), kronOp s₁.2 s₂.2⟩
    | .mix xs => Circ.runMix θ xs
    | .measureCase m c bs => match Circ.run θ c with
        | ⟨.lolli _ _, _⟩ => Repaired.defaultVal
        | ⟨.meas m' n, μ⟩ => if m' = m then match μ.support.toList with
              | [] => scaleVal 0 ((branchFold θ m n 0 bs 0).getD Repaired.defaultVal)
              | ρ :: ρs => (valMix ((ρ :: ρs).map fun ρ => (μ ρ, (branchFold θ m n ρ bs 0).getD Repaired.defaultVal))).getD Repaired.defaultVal
            else Repaired.defaultVal
        | ⟨.dens n, ρ⟩ => (branchFold θ m n ρ bs 0).getD Repaired.defaultVal
    | .split n c b => Option.casesOn (Circ.run θ c).asDens Repaired.defaultVal fun s => if h : s.1 = n then
            let ρn := castOp h s.2
            densMix ((combinedDecomposition n ρn).map fun p => (p.1, Circ.run (θ.consList (p.2.map fun σ => ⟨.dens 1, σ⟩)) b))
          else Repaired.defaultVal
  noncomputable def Circ.runMix (θ : Repaired.Env) : List (ℝ × Circ) → Repaired.Val
    | [] => Repaired.defaultVal
    | p :: ps => match ps with
        | [] => scaleVal p.1 (Circ.run θ p.2) | _ :: _ => addVal (scaleVal p.1 (Circ.run θ p.2)) (Circ.runMix θ ps)
end
noncomputable def hostStep : Nat → Term → Option Term
  | 0, _ => none
  | fuel' + 1, t => match t with
    | .app g b => match g with
        | .lam _ _ body => some (Term.subst (Term.subst0 b) body) | .sum xs => some (.sum (xs.map fun p => (p.1, .app p.2 b)))
        | _ => (hostStep fuel' g).map fun g' => .app g' b
    | .unitary m U u => match u with
        | .dens n ρ => if h : m ≤ n then some (.dens n (evolve (padRight h U) ρ)) else (hostStep fuel' u).map fun u' => .unitary m U u'
        | _ => (hostStep fuel' u).map fun u' => .unitary m U u'
    | .meas m u => (hostStep fuel' u).map fun u' => .meas m u'
    | .tensor u r => match u, r with
        | .dens n ρ, .dens k σ => some (.dens (n + k) (kronOp ρ σ))
        | _, _ => match hostStep fuel' u with
          | some u' => some (.tensor u' r) | none => (hostStep fuel' r).map fun r' => .tensor u r'
    | .letcase m scrut bs => match scrut with
        | .meas m₂ (.dens n ρ) => if m₂ = m then if h : m ≤ n then if bs.length = 2 ^ m then some (.sum ((List.finRange (2 ^ m)).map fun i =>
                    let π := padRight h (basisProj m i)
                    let p := bornProb π ρ
                    let ρi := postMeas π ρ
                    (p, Term.subst (Term.subst0 (.dens n ρi)) (bs.getD i.val (.dens n ρi)))))
                else none
              else none
            else (hostStep fuel' scrut).map fun s' => .letcase m s' bs
        | .sum xs => if xs ≠ [] ∧ (xs.map Prod.snd).Nodup ∧ ∀ p ∈ xs, HatValue p.2 then some (.sum (xs.map fun p => (p.1, .letcase m p.2 bs)))
            else (hostStep fuel' scrut).map fun s' => .letcase m s' bs
        | _ => (hostStep fuel' scrut).map fun s' => .letcase m s' bs
    | .qlet n src body => match src with
        | .dens n' ρ => if h : n' = n then some (.sum ((combinedDecomposition n (castOp h ρ)).map fun p =>
                (p.1, Term.subst (Term.substMany (p.2.map fun σ => .dens 1 σ)) body)))
            else (hostStep fuel' src).map fun s' => .qlet n s' body
        | _ => (hostStep fuel' src).map fun s' => .qlet n s' body
    | _ => none
mutual
  noncomputable def toCircuit : Nat → Term → Option Circ
    | 0, _ => none
    | fuel' + 1, t => match t with
      | .var i => some (.var i) | .lam _ _ _ => none
      | .app f a => match f with
          | .lam _ _ body => toCircuit fuel' (Term.subst (Term.subst0 a) body) | .sum xs => toCircuit fuel' (.sum (xs.map fun p => (p.1, .app p.2 a)))
          | _ => Option.casesOn (hostStep fuel' f) none fun f' => toCircuit fuel' (.app f' a)
      | .dens n ρ => some (.prep n ρ) | .unitary m U u => (toCircuit fuel' u).map fun c => .gate m U c
      | .meas m u => (toCircuit fuel' u).map fun c => .measureTag m c
      | .tensor u r => match toCircuit fuel' u, toCircuit fuel' r with
          | some c, some d => some (.tensor c d) | none, _ => none | some _, none => none
      | .sum xs => (toCircuitSum fuel' xs).map fun cs => .mix cs
      | .letcase m scrut bs => match toCircuit fuel' scrut, toCircuitBranches fuel' bs with
          | some c, some cs => some (.measureCase m c cs) | none, _ => none | some _, none => none
      | .qlet n src body => match toCircuit fuel' src, toCircuit fuel' body with
          | some c, some b => some (.split n c b) | none, _ => none | some _, none => none
  noncomputable def toCircuitSum : Nat → List (ℝ × Term) → Option (List (ℝ × Circ))
    | _, [] => some [] | 0, _ :: _ => none
    | fuel' + 1, p :: ps => match toCircuit fuel' p.2, toCircuitSum fuel' ps with
        | some c, some cs => some ((p.1, c) :: cs) | none, _ => none | some _, none => none
  noncomputable def toCircuitBranches : Nat → List Term → Option (List Circ)
    | _, [] => some [] | 0, _ :: _ => none
    | fuel' + 1, b :: bs => match toCircuit fuel' b, toCircuitBranches fuel' bs with
        | some c, some cs => some (c :: cs) | none, _ => none | some _, none => none
end
def toCircuitFuel (t : Term) : Nat := 2 ^ (Term.size t + 1) * (Term.size t + 1)
noncomputable def toCircuitClosed (t : Term) : Option Circ := toCircuit (toCircuitFuel t) t
def IsGround : Ty → Prop
  | .lolli _ _ => False | .meas _ _ => True | .dens _ => True
def CorrectC (fuel : Nat) : Prop := ∀ (t : Term) (c : Circ) (Γ : Ctx) (A : Ty),
    toCircuit fuel t = some c → ∀ b : Bool, Repaired.WTyping b Γ t A → IsGround A → ∀ θ : Repaired.Env, Repaired.Models θ Γ →
    Circ.run θ c = Repaired.denote θ t
def CorrectS (fuel : Nat) : Prop := ∀ (xs : List (ℝ × Term)) (cs : List (ℝ × Circ)) (Γ : Ctx) (A : Ty), toCircuitSum fuel xs = some cs →
    ∀ b : Bool, (∀ p ∈ xs, Repaired.WTyping b Γ p.2 A) → IsGround A → ∀ θ : Repaired.Env, Repaired.Models θ Γ → Circ.runMix θ cs = Repaired.denoteSum θ xs
def CorrectB (fuel : Nat) : Prop := ∀ (bs : List Term) (cs : List Circ) (n : Nat) (A : Ty), toCircuitBranches fuel bs = some cs →
    ∀ bb : Bool, (∀ b ∈ bs, Repaired.WTyping bb (Ctx.single (.dens n)) b A) → IsGround A → ∀ θ : Repaired.Env, ∀ ρ : Op n,
    List.Forall₂ (fun b c => Circ.run (θ.cons ⟨.dens n, ρ⟩) c = Repaired.denote (θ.cons ⟨.dens n, ρ⟩) b) bs cs
mutual
  def ofCircuit : Circ → Term
    | .var i => .var i | .prep n ρ => .dens n ρ | .gate m U c => .unitary m U (ofCircuit c) | .tensor c d => .tensor (ofCircuit c) (ofCircuit d)
    | .mix xs => .sum (ofCircuitSum xs) | .measureCase m c bs => .letcase m (ofCircuit c) (ofCircuitList bs) | .measureTag m c => .meas m (ofCircuit c)
    | .split n c b => .qlet n (ofCircuit c) (ofCircuit b)
  def ofCircuitList : List Circ → List Term
    | [] => [] | c :: cs => ofCircuit c :: ofCircuitList cs
  def ofCircuitSum : List (ℝ × Circ) → List (ℝ × Term)
    | [] => [] | p :: ps => (p.1, ofCircuit p.2) :: ofCircuitSum ps
end
inductive CTyping : Ctx → Circ → Ty → Prop where
  | var {Γ : Ctx} {i : Nat} {A : Ty} : Γ i = some A → CTyping Γ (.var i) A | prep {Γ : Ctx} {n : Nat} {ρ : Op n} : CTyping Γ (.prep n ρ) (.dens n)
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
def CtxGround (Γ : Ctx) : Prop := ∀ i B, Γ i = some B → IsGround B
mutual
  def Circ.depth : Circ → Nat
    | .var _ => 1 | .prep _ _ => 1 | .gate _ _ c => c.depth + 1 | .tensor c d => max c.depth d.depth + 1 | .mix xs => Circ.depthSum xs + 1
    | .measureCase _ c bs => max c.depth (Circ.depthList bs) + 1 | .measureTag _ c => c.depth + 1 | .split _ c b => max c.depth b.depth + 1
  def Circ.depthList : List Circ → Nat
    | [] => 0 | c :: cs => max c.depth (Circ.depthList cs) + 1
  def Circ.depthSum : List (ℝ × Circ) → Nat
    | [] => 0 | p :: ps => max p.2.depth (Circ.depthSum ps) + 1
end
mutual
  def NoHost : Term → Prop
    | .var _ => True | .lam _ _ _ => False | .app _ _ => False | .dens _ _ => True | .unitary _ _ t => NoHost t | .meas _ t => NoHost t
    | .tensor t r => NoHost t ∧ NoHost r | .sum xs => NoHostSum xs | .letcase _ s bs => NoHost s ∧ NoHostList bs | .qlet _ s b => NoHost s ∧ NoHost b
  def NoHostList : List Term → Prop
    | [] => True | t :: ts => NoHost t ∧ NoHostList ts
  def NoHostSum : List (ℝ × Term) → Prop
    | [] => True | p :: ps => NoHost p.2 ∧ NoHostSum ps
end
def MonoC (fuel : Nat) : Prop := ∀ fuel', fuel ≤ fuel' → ∀ t c, NoHost t → toCircuit fuel t = some c → toCircuit fuel' t = some c
def MonoS (fuel : Nat) : Prop := ∀ fuel', fuel ≤ fuel' → ∀ xs cs, NoHostSum xs → toCircuitSum fuel xs = some cs → toCircuitSum fuel' xs = some cs
def MonoB (fuel : Nat) : Prop := ∀ fuel', fuel ≤ fuel' → ∀ bs cs, NoHostList bs → toCircuitBranches fuel bs = some cs →
    toCircuitBranches fuel' bs = some cs
structure CTerm where
  term : Term
  ty : Ty
  typed : Repaired.WTyping false Ctx.empty term ty
  ground : IsGround ty
  translates : ∃ fuel c, toCircuit fuel term = some c
structure CCirc where
  circ : Circ
  ty : Ty
  typed : CTyping Ctx.empty circ ty
  ground : IsGround ty
def TermEq (t u : CTerm) : Prop := ∀ θ, Repaired.denote θ t.term = Repaired.denote θ u.term
def CircEq (c d : CCirc) : Prop := ∀ θ, Circ.run θ c.circ = Circ.run θ d.circ
mutual
  def Circ.Physical : Circ → Prop
    | .var _ => True | .prep _ ρ => Matrix.PosSemidef ρ | .gate _ _ c => c.Physical | .tensor c d => c.Physical ∧ d.Physical
    | .mix xs => (∀ p ∈ xs, 0 ≤ p.1) ∧ Circ.PhysicalSum xs | .measureCase _ c bs => c.Physical ∧ Circ.PhysicalList bs | .measureTag _ c => c.Physical
    | .split _ c b => c.Physical ∧ b.Physical
  def Circ.PhysicalList : List Circ → Prop
    | [] => True | c :: cs => c.Physical ∧ Circ.PhysicalList cs
  def Circ.PhysicalSum : List (ℝ × Circ) → Prop
    | [] => True | p :: ps => p.2.Physical ∧ Circ.PhysicalSum ps
end
def PhysicalVal : Repaired.Val → Prop
  | ⟨.lolli _ _, _⟩ => False | ⟨.meas _ _, μ⟩ => ∀ ρ, 0 ≤ μ ρ ∧ (μ ρ ≠ 0 → Matrix.PosSemidef ρ) | ⟨.dens _, ρ⟩ => Matrix.PosSemidef ρ
structure PTerm where
  base : CTerm
  physical : ∀ θ, PhysicalVal (Repaired.denote θ base.term)
structure PCirc where
  base : CCirc
  physical : ∀ θ, PhysicalVal (Circ.run θ base.circ)
def PTermEq (t u : PTerm) : Prop := TermEq t.base u.base
def PCircEq (c d : PCirc) : Prop := CircEq c.base d.base
end LambdaRhoCirc.Circuit
namespace LambdaRhoCirc
theorem reconstructed_eq (n : Nat) {ρ : Op n} (hρ : ρ.IsHermitian) : reconstructed n ρ = ρ := by sorry
theorem combinedDecomposition_coeff_sum (n : Nat) {ρ : Op n} (hρ : IsDensity ρ) : ((combinedDecomposition n ρ).map Prod.fst).sum = 1 := by sorry
theorem subject_reduction_counterexample : Typing Ctx.empty subjectReductionCounterTerm (.dens 1) ∧
      Step subjectReductionCounterTerm (.dens 1 subjectReductionCounterMatrix) ∧
      ¬ Typing Ctx.empty (.dens 1 subjectReductionCounterMatrix) (.dens 1) := by sorry
theorem not_subject_reduction : ¬ ∀ (Γ : Ctx) (t r : Term) (A : Ty), Typing Γ t A → Step t r → Typing Γ r A := by sorry
theorem progress {t : Term} {A : Ty} (ht : Typing Ctx.empty t A) : Value t ∨ ∃ r, Step t r := by sorry
theorem strong_normalisation {t : Term} {A : Ty} (ht : Typing Ctx.empty t A) : SNStep t := by sorry
theorem not_soundness : ¬ ∀ (θ : Env) (t r : Term), Typing Ctx.empty t (.dens 2) → Step t r → denote θ t = denote θ r := by sorry
end LambdaRhoCirc
namespace LambdaRhoCirc.Repaired
theorem soundness {Γ : Ctx} {θ : Env} {t r : Term} {A : Ty} (hθ : Models θ Γ) (ht : Typing Γ t A) (hs : Step t r) : denote θ t = denote θ r := by sorry
end LambdaRhoCirc.Repaired
namespace LambdaRhoCirc.AdequacyCE
theorem not_adequacy : ¬ AdequacyStatement := by sorry
end LambdaRhoCirc.AdequacyCE
namespace LambdaRhoCirc.Repaired
theorem ground_normalisation {t : Term} {n : Nat} (ht : Typing Ctx.empty t (.dens n)) : ∃ ρ : Op n, IsUnitHerm ρ ∧ Steps t (.dens n ρ) ∧
      denote Env.empty t = ⟨.dens n, ρ⟩ := by sorry
theorem adequacy_repaired {A : Ty} {t r : Term} (ht : Typing Ctx.empty t A) (hr : Typing Ctx.empty r A) (heq : denote Env.empty t = denote Env.empty r) :
    ObsEqHerm A t r := by sorry
theorem not_adequacy_repaired_density : ∃ (A : Ty) (t : Term), Typing Ctx.empty t A ∧ denote Env.empty t = denote Env.empty t ∧ ¬ ObsEq A t t := by sorry
end LambdaRhoCirc.Repaired
namespace LambdaRhoCirc
theorem proposition_5_1 {n : Nat} {Γ : Ctx} {A : Ty} (ρ : Op (n + 1)) (_hρ : IsDensity ρ) {s : Term} (hs : Typing (Ctx.cons none Γ) s A) :
    Join (.qlet (n + 1) (.dens (n + 1) ρ) s) (.qlet n (.dens n (partialTrace1 ρ)) (Term.rename Nat.pred s)) := by sorry
theorem example_5_2 : Steps (.qlet 2 (.dens 2 bell00) (.var 1)) (.dens 1 (maximallyMixed 1)) := by sorry
end LambdaRhoCirc
namespace LambdaRhoCirc.Examples
theorem typing_teleport : Typing Ctx.empty teleport (.lolli (.dens 1) (.dens 1)) := by sorry
theorem typing_teleportStd : Typing Ctx.empty teleportStd (.lolli (.dens 1) (.dens 1)) := by sorry
theorem typing_bitflip : Typing Ctx.empty bitflip (.lolli (.dens 1) (.dens 1)) := by sorry
theorem teleportStd_ket0 : Repaired.denote Repaired.Env.empty (.app teleportStd (.dens 1 ket0)) = ⟨.dens 1, ket0⟩ := by sorry
theorem teleport_ket0 : Repaired.denote Repaired.Env.empty (.app teleport (.dens 1 ket0)) = ⟨.dens 1, (1 / 2 : ℝ) • (ket0 + ket1)⟩ := by sorry
theorem teleport_ket0_ne : Repaired.denote Repaired.Env.empty (.app teleport (.dens 1 ket0)) ≠ ⟨.dens 1, ket0⟩ := by sorry
end LambdaRhoCirc.Examples
namespace LambdaRhoCirc.Circuit
theorem circuit_semantics_agrees (fuel : Nat) : CorrectC fuel := by sorry
theorem ofCircuit_typed {Γ : Ctx} {c : Circ} {A : Ty} (h : CTyping Γ c A) : Repaired.WTyping false Γ (ofCircuit c) A := by sorry
theorem ofCircuit_denote {Γ : Ctx} {c : Circ} {A : Ty} (h : CTyping Γ c A) (hΓ : CtxGround Γ) (hA : IsGround A) : ∀ θ : Repaired.Env, Repaired.Models θ Γ →
    Repaired.denote θ (ofCircuit c) = Circ.run θ c := by sorry
theorem ofCircuit_toCircuit_denote {fuel : Nat} {t : Term} {c : Circ} {Γ : Ctx} {A : Ty}
    (hc : toCircuit fuel t = some c) {b : Bool} (ht : Repaired.WTyping b Γ t A)
    (hA : IsGround A) (hΓ : CtxGround Γ) (θ : Repaired.Env) (hθ : Repaired.Models θ Γ) : Repaired.denote θ (ofCircuit c) = Repaired.denote θ t := by sorry
theorem toCircuit_ofCircuit_run {c : Circ} {Γ : Ctx} {A : Ty} (ht : CTyping Γ c A) {fuel : Nat} (hf : c.depth < fuel) :
    ∃ c', toCircuit fuel (ofCircuit c) = some c' ∧ ∀ θ, Circ.run θ c' = Circ.run θ c := by sorry
theorem negative_weight_term_not_physical : Repaired.WTyping false Ctx.empty subjectReductionCounterTerm (.dens 1) ∧
    (∃ c, toCircuit 10 subjectReductionCounterTerm = some c) ∧ ∀ θ, ¬ PhysicalVal (Repaired.denote θ subjectReductionCounterTerm) := by sorry
theorem negative_weight_term_no_physical_circuit (c : PCirc) (θ : Repaired.Env) :
    Circ.run θ c.base.circ ≠ Repaired.denote θ subjectReductionCounterTerm := by sorry
theorem beta_redex_same_circuit : Term.app (.lam (.dens 1) (.dens 1) (.var 0)) (.dens 1 proj0) ≠ .dens 1 proj0 ∧
    toCircuit 5 (.app (.lam (.dens 1) (.dens 1) (.var 0)) (.dens 1 proj0)) = toCircuit 5 (.dens 1 proj0) := by sorry
end LambdaRhoCirc.Circuit
