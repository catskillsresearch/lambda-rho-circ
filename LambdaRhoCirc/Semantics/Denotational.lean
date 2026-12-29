module

public import LambdaRhoCirc.Quantum.MatrixLemmas
public import LambdaRhoCirc.Quantum.PauliProp
public import LambdaRhoCirc.Semantics.SubstitutionLemma
public import LambdaRhoCirc.Semantics.Typing

/-!
# Denotational semantics

Section 4 of arXiv:2608.29380 interprets `n` and `(m, n)` as density
matrices and `A ⊸ B` as completely positive maps. Section 3.4 allows
negative coefficients, so a well-typed combination need not stay inside
those cones. Ground types are interpreted here as the full matrix space
`Op n`. A function type is interpreted as the set of all functions
`Sem A → Sem B`, with addition and real scaling defined pointwise.

The environment is total and independent of the typing context:
`Env := Nat → (A : Ty) → Sem A`. A typed `cons` writes the bound value at
the binder type. The clauses follow Section 4. Measurement uses the sum of
conjugated padded projectors. `letcase^∘` uses the same `postMeas` as the
rewrite rule, so a vanishing Born weight fills the branch with the
maximally mixed state; the surrounding coefficient is then zero.
`let` uses the combined decomposition of Proposition 3.1.

The interpretation is the relation `Denotes θ Γ t A v`. The context index
is the smallest remedy for argument-type ambiguity. With an untyped
lookup, a variable denotes at every type, a lambda may denote at an arrow
type whose domain is not the binder type, and a well-typed application
can then receive two denotations. Reading each variable at the type
recorded in the context removes that ambiguity. Application and tensor
use the same environment and the same context on both sides, so the
relation does not split contexts and does not use `Classical.choose`.
Totality on well-typed terms is proved. Uniqueness and the semantic
substitution lemma are not yet proved.

Linearity of the interpretation, and preservation of affine combinations,
are left for the next stage. They are the ingredients of `letcaseSum` and
of the positivity argument. Every value that flows through a variable
operationally has trace one, so the property needed there is preservation
of affine combinations.
-/

@[expose] public section

open Matrix
open scoped Kronecker

namespace LambdaRhoCirc

/-- Semantic domains. Ground types are raw operators. Function types are
plain functions. -/
@[reducible] def Sem : Ty → Type
  | .dens n => Op n
  | .meas _ n => Op n
  | .lolli A B => Sem A → Sem B

/-- Zero of a semantic domain. -/
def semZero : (A : Ty) → Sem A
  | .dens n => (0 : Op n)
  | .meas _ n => (0 : Op n)
  | .lolli _ B => fun _ => semZero B

/-- Addition of semantic values. -/
def semAdd : (A : Ty) → Sem A → Sem A → Sem A
  | .dens _, ρ, σ => (ρ + σ : Op _)
  | .meas _ n, ρ, σ => (ρ + σ : Op n)
  | .lolli _ B, f, g => fun x => semAdd B (f x) (g x)

/-- Real scaling of a semantic value. -/
noncomputable def semSmul : (A : Ty) → ℝ → Sem A → Sem A
  | .dens _, c, ρ => ((c : ℂ) • ρ : Op _)
  | .meas _ n, c, ρ => ((c : ℂ) • ρ : Op n)
  | .lolli _ B, c, f => fun x => semSmul B c (f x)

/-- Fold a real linear combination in a semantic domain. -/
noncomputable def semSum (A : Ty) : List (ℝ × Sem A) → Sem A
  | [] => semZero A
  | p :: ps => semAdd A (semSmul A p.1 p.2) (semSum A ps)

/-- Total environment, independent of any typing context. -/
def Env := Nat → (A : Ty) → Sem A

/-- Transport a semantic value along an equality of types. -/
def semCast {A B : Ty} (h : A = B) (v : Sem A) : Sem B :=
  h ▸ v

/-- Write `v` at index `0` and type `A`, and shift every other slot. -/
def Env.cons (θ : Env) {A : Ty} (v : Sem A) : Env
  | 0, B => if h : B = A then semCast h.symm v else θ 0 B
  | i + 1, B => θ i B

@[simp] lemma Env.cons_zero_eq (θ : Env) {A : Ty} (v : Sem A) :
    θ.cons v 0 A = v := by
  simp [Env.cons, semCast]

@[simp] lemma Env.cons_succ (θ : Env) {A : Ty} (v : Sem A) (i : Nat) (B : Ty) :
    θ.cons v (i + 1) B = θ i B :=
  rfl

/-- Extend `θ` by `n` innermost one-qubit values. Index `0` receives the
first factor. -/
def Env.consN (θ : Env) : (n : Nat) → (Fin n → Op 1) → Env
  | 0, _ => θ
  | n + 1, vs => (θ.consN n fun i => vs i.succ).cons (A := .dens 1) (vs 0)

lemma Env.consN_agree {θ θ' : Env} {Γ : Ctx} {n : Nat} {vs : Fin n → Op 1}
    (hag : ∀ i B, Γ i = some B → θ i B = θ' i B) :
    ∀ i B, Ctx.consN n (some (.dens 1)) Γ i = some B →
      θ.consN n vs i B = θ'.consN n vs i B := by
  induction n with
  | zero =>
      intro i B hB
      exact hag i B hB
  | succ n ih =>
      intro i B hB
      cases i with
      | zero =>
          simp [Ctx.consN, Ctx.cons_zero] at hB
          subst hB
          simp [Env.consN, Env.cons]
      | succ i =>
          simp [Ctx.consN, Ctx.cons_succ] at hB
          simpa [Env.consN, Env.cons_succ] using
            ih (vs := fun j => vs j.succ) i B hB

/-- Read the factors of a combined-decomposition summand. -/
def factorsFun (n : Nat) (fs : List (Op 1)) (h : fs.length = n) : Fin n → Op 1 :=
  fun i => fs.get ⟨i.1, by simp [h]⟩

/-- Padded computational-basis projector. When `m ≤ n` this is the
overline notation of the paper. The typing rules record `m ≤ n`, but a
context may mention an ill-formed measurement type, so the projector is
total. -/
noncomputable def padProj (m n : Nat) (i : Fin (2 ^ m)) : Op n :=
  if h : m ≤ n then padRight h (basisProj m i) else 0

/-- Measurement as the sum of the conjugated padded projectors. -/
noncomputable def measureOp {m n : Nat} (h : m ≤ n) (ρ : Op n) : Op n :=
  ∑ i : Qubit m,
    let π := padRight h (basisProj m i)
    π * ρ * π.conjTranspose

/-- Weighted combination of `letcase^∘` branches. The post-measurement
matrix is the one used by the rewrite rule. -/
noncomputable def letcaseSem (m n : Nat) (A : Ty) (ρ : Op n)
    (vals : Nat → Sem A) : Sem A :=
  semSum A ((List.finRange (2 ^ m)).map fun i =>
    let π := padProj m n i
    (bornProb π ρ, vals i.1))

/-- Weighted combination of the body denotations of a `let`. -/
noncomputable def qletSem (A : Ty) (n : Nat) (ρ : Op n)
    (vals : List (Op 1) → Sem A) : Sem A :=
  semSum A ((combinedDecomposition n ρ).map fun p => (p.1, vals p.2))

/-- Pointwise weighted combination of a list of terms. -/
noncomputable def sumSem (A : Ty) (xs : List (ℝ × Term)) (vals : Nat → Sem A) :
    Sem A :=
  semSum A ((List.range xs.length).map fun j =>
    ((xs[j]?).elim 0 Prod.fst, vals j))

/-- Relational denotation. The context selects the type at which each
variable is read. -/
inductive Denotes : Env → Ctx → Term → (A : Ty) → Sem A → Prop where
  | var {θ : Env} {Γ : Ctx} {i : Nat} {A : Ty} :
      Γ i = some A →
      Denotes θ Γ (.var i) A (θ i A)
  | dens {θ : Env} {Γ : Ctx} {n : Nat} {ρ : Op n} :
      IsDensity ρ →
      Denotes θ Γ (.dens n ρ) (.dens n) ρ
  | lam {θ : Env} {Γ : Ctx} {t : Term} {A B : Ty} {f : Sem A → Sem B} :
      (∀ v : Sem A, Denotes (θ.cons v) (Ctx.cons (some A) Γ) t B (f v)) →
      Denotes θ Γ (.lam t) (.lolli A B) f
  | app {θ : Env} {Γ : Ctx} {fn arg : Term} {A B : Ty}
      {f : Sem (.lolli A B)} {v : Sem A} :
      Denotes θ Γ fn (.lolli A B) f →
      Denotes θ Γ arg A v →
      Denotes θ Γ (.app fn arg) B (f v)
  | unitary {θ : Env} {Γ : Ctx} {m n : Nat} {U : Op m} {t : Term} {ρ : Op n}
      (h : m ≤ n) :
      Denotes θ Γ t (.dens n) ρ →
      Denotes θ Γ (.unitary m U t) (.dens n) (evolve (padRight h U) ρ)
  | meas {θ : Env} {Γ : Ctx} {m n : Nat} {t : Term} {ρ : Op n}
      (h : m ≤ n) :
      Denotes θ Γ t (.dens n) ρ →
      Denotes θ Γ (.meas m t) (.meas m n) (measureOp h ρ)
  | tensor {θ : Env} {Γ : Ctx} {t r : Term} {n m : Nat} {ρ : Op n} {σ : Op m} :
      Denotes θ Γ t (.dens n) ρ →
      Denotes θ Γ r (.dens m) σ →
      Denotes θ Γ (.tensor t r) (.dens (n + m)) (kronOp ρ σ)
  | sum {θ : Env} {Γ : Ctx} {xs : List (ℝ × Term)} {A : Ty} {vals : Nat → Sem A} :
      xs ≠ [] →
      (xs.map Prod.fst).sum = 1 →
      (∀ j, (hj : j < xs.length) → Denotes θ Γ xs[j].2 A (vals j)) →
      Denotes θ Γ (.sum xs) A (sumSem A xs vals)
  | letcase {θ : Env} {Γ : Ctx} {m n : Nat} {r : Term} {branches : List Term}
      {A : Ty} {ρ : Op n} {vals : Nat → Sem A}
      (hlen : branches.length = 2 ^ m) :
      Denotes θ Γ r (.meas m n) ρ →
      (∀ i, (hi : i < 2 ^ m) →
        Denotes (θ.cons (A := .dens n)
            (postMeas (padProj m n ⟨i, hi⟩) ρ))
          (Ctx.single (.dens n))
          (branches.get ⟨i, hlen.symm ▸ hi⟩) A (vals i)) →
      Denotes θ Γ (.letcase m r branches) A (letcaseSem m n A ρ vals)
  | qlet {θ : Env} {Γ : Ctx} {n : Nat} {src body : Term} {A : Ty} {ρ : Op n}
      {vals : List (Op 1) → Sem A} :
      Denotes θ Γ src (.dens n) ρ →
      (∀ p, (hp : p ∈ combinedDecomposition n ρ) →
        Denotes
          (θ.consN n (factorsFun n p.2 (combinedDecomposition_factors_length hp)))
          (Ctx.consN n (some (.dens 1)) Γ) body A (vals p.2)) →
      Denotes θ Γ (.qlet n src body) A (qletSem A n ρ vals)

/-- Weakening of a denotation: unused slots may be added to the context. -/
lemma denotes_weaken {θ : Env} {Γ Δ : Ctx} {t : Term} {A : Ty} {v : Sem A}
    (hw : Weakens Δ Γ) (hd : Denotes θ Γ t A v) : Denotes θ Δ t A v := by
  induction hd generalizing Δ with
  | var h => exact .var (hw _ _ h)
  | dens hρ => exact .dens hρ
  | lam _ ih => exact .lam fun w => ih w hw.cons
  | app _ _ ihf iha => exact .app (ihf hw) (iha hw)
  | unitary h _ ih => exact .unitary h (ih hw)
  | meas h _ ih => exact .meas h (ih hw)
  | tensor _ _ iht ihr => exact .tensor (iht hw) (ihr hw)
  | sum hne hsum _ ih => exact .sum hne hsum fun j hj => ih j hj hw
  | letcase hlen _hdscr hdbr ihscr _ihbr =>
      exact .letcase hlen (ihscr hw) hdbr
  | qlet _ _ ihsrc ihbody =>
      exact .qlet (ihsrc hw) fun p hp => ihbody p hp hw.consN

lemma sem_typing_var_inv {Γ : Ctx} {i : Nat} {A : Ty}
    (h : Typing Γ (.var i) A) : Γ i = some A := by
  cases h with
  | ax h => exact h

lemma sem_typing_lam_inv {Γ : Ctx} {t : Term} {A B : Ty}
    (h : Typing Γ (.lam t) (.lolli A B)) :
    Typing (Ctx.cons (some A) Γ) t B := by
  cases h with
  | lolliI h => exact h

lemma sem_typing_app_inv {Γ : Ctx} {t r : Term} {B : Ty}
    (h : Typing Γ (.app t r) B) :
    ∃ Γ1 Γ2 A, Split Γ Γ1 Γ2 ∧ Typing Γ1 t (.lolli A B) ∧ Typing Γ2 r A := by
  cases h with
  | lolliE hs ht hr => exact ⟨_, _, _, hs, ht, hr⟩

lemma sem_typing_dens_inv {Γ : Ctx} {n : Nat} {ρ : Op n} {A : Ty}
    (h : Typing Γ (.dens n ρ) A) : A = .dens n ∧ IsDensity ρ := by
  cases h with
  | densAx hρ => exact ⟨rfl, hρ⟩

lemma sem_typing_unitary_inv {Γ : Ctx} {m : Nat} {U : Op m} {t : Term} {A : Ty}
    (h : Typing Γ (.unitary m U t) A) :
    ∃ n, A = .dens n ∧ m ≤ n ∧ Typing Γ t (.dens n) := by
  cases h with
  | unitary hle _ ht => exact ⟨_, rfl, hle, ht⟩

lemma sem_typing_meas_inv {Γ : Ctx} {m : Nat} {t : Term} {A : Ty}
    (h : Typing Γ (.meas m t) A) :
    ∃ n, A = .meas m n ∧ m ≤ n ∧ Typing Γ t (.dens n) := by
  cases h with
  | meas hle ht => exact ⟨_, rfl, hle, ht⟩

lemma sem_typing_tensor_inv {Γ : Ctx} {t r : Term} {A : Ty}
    (h : Typing Γ (.tensor t r) A) :
    ∃ Γ1 Γ2 n m, A = .dens (n + m) ∧ Split Γ Γ1 Γ2 ∧
      Typing Γ1 t (.dens n) ∧ Typing Γ2 r (.dens m) := by
  cases h with
  | tensor hs ht hr => exact ⟨_, _, _, _, rfl, hs, ht, hr⟩

lemma sem_typing_letcase_inv {Γ : Ctx} {m : Nat} {r : Term} {branches : List Term}
    {A : Ty} (h : Typing Γ (.letcase m r branches) A) :
    ∃ n, branches.length = 2 ^ m ∧
      (∀ t ∈ branches, Typing (Ctx.single (.dens n)) t A) ∧
      Typing Γ r (.meas m n) := by
  cases h with
  | letcase hlen hbr hr => exact ⟨_, hlen, hbr, hr⟩

lemma sem_typing_sum_inv {Γ : Ctx} {xs : List (ℝ × Term)} {A : Ty}
    (h : Typing Γ (.sum xs) A) :
    xs ≠ [] ∧ (xs.map Prod.fst).sum = 1 ∧ ∀ p ∈ xs, Typing Γ p.2 A := by
  cases h with
  | sum hne hsum hall => exact ⟨hne, hsum, hall⟩

lemma sem_typing_qlet_inv {Γ : Ctx} {n : Nat} {t s : Term} {A : Ty}
    (h : Typing Γ (.qlet n t s) A) :
    ∃ Γ1 Γ2, Split Γ Γ1 Γ2 ∧ Typing Γ1 t (.dens n) ∧
      Typing (Ctx.consN n (some (.dens 1)) Γ2) s A := by
  cases h with
  | qlet hs ht hsbody => exact ⟨_, _, hs, ht, hsbody⟩

open Classical

/-- Totality: every well-typed term denotes, in every environment. -/
theorem denotes_total {Γ : Ctx} {t : Term} {A : Ty} (θ : Env)
    (ht : Typing Γ t A) : ∃ v : Sem A, Denotes θ Γ t A v := by
  induction ht generalizing θ with
  | ax h => exact ⟨_, .var h⟩
  | @lolliI Γ t A B _ ih =>
      have hbody : ∀ v : Sem A,
          ∃ w : Sem B, Denotes (θ.cons v) (Ctx.cons (some A) Γ) t B w :=
        fun v => ih (θ.cons v)
      refine ⟨fun v => choose (hbody v), .lam fun v => choose_spec (hbody v)⟩
  | @lolliE Γ Γ1 Γ2 t r A B hs _ _ ih1 ih2 =>
      obtain ⟨f, hf⟩ := ih1 θ
      obtain ⟨v, hv⟩ := ih2 θ
      exact ⟨f v, .app (denotes_weaken hs.left_weakens hf)
        (denotes_weaken hs.right_weakens hv)⟩
  | densAx hρ => exact ⟨_, .dens hρ⟩
  | @unitary Γ m n U t hle _ _ ih =>
      obtain ⟨ρ, hρ⟩ := ih θ
      exact ⟨_, .unitary hle hρ⟩
  | @meas Γ m n t hle _ ih =>
      obtain ⟨ρ, hρ⟩ := ih θ
      exact ⟨_, .meas hle hρ⟩
  | @tensor Γ Γ1 Γ2 t r n m hs _ _ ih1 ih2 =>
      obtain ⟨ρ, hρ⟩ := ih1 θ
      obtain ⟨σ, hσ⟩ := ih2 θ
      exact ⟨_, .tensor (denotes_weaken hs.left_weakens hρ)
        (denotes_weaken hs.right_weakens hσ)⟩
  | @letcase Γ m n r branches A hlen hbr hr ihbr ih =>
      obtain ⟨ρ, hρ⟩ := ih θ
      let vals : Nat → Sem A := fun i =>
        if hi : i < 2 ^ m then
          choose (ihbr (branches.get ⟨i, hlen.symm ▸ hi⟩)
            (List.get_mem _ _)
            (θ.cons (A := .dens n) (postMeas (padProj m n ⟨i, hi⟩) ρ)))
        else
          semZero A
      refine ⟨letcaseSem m n A ρ vals, .letcase hlen hρ ?_⟩
      intro i hi
      have hget : branches.get ⟨i, hlen.symm ▸ hi⟩ ∈ branches := List.get_mem _ _
      simpa [vals, hi] using
        choose_spec (ihbr (branches.get ⟨i, hlen.symm ▸ hi⟩) hget
          (θ.cons (A := .dens n) (postMeas (padProj m n ⟨i, hi⟩) ρ)))
  | @sum Γ xs A hne hsum _ ih =>
      let vals : Nat → Sem A := fun j =>
        if hj : j < xs.length then choose (ih xs[j] (List.getElem_mem hj) θ)
        else semZero A
      refine ⟨sumSem A xs vals, .sum hne hsum ?_⟩
      intro j hj
      simpa [vals, hj] using choose_spec (ih xs[j] (List.getElem_mem hj) θ)
  | @qlet Γ Γ1 Γ2 n t s A hs _ _ ih1 ih2 =>
      obtain ⟨ρ, hρ⟩ := ih1 θ
      let vals : List (Op 1) → Sem A := fun fs =>
        if hfs : fs.length = n then
          choose (ih2 (θ.consN n (factorsFun n fs hfs)))
        else
          semZero A
      refine ⟨qletSem A n ρ vals, .qlet (denotes_weaken hs.left_weakens hρ) ?_⟩
      intro p hp
      have hlen := combinedDecomposition_factors_length hp
      have htot := ih2 (θ.consN n (factorsFun n p.2 hlen))
      have hval : vals p.2 = choose htot := by
        simp [vals, hlen]
      rw [hval]
      exact denotes_weaken (Weakens.consN hs.right_weakens) (choose_spec htot)

/-- A denotation depends only on the environment values at the types recorded
in the context. -/
lemma denotes_env_agree {θ θ' : Env} {Γ : Ctx} {t : Term} {A : Ty} {v : Sem A}
    (hag : ∀ i B, Γ i = some B → θ i B = θ' i B)
    (hd : Denotes θ Γ t A v) : Denotes θ' Γ t A v := by
  induction hd generalizing θ' with
  | var h =>
      have := hag _ _ h
      simpa [this] using Denotes.var (θ := θ') h
  | dens hρ => exact .dens hρ
  | lam _ ih =>
      refine .lam fun w => ih w ?_
      intro i B hB
      cases i with
      | zero =>
          simp [Ctx.cons_zero] at hB
          subst hB
          simp [Env.cons]
      | succ i =>
          simp [Ctx.cons_succ] at hB
          simpa [Env.cons_succ] using hag i B hB
  | app _ _ ihf iha => exact .app (ihf hag) (iha hag)
  | unitary h _ ih => exact .unitary h (ih hag)
  | meas h _ ih => exact .meas h (ih hag)
  | tensor _ _ iht ihr => exact .tensor (iht hag) (ihr hag)
  | sum hne hsum _ ih => exact .sum hne hsum fun j hj => ih j hj hag
  | letcase hlen _hdscr _hdbr ihscr ihbr =>
      refine .letcase hlen (ihscr hag) ?_
      intro i hi
      refine ihbr i hi ?_
      intro j B hB
      cases j with
      | zero =>
          simp [Ctx.single, Ctx.cons_zero] at hB
          subst hB
          simp [Env.cons]
      | succ j =>
          simp [Ctx.single, Ctx.cons_succ, Ctx.empty] at hB
  | qlet _ _ ihsrc ihbody =>
      refine .qlet (ihsrc hag) ?_
      intro p hp
      refine ihbody p hp ?_
      intro i B hB
      exact Env.consN_agree hag i B hB

lemma sumSem_congr {A : Ty} {xs : List (ℝ × Term)} {vals vals' : Nat → Sem A}
    (h : ∀ j, j < xs.length → vals j = vals' j) :
    sumSem A xs vals = sumSem A xs vals' := by
  unfold sumSem
  congr 1
  apply List.map_congr_left
  intro j hj
  simp [List.mem_range] at hj
  simp [h j hj]

lemma letcaseSem_congr {m n : Nat} {A : Ty} {ρ : Op n} {vals vals' : Nat → Sem A}
    (h : ∀ i, i < 2 ^ m → vals i = vals' i) :
    letcaseSem m n A ρ vals = letcaseSem m n A ρ vals' := by
  unfold letcaseSem
  congr 1
  apply List.map_congr_left
  intro i _
  simp [h i.1 i.2]

lemma qletSem_congr {A : Ty} {n : Nat} {ρ : Op n}
    {vals vals' : List (Op 1) → Sem A}
    (h : ∀ p ∈ combinedDecomposition n ρ, vals p.2 = vals' p.2) :
    qletSem A n ρ vals = qletSem A n ρ vals' := by
  unfold qletSem
  congr 1
  apply List.map_congr_left
  intro p hp
  simp [h p hp]

end LambdaRhoCirc
