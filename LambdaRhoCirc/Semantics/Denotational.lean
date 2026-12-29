module

public import LambdaRhoCirc.Quantum.MatrixLemmas
public import LambdaRhoCirc.Quantum.PauliProp
public import LambdaRhoCirc.Semantics.SubstitutionLemma
public import LambdaRhoCirc.Semantics.Typing

/-!
# Denotational semantics

Section 4 of arXiv:2608.29380 interprets types by density matrices and
completely positive maps. The 2026 sum rule allows negative coefficients,
so a well-typed combination need not stay inside the density-matrix cone,
and a sum of completely positive maps need not be completely positive.
The interpretation below is therefore taken over raw operators. Ground
types `n` and `(m, n)` are interpreted as the full matrix space `Op n`.
A function type `A ⊸ B` is interpreted as functions from `⟦A⟧` to `⟦B⟧`,
with addition and real scaling defined pointwise. The linearity theorem
shows that every denoted function is real-linear, so this function space
behaves as the linear-map space: sums of functions are defined, and
application is linear in the function. The interpretation is total:
measurement and `letcase^∘` are defined on every operator, and a vanishing
Born weight contributes the zero operator.

The semantic substitution lemma is Lemma 12 of Appendix C.5, stated for
the de Bruijn substitution used by beta reduction.
-/

@[expose] public section

open Matrix
open scoped Kronecker

namespace LambdaRhoCirc

/-- Semantic domains. Ground types are raw operators. Function types are
functions, with the vector-space operations defined pointwise. -/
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

/-- A valuation assigns a semantic value to every used slot of `Γ`. -/
def Env (Γ : Ctx) :=
  ∀ i A, Γ i = some A → Sem A

/-- Transport a semantic value along an equality of types. -/
def semCast {A B : Ty} (h : A = B) (v : Sem A) : Sem B :=
  h ▸ v

/-- Extend a valuation by a value for the innermost binder. -/
def Env.cons {Γ : Ctx} {A : Ty} (θ : Env Γ) (v : Sem A) :
    Env (Ctx.cons (some A) Γ) :=
  fun i B h =>
    match i with
    | 0 =>
        have hBA : B = A := Option.some.inj (by simpa [Ctx.cons_zero] using h.symm)
        semCast hBA.symm v
    | j + 1 =>
        θ j B (by simpa [Ctx.cons_succ] using h)

/-- Restrict a valuation to the left half of a split. -/
def Env.left {Γ Γ1 Γ2 : Ctx} (θ : Env Γ) (hs : Split Γ Γ1 Γ2) : Env Γ1 :=
  fun i A h => θ i A (by
    have hi : Γ1 i ≠ none := by simp [h]
    have := (hs.left_used hi).1
    simpa [this] using h)

/-- Restrict a valuation to the right half of a split. -/
def Env.right {Γ Γ1 Γ2 : Ctx} (θ : Env Γ) (hs : Split Γ Γ1 Γ2) : Env Γ2 :=
  fun i A h => θ i A (by
    have hi : Γ2 i ≠ none := by simp [h]
    have := (hs.right_used hi).1
    simpa [this] using h)

/-- The valuation of a singleton context. -/
def Env.single {A : Ty} (v : Sem A) : Env (Ctx.single A) :=
  fun i B h =>
    match i with
    | 0 =>
        have hBA : B = A := Option.some.inj (by
          simpa [Ctx.single, Ctx.cons_zero] using h.symm)
        semCast hBA.symm v
    | j + 1 => by
        simp [Ctx.single, Ctx.cons_succ, Ctx.empty] at h

/-- Extend a valuation by `n` innermost values of type `1`. -/
def Env.consN :
    (n : Nat) → {Γ : Ctx} → Env Γ → (Fin n → Sem (.dens 1)) →
      Env (Ctx.consN n (some (.dens 1)) Γ)
  | 0, _, θ, _ => θ
  | n + 1, _, θ, vs =>
      Env.cons (Env.consN n θ fun i => vs i.succ) (vs 0)

/-- Total post-measurement operator. A vanishing Born weight returns zero,
so the surrounding coefficient annihilates the branch. -/
noncomputable def postMeasTotal {n : Nat} (π ρ : Op n) : Op n :=
  let p := bornProb π ρ
  if p = 0 then 0 else ((p : ℂ)⁻¹) • (π * ρ * π.conjTranspose)

/-- Measurement as the sum of the conjugated padded projectors. -/
noncomputable def measureOp {m n : Nat} (h : m ≤ n) (ρ : Op n) : Op n :=
  ∑ i : Qubit m,
    let π := padRight h (basisProj m i)
    π * ρ * π.conjTranspose

/-- Look up the branch of a `letcase^∘` whose length is `2^m`. -/
def branchAt (branches : List Term) (m : Nat) (hlen : branches.length = 2 ^ m)
    (i : Fin (2 ^ m)) : Term :=
  branches.get ⟨i.val, by simp [hlen]⟩

lemma branchAt_mem (branches : List Term) (m : Nat)
    (hlen : branches.length = 2 ^ m) (i : Fin (2 ^ m)) :
    branchAt branches m hlen i ∈ branches :=
  List.get_mem _ _

/-- Fold a real linear combination in a semantic domain. -/
noncomputable def semSum (A : Ty) : List (ℝ × Sem A) → Sem A
  | [] => semZero A
  | p :: ps => semAdd A (semSmul A p.1 p.2) (semSum A ps)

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
    (h : Typing Γ (.dens n ρ) A) : A = .dens n := by
  cases h with
  | densAx _ => rfl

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
    ∀ p ∈ xs, Typing Γ p.2 A := by
  cases h with
  | sum _ _ hall => exact hall

lemma sem_typing_qlet_inv {Γ : Ctx} {n : Nat} {t s : Term} {A : Ty}
    (h : Typing Γ (.qlet n t s) A) :
    ∃ Γ1 Γ2, Split Γ Γ1 Γ2 ∧ Typing Γ1 t (.dens n) ∧
      Typing (Ctx.consN n (some (.dens 1)) Γ2) s A := by
  cases h with
  | qlet hs ht hsbody => exact ⟨_, _, hs, ht, hsbody⟩

/-- Padded computational-basis projector, or zero when the type side
condition `m ≤ n` is unavailable. -/
noncomputable def padProj (m n : Nat) (i : Fin (2 ^ m)) : Op n :=
  if h : m ≤ n then
    padRight h (basisProj m i)
  else
    0

open Classical

/-- Choose a witness from a nonempty existential. -/
noncomputable def chooseExists {α : Sort*} {p : α → Prop} (h : ∃ x, p x) : α :=
  Classical.choose h

/-- Denotation of a well-typed term under a valuation. The recursion is on
the term. Subderivations are recovered by inversion, using classical choice
because `Typing` is a proposition. -/
noncomputable def denote {Γ : Ctx} {t : Term} {A : Ty}
    (θ : Env Γ) (ht : Typing Γ t A) : Sem A :=
  match t, ht with
  | .var i, ht => θ i A (sem_typing_var_inv ht)
  | .lam body, ht =>
      match A with
      | .lolli _ B =>
          fun v => denote (θ.cons v) (sem_typing_lam_inv (A := _) (B := B) ht)
      | _ => semZero _
  | .app fn arg, ht =>
      let h := sem_typing_app_inv ht
      let Γ1 := Classical.choose h
      let h1 := Classical.choose_spec h
      let Γ2 := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let Aarg := Classical.choose h2
      let h3 := Classical.choose_spec h2
      (denote (θ.left h3.1) h3.2.1) (denote (θ.right h3.1) h3.2.2)
  | .dens n ρ, ht =>
      semCast (sem_typing_dens_inv ht).symm ρ
  | .unitary m U body, ht =>
      let h := sem_typing_unitary_inv ht
      let n := Classical.choose h
      let h' := Classical.choose_spec h
      semCast h'.1.symm (evolve (padRight h'.2.1 U) (denote θ h'.2.2))
  | .meas m body, ht =>
      let h := sem_typing_meas_inv ht
      let n := Classical.choose h
      let h' := Classical.choose_spec h
      semCast h'.1.symm (measureOp h'.2.1 (denote θ h'.2.2))
  | .tensor left right, ht =>
      let h := sem_typing_tensor_inv ht
      let Γ1 := Classical.choose h
      let h1 := Classical.choose_spec h
      let Γ2 := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let n := Classical.choose h2
      let h3 := Classical.choose_spec h2
      let m := Classical.choose h3
      let h4 := Classical.choose_spec h3
      semCast h4.1.symm
        (kronOp (denote (θ.left h4.2.1) h4.2.2.1)
          (denote (θ.right h4.2.1) h4.2.2.2))
  | .letcase m scrut branches, ht =>
      let h := sem_typing_letcase_inv ht
      let n := Classical.choose h
      let h' := Classical.choose_spec h
      let ρ : Op n := denote θ h'.2.2
      semSum A ((List.finRange (2 ^ m)).map fun i =>
        let π := padProj m (Classical.choose h) i
        let p := bornProb π ρ
        (p, denote (Env.single (A := Ty.dens n) (postMeasTotal π ρ))
          (h'.2.1 branches[i.val] (List.getElem_mem (by simp [h'.1])))))
  | .sum xs, ht =>
      semSum A (xs.attach.map fun p =>
        (p.1.1, denote θ (sem_typing_sum_inv ht p.1 p.2)))
  | .qlet n src body, ht =>
      let h := sem_typing_qlet_inv ht
      let Γ1 := Classical.choose h
      let h1 := Classical.choose_spec h
      let Γ2 := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let ρ : Op n := denote (θ.left h2.1) h2.2.1
      semSum A ((combinedDecomposition n ρ).attach.map fun p =>
        let hlen := combinedDecomposition_factors_length (ρ := ρ) p.2
        (p.1.1, denote
          (Env.consN n (θ.right h2.1) fun i =>
            p.1.2.get ⟨i.val, by simp [hlen]⟩)
          h2.2.2))
termination_by sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals try omega
  · have hi : i.val < branches.length := by simp [h'.1]
    have := List.sizeOf_lt_of_mem (List.getElem_mem hi)
    omega
  · have hp := List.sizeOf_lt_of_mem p.2
    have hs : sizeOf (p.1).2 < sizeOf p.1 := by
      rcases p with ⟨⟨c, u⟩, hp⟩
      simp
    omega

end LambdaRhoCirc
