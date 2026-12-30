module

public import LambdaRhoCirc.Semantics.Progress
public import LambdaRhoCirc.Semantics.SemanticSubstitution
public import LambdaRhoCirc.Quantum.MatrixLemmas
public import LambdaRhoCirc.Quantum.PauliLemmas

/-!
# Soundness

Theorem 5.4 of arXiv:2608.29380, following Appendix C.6. A well-typed term
denotes a value of its type, so the comparison does not use the default
value of an ill-typed term.

The `letcase^∘` clause of Section 4 divides by the Born weight. Section 3.4
allows negative coefficients, and a well-typed measurement can have Born
weight zero while `π ρ π†` is nonzero. The clause is then undefined. The
rewrite rule and the total denotation use the same default post-measurement
matrix, so the main `letcase^∘` rule can still be compared. The
distributivity rule `letcaseSum` does not preserve the denotation: the
combined scrutinee drops an outcome whose total weight vanishes, while the
distributed reduct keeps the contributions of the summands.
-/

@[expose] public section

open Matrix
open scoped Kronecker

namespace LambdaRhoCirc

/-- `θ` respects `Γ` when every used index carries a value of the declared type. -/
def Models (θ : Env) (Γ : Ctx) : Prop :=
  ∀ i A, Γ i = some A → (θ i).ty = A

lemma Models.cons {θ : Env} {Γ : Ctx} {A : Ty} {v : Val}
    (hθ : Models θ Γ) (hv : v.ty = A) :
    Models (θ.cons v) (Ctx.cons (some A) Γ) := by
  intro i B hB
  cases i with
  | zero =>
      simp [Ctx.cons] at hB
      subst hB
      simpa using hv
  | succ i =>
      simp [Ctx.cons_succ] at hB
      simpa using hθ i B hB

lemma Models.consN {θ : Env} {Γ : Ctx} {n : Nat} {vs : List Val}
    (hθ : Models θ Γ) (hlen : vs.length = n)
    (hvs : ∀ v ∈ vs, v.ty = .dens 1) :
    Models (θ.consList vs) (Ctx.consN n (some (.dens 1)) Γ) := by
  intro i A hA
  by_cases hi : i < n
  · have hvsLen : i < vs.length := hlen ▸ hi
    have hty := hvs vs[i] (List.getElem_mem hvsLen)
    have hslot : Ctx.consN n (some (.dens 1)) Γ i = some (.dens 1) :=
      Ctx.consN_of_lt hi
    rw [hslot] at hA
    cases hA
    simpa [Env.consList_lt hvsLen] using hty
  · have hge : n ≤ i := Nat.le_of_not_lt hi
    have hslot : Ctx.consN n (some (.dens 1)) Γ i = Γ (i - n) :=
      Ctx.consN_of_ge hge
    rw [hslot] at hA
    have hlen' : vs.length ≤ i := hlen ▸ hge
    simpa [Env.consList_ge hlen', hlen] using hθ (i - n) A hA

lemma proj_of_ty {A : Ty} {v : Val} (h : v.ty = A) : v.proj A = h ▸ v.val := by
  simp [Val.proj, h]

lemma val_eq_of_ty {A : Ty} {v : Val} (h : v.ty = A) : v = ⟨A, v.proj A⟩ := by
  cases v with
  | mk ty val =>
      cases h
      simp [Val.proj]

lemma sameTy_of_size (k : Nat)
    (ih : ∀ {Γ : Ctx} {θ : Env} {t : Term} {A : Ty},
      Term.size t ≤ k → Models θ Γ → Typing Γ t A → (denote θ t).ty = A)
    (θ : Env) (Γ : Ctx) (A : Ty) (hθ : Models θ Γ) :
    ∀ (ps : List (ℝ × Term)) {xs : List (ℝ × Term)},
      Term.size (.sum xs) ≤ k + 1 →
      (∀ p ∈ xs, Typing Γ p.2 A) →
      (∀ p ∈ ps, p ∈ xs) →
      sameTy θ A ps = true
  | [], _, _, _, _ => by simp [sameTy]
  | q :: qs, xs, hsz, hall, hmem => by
      have hszq : Term.size q.2 ≤ k :=
        Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Term.size_lt_sum (hmem q (by simp))) hsz)
      have hq := ih hszq hθ (hall q (hmem q (by simp)))
      have htail :=
        sameTy_of_size k ih θ Γ A hθ qs hsz hall (fun p hp => hmem p (by simp [hp]))
      simp [sameTy, hq, htail]

/-- A well-typed term denotes a value of its type. -/
theorem denote_typed_le : ∀ k : Nat, ∀ {Γ : Ctx} {θ : Env} {t : Term} {A : Ty},
    Term.size t ≤ k → Models θ Γ → Typing Γ t A → (denote θ t).ty = A := by
  intro k
  induction k with
  | zero =>
      intro Γ θ t A hsz _ _
      have := Term.size_pos t
      omega
  | succ k ih =>
      intro Γ θ t A hsz hθ ht
      cases ht with
      | ax h =>
          simpa [denote] using hθ _ _ h
      | @lolliI Γ body A B hbody =>
          simp [denote]
      | @lolliE Γ Γ1 Γ2 fn arg A B hs hfn harg =>
          have hszf : Term.size fn ≤ k :=
            Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Term.size_lt_appL fn arg) hsz)
          have hsza : Term.size arg ≤ k :=
            Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Term.size_lt_appR fn arg) hsz)
          have hθ1 : Models θ Γ1 := by
            intro i C hC
            cases hs i with
            | inl h => exact hθ i C (h.1 ▸ hC)
            | inr h => simp [h.2] at hC
          have hθ2 : Models θ Γ2 := by
            intro i C hC
            cases hs i with
            | inl h => simp [h.2] at hC
            | inr h => exact hθ i C (h.1 ▸ hC)
          have hf := ih hszf hθ1 hfn
          have ha := ih hsza hθ2 harg
          cases hfn' : denote θ fn with
          | mk ty fnv =>
              cases harg' : denote θ arg with
              | mk ty' argv =>
                  simp [hfn'] at hf
                  simp [harg'] at ha
                  subst hf; subst ha
                  simp [denote, hfn', harg', Val.apply]
      | densAx _ =>
          simp [denote]
      | @unitary Γ m n U t hle _ ht =>
          have hsz' : Term.size t ≤ k :=
            Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Term.size_lt_unitary m U t) hsz)
          have ht' := ih hsz' hθ ht
          cases hden : denote θ t with
          | mk ty val =>
              simp [hden] at ht'
              subst ht'
              simp [denote, hden, Val.asDens, hle]
      | @meas Γ m n t hle ht =>
          have hsz' : Term.size t ≤ k :=
            Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Term.size_lt_meas m t) hsz)
          have ht' := ih hsz' hθ ht
          cases hden : denote θ t with
          | mk ty val =>
              simp [hden] at ht'
              subst ht'
              simp [denote, hden, Val.asDens, hle]
      | @tensor Γ Γ1 Γ2 t r n m hs ht hr =>
          have hszt : Term.size t ≤ k :=
            Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Term.size_lt_tensorL t r) hsz)
          have hszr : Term.size r ≤ k :=
            Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Term.size_lt_tensorR t r) hsz)
          have hθ1 : Models θ Γ1 := by
            intro i C hC
            cases hs i with
            | inl h => exact hθ i C (h.1 ▸ hC)
            | inr h => simp [h.2] at hC
          have hθ2 : Models θ Γ2 := by
            intro i C hC
            cases hs i with
            | inl h => simp [h.2] at hC
            | inr h => exact hθ i C (h.1 ▸ hC)
          have ht' := ih hszt hθ1 ht
          have hr' := ih hszr hθ2 hr
          cases hdt : denote θ t with
          | mk ty ρ =>
              cases hdr : denote θ r with
              | mk ty' σ =>
                  simp [hdt] at ht'
                  simp [hdr] at hr'
                  subst ht'; subst hr'
                  simp [denote, hdt, hdr, Val.asDens]
      | @letcase Γ m n scrut branches A hlen hbr hscr =>
          have hszs : Term.size scrut ≤ k :=
            Nat.le_of_lt_succ
              (Nat.lt_of_lt_of_le (Term.size_lt_letcase_scrut m scrut branches) hsz)
          have hs := ih hszs hθ hscr
          -- branch type
          have hbranch : ∀ b ∈ branches, (denote (θ.cons ⟨.dens n, (0 : Op n)⟩) b).ty = A := by
            intro b hb
            have hszb : Term.size b ≤ k :=
              Nat.le_of_lt_succ
                (Nat.lt_of_lt_of_le (Term.size_lt_letcase_branch hb) hsz)
            have hmodel : Models (θ.cons ⟨.dens n, (0 : Op n)⟩) (Ctx.single (.dens n)) := by
              intro i C hC
              cases i with
              | zero =>
                  simp [Ctx.single, Ctx.cons] at hC
                  subst hC
                  rfl
              | succ i =>
                  simp [Ctx.single, Ctx.cons_succ, Ctx.empty] at hC
            exact ih hszb hmodel (hbr b hb)
          cases branches with
          | nil =>
              have : 2 ^ m ≠ 0 := pow_ne_zero m (by decide)
              simp at hlen
              exact (this hlen.symm).elim
          | cons b bs =>
              have hb := hbranch b (by simp)
              cases hscr' : denote θ scrut with
              | mk ty ρ =>
                  simp [hscr'] at hs
                  subst hs
                  simp [denote, hscr', branchTy, hb]
      | @sum Γ xs A hne _ hall =>
          cases xs with
          | nil => exact (hne rfl).elim
          | cons p ps =>
              have hszp : Term.size p.2 ≤ k :=
                Nat.le_of_lt_succ
                  (Nat.lt_of_lt_of_le (Term.size_lt_sum (by simp)) hsz)
              have hp := ih hszp hθ (hall p (by simp))
              have hsame : sameTy θ A ps = true :=
                sameTy_of_size k ih θ Γ A hθ ps hsz hall (fun q hq => by simp [hq])
              simp [denote, denoteSum, hp, hsame]
      | @qlet Γ Γ1 Γ2 n src body A hs hsrc hbody =>
          have hszs : Term.size src ≤ k :=
            Nat.le_of_lt_succ
              (Nat.lt_of_lt_of_le (Term.size_lt_qlet_src n src body) hsz)
          have hszb : Term.size body ≤ k :=
            Nat.le_of_lt_succ
              (Nat.lt_of_lt_of_le (Term.size_lt_qlet_body n src body) hsz)
          have hθ1 : Models θ Γ1 := by
            intro i C hC
            cases hs i with
            | inl h => exact hθ i C (h.1 ▸ hC)
            | inr h => simp [h.2] at hC
          have hθ2 : Models θ Γ2 := by
            intro i C hC
            cases hs i with
            | inl h => simp [h.2] at hC
            | inr h => exact hθ i C (h.1 ▸ hC)
          have hs' := ih hszs hθ1 hsrc
          let zeros := List.replicate n (⟨.dens 1, (0 : Op 1)⟩ : Val)
          have hzeros : zeros.length = n := by simp [zeros]
          have hzty : ∀ v ∈ zeros, v.ty = .dens 1 := by
            intro v hv
            simp [zeros] at hv
            simp [hv]
          have hb := ih hszb (Models.consN hθ2 hzeros hzty) hbody
          cases hsrc' : denote θ src with
          | mk ty ρ =>
              simp [hsrc'] at hs'
              subst hs'
              simp [denote, hsrc', Val.asDens, zeros, hb]

theorem denote_typed {Γ : Ctx} {θ : Env} {t : Term} {A : Ty}
    (hθ : Models θ Γ) (ht : Typing Γ t A) : (denote θ t).ty = A :=
  denote_typed_le (Term.size t) (Nat.le_refl _) hθ ht

lemma models_empty : Models Env.empty Ctx.empty := by
  intro i A h
  simp [Ctx.empty] at h

/-! ## A signed `letcaseSum` counterexample -/

lemma sum_qubit2 (f : Qubit 2 → ℂ) : ∑ x, f x = f 0 + f 1 + f 2 + f 3 := by
  erw [Fin.sum_univ_four]

lemma mul_entry (A B : Op 2) (i j : Qubit 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j := by
  simp [Matrix.mul_apply, sum_qubit2]

lemma symm_eval (k : Fin 4) :
    (prodIndexEquiv 1 1).symm k =
      (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩) := by
  apply Prod.ext <;> apply Fin.ext <;> rfl

noncomputable def π0 : Op 2 := padRight (by decide : 1 ≤ 2) (basisProj 1 0)
noncomputable def π1m : Op 2 := padRight (by decide : 1 ≤ 2) (basisProj 1 1)

lemma π0_apply (i j : Qubit 2) :
    π0 i j = if i = j ∧ i.val / 2 = 0 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [π0, padRight, basisProj, idOp, kronOp, castOp, symm_eval]

lemma π1m_apply (i j : Qubit 2) :
    π1m i j = if i = j ∧ i.val / 2 = 1 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [π1m, padRight, basisProj, idOp, kronOp, castOp, symm_eval]

lemma π0_herm : π0.conjTranspose = π0 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [conjTranspose_apply, π0_apply]
  · simp [conjTranspose_apply, π0_apply, h, Ne.symm h]

lemma π1m_herm : π1m.conjTranspose = π1m := by
  ext i j
  by_cases h : i = j
  · subst h; simp [conjTranspose_apply, π1m_apply]
  · simp [conjTranspose_apply, π1m_apply, h, Ne.symm h]

noncomputable def plus : Op 1 := pauliProj .X 0
noncomputable def minus : Op 1 := pauliProj .X 1
noncomputable def rhoPlus : Op 2 := kronOp proj0 plus
noncomputable def rhoMinus : Op 2 := kronOp proj0 minus
noncomputable def rhoOne : Op 2 := kronOp proj1 proj0
noncomputable def block : Op 2 := rhoPlus - rhoMinus + rhoOne

lemma rhoPlus_apply (i j : Qubit 2) :
    rhoPlus i j = if i.val / 2 = 0 ∧ j.val / 2 = 0 then (1 / 2 : ℂ) else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [rhoPlus, plus, kronOp, proj0, pauliProj, symm_eval]

lemma rhoMinus_apply (i j : Qubit 2) :
    rhoMinus i j =
      if i.val / 2 = 0 ∧ j.val / 2 = 0 then
        (if i = j then (1 / 2 : ℂ) else (-1 / 2 : ℂ))
      else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [rhoMinus, minus, kronOp, proj0, pauliProj, symm_eval]

lemma rhoOne_apply (i j : Qubit 2) :
    rhoOne i j = if i = 2 ∧ j = 2 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [rhoOne, kronOp, proj0, proj1, symm_eval]

lemma block_apply (i j : Qubit 2) :
    block i j = rhoPlus i j - rhoMinus i j + rhoOne i j := by
  simp [block]

lemma block_01 : block 0 1 = 1 := by
  simp [block_apply, rhoPlus_apply, rhoMinus_apply, rhoOne_apply]
  norm_num

lemma rhoOne_01 : rhoOne 0 1 = 0 := by
  simp [rhoOne_apply]

lemma π0_mul_left (ρ : Op 2) (i j : Qubit 2) :
    (π0 * ρ) i j = if i.val / 2 = 0 then ρ i j else 0 := by
  rw [mul_entry]
  fin_cases i <;> simp [π0_apply]

lemma π1m_mul_left (ρ : Op 2) (i j : Qubit 2) :
    (π1m * ρ) i j = if i.val / 2 = 1 then ρ i j else 0 := by
  rw [mul_entry]
  fin_cases i <;> simp [π1m_apply]

lemma sandwich0_apply (ρ : Op 2) (i j : Qubit 2) :
    (π0 * ρ * π0) i j =
      if i.val / 2 = 0 ∧ j.val / 2 = 0 then ρ i j else 0 := by
  rw [mul_entry]
  fin_cases j <;> simp [π0_mul_left, π0_apply]

lemma sandwich1_apply (ρ : Op 2) (i j : Qubit 2) :
    (π1m * ρ * π1m) i j =
      if i.val / 2 = 1 ∧ j.val / 2 = 1 then ρ i j else 0 := by
  rw [mul_entry]
  fin_cases j <;> simp [π1m_mul_left, π1m_apply]

lemma born_eq_trace (π ρ : Op 2) (hπ : π.conjTranspose = π) (hidem : π * π = π) :
    bornProb π ρ = (π * ρ).trace.re := by
  simp [bornProb, hπ, hidem]

lemma π0_idem : π0 * π0 = π0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [π0_mul_left, π0_apply]

lemma π1m_idem : π1m * π1m = π1m := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [π1m_mul_left, π1m_apply]

lemma born0_block : bornProb π0 block = 0 := by
  rw [born_eq_trace π0 block π0_herm π0_idem]
  simp [Matrix.trace, Matrix.diag, sum_qubit2, π0_mul_left, block_apply,
    rhoPlus_apply, rhoMinus_apply, rhoOne_apply]

lemma sandwich0_block_01 : (π0 * block * π0) 0 1 = 1 := by
  rw [sandwich0_apply, block_01]
  simp

lemma measure_eq (ρ : Op 2) :
    measureOp (by decide : 1 ≤ 2) ρ = π0 * ρ * π0 + π1m * ρ * π1m := by
  have htwo : (∑ c : Qubit 1,
      padRight (by decide : 1 ≤ 2) (basisProj 1 c) * ρ *
        (padRight (by decide : 1 ≤ 2) (basisProj 1 c)).conjTranspose) =
      π0 * ρ * π0.conjTranspose + π1m * ρ * π1m.conjTranspose := by
    erw [Fin.sum_univ_two]
    rfl
  simpa [measureOp, π0_herm, π1m_herm] using htwo

lemma measure_rhoPlus : measureOp (by decide : 1 ≤ 2) rhoPlus = rhoPlus := by
  rw [measure_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sandwich0_apply, sandwich1_apply, rhoPlus_apply]

lemma measure_rhoMinus : measureOp (by decide : 1 ≤ 2) rhoMinus = rhoMinus := by
  rw [measure_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sandwich0_apply, sandwich1_apply, rhoMinus_apply]

lemma measure_rhoOne : measureOp (by decide : 1 ≤ 2) rhoOne = rhoOne := by
  rw [measure_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sandwich0_apply, sandwich1_apply, rhoOne_apply]

lemma measure_block : measureOp (by decide : 1 ≤ 2) block = block := by
  rw [measure_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sandwich0_apply, sandwich1_apply, block_apply, rhoPlus_apply,
      rhoMinus_apply, rhoOne_apply]

lemma isDensity_rhoPlus : IsDensity rhoPlus :=
  isDensity_kronOp isDensity_proj0 (isDensity_pauliProj .X 0)

lemma isDensity_rhoMinus : IsDensity rhoMinus :=
  isDensity_kronOp isDensity_proj0 (isDensity_pauliProj .X 1)

lemma isDensity_rhoOne : IsDensity rhoOne :=
  isDensity_kronOp isDensity_proj1 isDensity_proj0

noncomputable def wPlus : Term := .meas 1 (.dens 2 rhoPlus)
noncomputable def wMinus : Term := .meas 1 (.dens 2 rhoMinus)
noncomputable def wOne : Term := .meas 1 (.dens 2 rhoOne)

noncomputable def soundnessScrut : Term :=
  .sum [(1, wPlus), (-1, wMinus), (1, wOne)]

noncomputable def soundnessBranches : List Term := [.var 0, .var 0]

noncomputable def soundnessLeft : Term :=
  .letcase 1 soundnessScrut soundnessBranches

noncomputable def soundnessRight : Term :=
  .sum [(1, .letcase 1 wPlus soundnessBranches),
    (-1, .letcase 1 wMinus soundnessBranches),
    (1, .letcase 1 wOne soundnessBranches)]

lemma hat_wPlus : HatValue wPlus := .measDens 1 2 rhoPlus
lemma hat_wMinus : HatValue wMinus := .measDens 1 2 rhoMinus
lemma hat_wOne : HatValue wOne := .measDens 1 2 rhoOne

lemma wPlus_ne_wMinus : wPlus ≠ wMinus := by
  intro h
  have : rhoPlus = rhoMinus := by
    injection h with _ hdens
    injection hdens
  have hentry : rhoPlus 0 1 = rhoMinus 0 1 := by rw [this]
  simp [rhoPlus_apply, rhoMinus_apply] at hentry
  norm_num at hentry

lemma denote_wPlus :
    denote Env.empty wPlus = ⟨.meas 1 2, rhoPlus⟩ := by
  simp [wPlus, denote, Val.asDens, measure_rhoPlus]

lemma denote_wMinus :
    denote Env.empty wMinus = ⟨.meas 1 2, rhoMinus⟩ := by
  simp [wMinus, denote, Val.asDens, measure_rhoMinus]

lemma denote_wOne :
    denote Env.empty wOne = ⟨.meas 1 2, rhoOne⟩ := by
  simp [wOne, denote, Val.asDens, measure_rhoOne]

lemma denote_scrut :
    denote Env.empty soundnessScrut = ⟨.meas 1 2, block⟩ := by
  simp [soundnessScrut, denote, denoteSum]
  rw [denote_wPlus]
  cases hM : denote Env.empty wMinus
  cases hO : denote Env.empty wOne
  have hM' := denote_wMinus
  have hO' := denote_wOne
  simp [hM] at hM'
  simp [hO] at hO'
  cases hM'
  cases hO'
  subst_vars
  simp [sameTy, summandSem]
  rw [hM, hO]
  simp [semSum, semAdd, semSmul, Val.proj]
  ext i j
  simp [block, semZero]
  ring

lemma padProj_zero : padProj 1 2 0 = π0 := by
  simp [padProj, π0]

lemma padProj_one : padProj 1 2 1 = π1m := by
  simp [padProj, π1m]

lemma born0_rhoPlus : bornProb π0 rhoPlus = 1 := by
  rw [born_eq_trace π0 rhoPlus π0_herm π0_idem]
  simp [Matrix.trace, Matrix.diag, sum_qubit2, π0_mul_left, rhoPlus_apply]
  norm_num

lemma born1_rhoPlus : bornProb π1m rhoPlus = 0 := by
  rw [born_eq_trace π1m rhoPlus π1m_herm π1m_idem]
  simp [Matrix.trace, Matrix.diag, sum_qubit2, π1m_mul_left, rhoPlus_apply]

lemma post_rhoPlus : postMeas π0 rhoPlus = rhoPlus := by
  have hp : bornProb π0 rhoPlus ≠ 0 := by
    rw [born0_rhoPlus]; norm_num
  simp [postMeas, born0_rhoPlus, π0_herm]
  ext i j
  simp [sandwich0_apply, rhoPlus_apply]

lemma denote_branch (ρ : Op 2) :
    denote (Env.empty.cons ⟨.dens 2, ρ⟩) (.var 0) = ⟨.dens 2, ρ⟩ := by
  simp [denote]

lemma born1_block : bornProb π1m block = 1 := by
  rw [born_eq_trace π1m block π1m_herm π1m_idem]
  simp [Matrix.trace, Matrix.diag, sum_qubit2, π1m_mul_left, block_apply,
    rhoPlus_apply, rhoMinus_apply, rhoOne_apply]

lemma post_block_one : postMeas π1m block = rhoOne := by
  have hp : bornProb π1m block ≠ 0 := by
    rw [born1_block]; norm_num
  simp [postMeas, born1_block, π1m_herm]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sandwich1_apply, block_apply, rhoPlus_apply, rhoMinus_apply, rhoOne_apply]

lemma born0_rhoMinus : bornProb π0 rhoMinus = 1 := by
  rw [born_eq_trace π0 rhoMinus π0_herm π0_idem]
  simp [Matrix.trace, Matrix.diag, sum_qubit2, π0_mul_left, rhoMinus_apply]
  norm_num

lemma born1_rhoMinus : bornProb π1m rhoMinus = 0 := by
  rw [born_eq_trace π1m rhoMinus π1m_herm π1m_idem]
  simp [Matrix.trace, Matrix.diag, sum_qubit2, π1m_mul_left, rhoMinus_apply]

lemma post_rhoMinus : postMeas π0 rhoMinus = rhoMinus := by
  simp [postMeas, born0_rhoMinus, π0_herm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sandwich0_apply, rhoMinus_apply]

lemma born0_rhoOne : bornProb π0 rhoOne = 0 := by
  rw [born_eq_trace π0 rhoOne π0_herm π0_idem]
  simp [Matrix.trace, Matrix.diag, sum_qubit2, π0_mul_left, rhoOne_apply]

lemma born1_rhoOne : bornProb π1m rhoOne = 1 := by
  rw [born_eq_trace π1m rhoOne π1m_herm π1m_idem]
  simp [Matrix.trace, Matrix.diag, sum_qubit2, π1m_mul_left, rhoOne_apply]

lemma post_rhoOne : postMeas π1m rhoOne = rhoOne := by
  simp [postMeas, born1_rhoOne, π1m_herm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sandwich1_apply, rhoOne_apply]

lemma branchTy_soundness :
    branchTy Env.empty 2 soundnessBranches = .dens 2 := by
  simp [soundnessBranches, branchTy, denote]

lemma denote_letcase_matrix (scrut : Term) (ρ : Op 2)
    (h : denote Env.empty scrut = ⟨.meas 1 2, ρ⟩) :
    denote Env.empty (.letcase 1 scrut soundnessBranches) =
      ⟨.dens 2,
        semSum (.dens 2)
          (letcaseBranchVals Env.empty 1 2 (.dens 2) ρ 0 soundnessBranches)⟩ := by
  simp [denote]
  rw [h]
  simp [branchTy_soundness]
  rfl

lemma branchVals_eq (ρ : Op 2) :
    letcaseBranchVals Env.empty 1 2 (.dens 2) ρ 0 soundnessBranches =
      [(bornProb π0 ρ, postMeas π0 ρ), (bornProb π1m ρ, postMeas π1m ρ)] := by
  simp [soundnessBranches, letcaseBranchVals, padProj_zero, denote, Val.proj]
  rw [padProj_one]
  simp

lemma semSum_two (p q : ℝ) (ρ σ : Op 2) :
    semSum (.dens 2) [(p, ρ), (q, σ)] = p • ρ + q • σ := by
  simp [semSum, semAdd, semSmul, semZero]

lemma denote_left :
    denote Env.empty soundnessLeft = ⟨.dens 2, rhoOne⟩ := by
  rw [soundnessLeft, denote_letcase_matrix soundnessScrut block denote_scrut,
    branchVals_eq, semSum_two, born0_block, born1_block, post_block_one]
  simp

lemma denote_case_plus :
    denote Env.empty (.letcase 1 wPlus soundnessBranches) = ⟨.dens 2, rhoPlus⟩ := by
  rw [denote_letcase_matrix wPlus rhoPlus denote_wPlus, branchVals_eq, semSum_two,
    born0_rhoPlus, born1_rhoPlus, post_rhoPlus]
  simp

lemma denote_case_minus :
    denote Env.empty (.letcase 1 wMinus soundnessBranches) = ⟨.dens 2, rhoMinus⟩ := by
  rw [denote_letcase_matrix wMinus rhoMinus denote_wMinus, branchVals_eq, semSum_two,
    born0_rhoMinus, born1_rhoMinus, post_rhoMinus]
  simp

lemma denote_case_one :
    denote Env.empty (.letcase 1 wOne soundnessBranches) = ⟨.dens 2, rhoOne⟩ := by
  rw [denote_letcase_matrix wOne rhoOne denote_wOne, branchVals_eq, semSum_two,
    born0_rhoOne, born1_rhoOne, post_rhoOne]
  simp

lemma denote_right :
    denote Env.empty soundnessRight = ⟨.dens 2, block⟩ := by
  simp only [soundnessRight, denote, denoteSum]
  have hPlus := denote_case_plus
  simp [denote] at hPlus
  rw [hPlus]
  simp [sameTy, summandSem]
  rw [denote_case_minus, denote_case_one]
  simp [semSum, semAdd, semSmul, Val.proj]
  ext i j
  simp [block, semZero]
  ring

lemma denote_left_ne_right :
    denote Env.empty soundnessLeft ≠ denote Env.empty soundnessRight := by
  intro h
  rw [denote_left, denote_right] at h
  have hval : rhoOne = block := by
    injection h
  have : rhoOne 0 1 = block 0 1 := by rw [hval]
  simp [rhoOne_01, block_01] at this

lemma typing_branch :
    Typing (Ctx.single (.dens 2)) (.var 0) (.dens 2) :=
  Typing.ax (by simp [Ctx.single, Ctx.cons])

lemma typing_soundnessLeft :
    Typing Ctx.empty soundnessLeft (.dens 2) := by
  refine Typing.letcase (n := 2) (by simp [soundnessBranches]) ?_ ?_
  · intro t ht
    simp [soundnessBranches] at ht
    subst ht
    exact typing_branch
  · refine Typing.sum (by simp) (by simp) ?_
    intro p hp
    simp at hp
    rcases hp with hp | hp | hp
    · subst hp
      exact Typing.meas (by decide) (Typing.densAx isDensity_rhoPlus)
    · subst hp
      exact Typing.meas (by decide) (Typing.densAx isDensity_rhoMinus)
    · subst hp
      exact Typing.meas (by decide) (Typing.densAx isDensity_rhoOne)

lemma soundnessLeft_step : Step soundnessLeft soundnessRight := by
  refine Step.letcaseSum 1 [(1, wPlus), (-1, wMinus), (1, wOne)] soundnessBranches ?_
  intro p hp
  simp at hp
  rcases hp with hp | hp | hp
  · subst hp; exact hat_wPlus
  · subst hp; exact hat_wMinus
  · subst hp; exact hat_wOne

/-- The distributivity rule `letcaseSum` does not preserve denotation.
The scrutinee is a well-typed sum of measurements whose total Born weight
for outcome `0` is zero, while `π₀ ρ π₀†` is nonzero. The paper's
`letcase^∘` clause divides by that weight, so the clause is undefined on
the redex. Under the total convention used by the rewrite rule, the redex
denotes `rhoOne` and the reduct denotes `block`. -/
theorem soundness_counterexample :
    Typing Ctx.empty soundnessLeft (.dens 2) ∧
      Step soundnessLeft soundnessRight ∧
      denote Env.empty soundnessLeft ≠ denote Env.empty soundnessRight ∧
      bornProb π0 block = 0 ∧
      (π0 * block * π0) 0 1 ≠ 0 :=
  ⟨typing_soundnessLeft, soundnessLeft_step, denote_left_ne_right, born0_block,
    by simp [sandwich0_block_01]⟩

/-- Theorem 5.4, as stated, does not hold for the calculus of Tables 2 and 4
with the coefficient revision of Section 3.4. -/
theorem not_soundness :
    ¬ ∀ (θ : Env) (t r : Term),
        Typing Ctx.empty t (.dens 2) → Step t r →
          denote θ t = denote θ r := by
  intro h
  exact denote_left_ne_right
    (h Env.empty _ _ typing_soundnessLeft soundnessLeft_step)

end LambdaRhoCirc
