module

public import LambdaRhoCirc.Semantics.Adequacy
public import LambdaRhoCirc.Semantics.StrongNormalisation

/-!
# Adequacy for the repaired semantics (Theorem 5.5)

Using Strong Normalisation (Theorem 5.3) and a relaxed typing invariant
`WTyping` that tracks unit-trace Hermitian matrices (`IsUnitHerm`) on
nonzero-weight branches and drops the positive-semidefiniteness side
condition, we establish:

1. Subject Reduction (`wtyping_subject_reduction`), Progress
   (`wtyping_progress`), and Repaired Soundness (`wtyping_soundness`)
   for `WTyping`.
2. Ground Normalisation (`ground_normalisation`): every closed well-typed
   ground term `⊢ t : n` reduces in finitely many steps to a unit-trace
   Hermitian matrix constant `.dens n ρ` whose matrix equals its repaired
   denotation.
3. Adequacy for the repaired semantics (`adequacy_repaired`): for closed
   well-typed terms `t, r : A`, equality of repaired denotations implies
   observational equivalence up to unit-trace Hermitian matrix normal forms
   (`ObsEqHerm`).
4. Why the positive-semidefinite requirement in literal `ObsEq` cannot hold
   even for `t = r`: `subjectReductionCounterTerm` is closed, well typed of
   type `1`, and reduces only to `.dens 1 subjectReductionCounterMatrix`,
   which is unit-trace Hermitian but not positive semidefinite
   (`not_adequacy_repaired_density`).
-/

@[expose] public section

open Matrix
open scoped Kronecker Classical

namespace LambdaRhoCirc.Repaired

/-! ## Unit-trace Hermitian matrices -/

/-- A matrix is unit-trace Hermitian if it is Hermitian and has trace `1`.
This class is closed under every matrix rewrite rule, including affine real
linear combinations with negative weights. -/
def IsUnitHerm {n : Nat} (ρ : Op n) : Prop :=
  ρ.IsHermitian ∧ ρ.trace = 1

lemma isUnitHerm_of_isDensity {n : Nat} {ρ : Op n} (h : IsDensity ρ) :
    IsUnitHerm ρ :=
  ⟨h.1, h.2.2⟩

lemma isUnitHerm_evolve {n : Nat} {U ρ : Op n} (hU : IsUnitary U)
    (hρ : IsUnitHerm ρ) : IsUnitHerm (evolve U ρ) := by
  constructor
  · change (U * ρ * Uᴴ)ᴴ = U * ρ * Uᴴ
    simp [Matrix.mul_assoc, hρ.1.eq]
  · simp only [evolve]
    rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, hρ.2]

lemma isUnitHerm_kronOp {n m : Nat} {ρ : Op n} {σ : Op m}
    (hρ : IsUnitHerm ρ) (hσ : IsUnitHerm σ) : IsUnitHerm (kronOp ρ σ) := by
  refine ⟨isHermitian_kronOp hρ.1 hσ.1, ?_⟩
  rw [trace_kronOp, hρ.2, hσ.2, mul_one]

lemma sum_bornProb_unitHerm {m n : Nat} (h : m ≤ n) {ρ : Op n}
    (hρ : IsUnitHerm ρ) :
    ∑ i : Qubit m, bornProb (padRight h (basisProj m i)) ρ = 1 := by
  have hproj : ∀ i, (padRight h (basisProj m i)).IsHermitian ∧
      padRight h (basisProj m i) * padRight h (basisProj m i) =
        padRight h (basisProj m i) :=
    fun i => pad_basisProj_hermitian_idem h i
  have hre : ∀ i, bornProb (padRight h (basisProj m i)) ρ =
      ((padRight h (basisProj m i) * ρ).trace).re :=
    fun i => bornProb_eq_trace_re (hproj i).1 (hproj i).2
  have hsumtr :
      ∑ i : Qubit m, (padRight h (basisProj m i) * ρ).trace =
        ((∑ i : Qubit m, padRight h (basisProj m i)) * ρ).trace := by
    simp [Matrix.sum_mul, trace_sum]
  have hsumc :
      ∑ i : Qubit m, (padRight h (basisProj m i) * ρ).trace = (1 : ℂ) := by
    rw [hsumtr, sum_pad_basisProj, one_mul, hρ.2]
  have hsumr :
      ∑ i : Qubit m, ((padRight h (basisProj m i) * ρ).trace).re = 1 := by
    have hreSum := congrArg Complex.re hsumc
    have hreSum' : (∑ i : Qubit m, (padRight h (basisProj m i) * ρ).trace).re = 1 := by
      simpa using hreSum
    rw [Complex.re_sum] at hreSum'
    exact hreSum'
  simpa [hre] using hsumr

lemma isUnitHerm_postMeas {n : Nat} {π ρ : Op n}
    (hπH : π.IsHermitian) (hπI : π * π = π) (hρ : IsUnitHerm ρ)
    (hp : bornProb π ρ ≠ 0) :
    IsUnitHerm (postMeas π ρ) := by
  have htr_eq : (π * ρ * πᴴ).trace = (π * ρ).trace := by
    rw [hπH.eq, Matrix.trace_mul_cycle, hπI]
  have hstar : star ((π * ρ).trace) = (π * ρ).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hρ.1.eq, hπH.eq, trace_mul_comm]
  have hreal : (((π * ρ).trace).re : ℂ) = (π * ρ).trace :=
    Complex.conj_eq_iff_re.mp (by simpa [Complex.star_def] using hstar)
  have hbp : bornProb π ρ = ((π * ρ).trace).re := bornProb_eq_trace_re hπH hπI
  have htr_bp : (π * ρ * πᴴ).trace = (bornProb π ρ : ℂ) := by
    rw [htr_eq, hbp, hreal]
  simp only [postMeas, hp, ↓reduceIte]
  constructor
  · change (((bornProb π ρ : ℂ))⁻¹ • (π * ρ * πᴴ))ᴴ = ((bornProb π ρ : ℂ))⁻¹ • (π * ρ * πᴴ)
    rw [Matrix.conjTranspose_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal,
      conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hρ.1.eq, Matrix.mul_assoc]
  · rw [Matrix.trace_smul, htr_bp, smul_eq_mul]
    have hpc : (bornProb π ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
    exact inv_mul_cancel₀ hpc

private lemma weightedSum_cons_eq {n : Nat} (p : ℝ) (ρ : Op n) (ps : List (ℝ × Op n)) :
    weightedSum ((p, ρ) :: ps) = (p : ℂ) • ρ + weightedSum ps := rfl

lemma isHermitian_weightedSum_nz {n : Nat} :
    ∀ xs : List (ℝ × Op n),
      (∀ p ∈ xs, p.1 ≠ 0 → p.2.IsHermitian) →
      (weightedSum xs).IsHermitian
  | [], _ => by simp [weightedSum, Matrix.isHermitian_zero]
  | (p, ρ) :: ps, h => by
      rw [weightedSum_cons_eq]
      have htail := isHermitian_weightedSum_nz ps fun q hq => h q (by simp [hq])
      by_cases hp : p = 0
      · subst hp
        simpa using htail
      · have hρ : ρ.IsHermitian := h (p, ρ) (by simp) hp
        have hsm : ((p : ℂ) • ρ).IsHermitian := by
          change ((p : ℂ) • ρ)ᴴ = (p : ℂ) • ρ
          rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hρ.eq]
        exact Matrix.IsHermitian.add hsm htail

lemma trace_weightedSum_nz {n : Nat} :
    ∀ xs : List (ℝ × Op n),
      (∀ p ∈ xs, p.1 ≠ 0 → p.2.trace = 1) →
      (weightedSum xs).trace = ((xs.map Prod.fst).sum : ℂ)
  | [], _ => by simp [weightedSum]
  | (p, ρ) :: ps, h => by
      rw [weightedSum_cons_eq]
      simp only [List.map_cons, List.sum_cons, Complex.ofReal_add]
      rw [Matrix.trace_add, trace_weightedSum_nz ps (fun q hq => h q (by simp [hq]))]
      by_cases hp : p = 0
      · subst hp; simp
      · have hρ := h (p, ρ) (by simp) hp
        rw [Matrix.trace_smul, hρ, smul_eq_mul, mul_one]

lemma isUnitHerm_weightedSum {n : Nat} {xs : List (ℝ × Op n)}
    (hsum : (xs.map Prod.fst).sum = 1)
    (h : ∀ p ∈ xs, p.1 ≠ 0 → IsUnitHerm p.2) :
    IsUnitHerm (weightedSum xs) := by
  refine ⟨isHermitian_weightedSum_nz xs fun p hp hnz => (h p hp hnz).1, ?_⟩
  rw [trace_weightedSum_nz xs fun p hp hnz => (h p hp hnz).2, hsum]
  simp

lemma combinedDecomposition_coeff_sum_unitHerm (n : Nat) {ρ : Op n}
    (hρ : IsUnitHerm ρ) :
    ((combinedDecomposition n ρ).map Prod.fst).sum = 1 := by
  rw [combinedDecomposition_coeff_sum_trace n hρ.1, hρ.2]
  simp

/-! ## Relaxed typing invariant `WTyping` -/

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

lemma wtyping_mono {b1 b2 : Bool} (hb : b2 = true → b1 = true)
    {Γ : Ctx} {t : Term} {A : Ty} (ht : WTyping b1 Γ t A) :
    WTyping b2 Γ t A := by
  induction ht generalizing b2 with
  | ax h => exact .ax h
  | lolliI _ ih => exact .lolliI (ih hb)
  | lolliE _ _ ih1 ih2 => exact .lolliE (ih1 hb) (ih2 hb)
  | densAx h => exact .densAx fun h2 => h (hb h2)
  | unitary hle hU _ ih => exact .unitary hle hU (ih hb)
  | meas hle _ ih => exact .meas hle (ih hb)
  | tensor _ _ ih1 ih2 => exact .tensor (ih1 hb) (ih2 hb)
  | sum hne hsum _ ih =>
      refine .sum hne (fun h2 => hsum (hb h2)) fun p hp => ?_
      refine ih p hp fun h2 => ?_
      simp only [Bool.and_eq_true] at h2 ⊢
      exact ⟨hb h2.1, h2.2⟩
  | letcase hlen _ _ ihb ihr =>
      exact .letcase hlen (fun t ht => ihb t ht hb) (ihr hb)
  | qlet _ _ ih1 ih2 => exact .qlet (ih1 hb) (ih2 hb)

lemma wtyping_weaken {b : Bool} {Γ Δ : Ctx} {t : Term} {A : Ty}
    (hw : Weakens Δ Γ) (ht : WTyping b Γ t A) : WTyping b Δ t A := by
  induction ht generalizing Δ with
  | ax h => exact .ax (hw _ _ h)
  | lolliI _ ih => exact .lolliI (ih hw.cons)
  | lolliE _ _ ih1 ih2 => exact .lolliE (ih1 hw) (ih2 hw)
  | densAx h => exact .densAx h
  | unitary hle hU _ ih => exact .unitary hle hU (ih hw)
  | meas hle _ ih => exact .meas hle (ih hw)
  | tensor _ _ ih1 ih2 => exact .tensor (ih1 hw) (ih2 hw)
  | sum hne hsum _ ih => exact .sum hne hsum fun p hp => ih p hp hw
  | letcase hlen hbr _ _ ihr => exact .letcase hlen hbr (ihr hw)
  | qlet _ _ ih1 ih2 => exact .qlet (ih1 hw) (ih2 hw.consN)

lemma wtyping_of_typing {Γ : Ctx} {t : Term} {A : Ty} (ht : Typing Γ t A) :
    WTyping true Γ t A := by
  induction ht with
  | ax h => exact .ax h
  | lolliI _ ih => exact .lolliI ih
  | lolliE hsplit _ _ ih1 ih2 =>
      exact .lolliE (wtyping_weaken hsplit.left_weakens ih1)
        (wtyping_weaken hsplit.right_weakens ih2)
  | densAx hρ => exact .densAx fun _ => isUnitHerm_of_isDensity hρ
  | unitary hle hU _ ih => exact .unitary hle hU ih
  | meas hle _ ih => exact .meas hle ih
  | tensor hsplit _ _ ih1 ih2 =>
      exact .tensor (wtyping_weaken hsplit.left_weakens ih1)
        (wtyping_weaken hsplit.right_weakens ih2)
  | sum hne hsum _ ih =>
      exact .sum hne (fun _ => hsum) fun p hp => wtyping_mono (fun _ => rfl) (ih p hp)
  | letcase hlen _ _ ihb ihr => exact .letcase hlen ihb ihr
  | qlet hsplit _ _ ih1 ih2 =>
      exact .qlet (wtyping_weaken hsplit.left_weakens ih1)
        (wtyping_weaken hsplit.right_weakens.consN ih2)

/-! ## Renaming and substitution for `WTyping` -/

def WRen (ρ : Nat → Nat) (Γ Δ : Ctx) : Prop :=
  ∀ i A, Γ i = some A → Δ (ρ i) = some A

private lemma wRen_lift {ρ : Nat → Nat} {Γ Δ : Ctx} {a : Option Ty}
    (h : WRen ρ Γ Δ) : WRen (Term.liftRen ρ) (Ctx.cons a Γ) (Ctx.cons a Δ) := by
  intro i B hB
  cases i with
  | zero => exact hB
  | succ i => exact h i B hB

private lemma wRen_liftN : ∀ {n : Nat} {ρ : Nat → Nat} {Γ Δ : Ctx} {a : Option Ty},
    WRen ρ Γ Δ → WRen (Term.liftRenN n ρ) (Ctx.consN n a Γ) (Ctx.consN n a Δ)
  | 0, _, _, _, _, h => h
  | _ + 1, _, _, _, _, h => wRen_lift (wRen_liftN h)

private lemma wRen_single {ρ : Nat → Nat} {A : Ty} :
    WRen (Term.liftRen ρ) (Ctx.single A) (Ctx.single A) := by
  intro i B hB
  cases i with
  | zero => exact hB
  | succ i => simp [Ctx.single, Ctx.cons, Ctx.empty] at hB

lemma wtyping_rename {b : Bool} {Γ Δ : Ctx} {t : Term} {A : Ty} {ρ : Nat → Nat}
    (hρ : WRen ρ Γ Δ) (ht : WTyping b Γ t A) : WTyping b Δ (Term.rename ρ t) A := by
  induction ht generalizing Δ ρ with
  | ax h => exact .ax (hρ _ _ h)
  | lolliI _ ih => exact .lolliI (ih (wRen_lift hρ))
  | lolliE _ _ ih1 ih2 => exact .lolliE (ih1 hρ) (ih2 hρ)
  | densAx h => exact .densAx h
  | unitary hle hU _ ih => exact .unitary hle hU (ih hρ)
  | meas hle _ ih => exact .meas hle (ih hρ)
  | tensor _ _ ih1 ih2 => exact .tensor (ih1 hρ) (ih2 hρ)
  | sum hne hsum _ ih =>
      refine .sum (renameSum_ne_nil hne)
        (fun hb => by rw [renameSum_map_fst]; exact hsum hb) fun p hp => ?_
      obtain ⟨q, hq, rfl⟩ := renameSum_mem hp
      exact ih q hq hρ
  | letcase hlen _ _ ihb ihr =>
      refine .letcase (by rw [renameList_length]; exact hlen) (fun u hu => ?_) (ihr hρ)
      obtain ⟨u0, hu0, rfl⟩ := renameList_mem hu
      exact ihb u0 hu0 wRen_single
  | qlet _ _ ih1 ih2 => exact .qlet (ih1 hρ) (ih2 (wRen_liftN hρ))

def WSubst (b : Bool) (σ : Nat → Term) (Γ Δ : Ctx) : Prop :=
  ∀ i A, Γ i = some A → WTyping b Δ (σ i) A

private lemma wSubst_lift {b : Bool} {σ : Nat → Term} {Γ Δ : Ctx} {a : Option Ty}
    (h : WSubst b σ Γ Δ) :
    WSubst b (Term.liftSubst σ) (Ctx.cons a Γ) (Ctx.cons a Δ) := by
  intro i B hB
  cases i with
  | zero => exact .ax hB
  | succ i =>
      exact wtyping_rename (fun j C hC => hC) (h i B hB)

private lemma wSubst_liftN : ∀ {n : Nat} {b : Bool} {σ : Nat → Term} {Γ Δ : Ctx}
    {a : Option Ty}, WSubst b σ Γ Δ →
      WSubst b (Term.liftSubstN n σ) (Ctx.consN n a Γ) (Ctx.consN n a Δ)
  | 0, _, _, _, _, _, h => h
  | _ + 1, _, _, _, _, _, h => wSubst_lift (wSubst_liftN h)

private lemma wSubst_single {b : Bool} {σ : Nat → Term} {A : Ty} :
    WSubst b (Term.liftSubst σ) (Ctx.single A) (Ctx.single A) := by
  intro i B hB
  cases i with
  | zero => exact .ax hB
  | succ i => simp [Ctx.single, Ctx.cons, Ctx.empty] at hB

lemma wtyping_subst {b : Bool} {Γ Δ : Ctx} {t : Term} {A : Ty} {σ : Nat → Term}
    (hσ : WSubst b σ Γ Δ) (ht : WTyping b Γ t A) :
    WTyping b Δ (Term.subst σ t) A := by
  induction ht generalizing Δ σ with
  | ax h => exact hσ _ _ h
  | lolliI _ ih => exact .lolliI (ih (wSubst_lift hσ))
  | lolliE _ _ ih1 ih2 => exact .lolliE (ih1 hσ) (ih2 hσ)
  | densAx h => exact .densAx h
  | unitary hle hU _ ih => exact .unitary hle hU (ih hσ)
  | meas hle _ ih => exact .meas hle (ih hσ)
  | tensor _ _ ih1 ih2 => exact .tensor (ih1 hσ) (ih2 hσ)
  | sum hne hsum _ ih =>
      refine .sum (substSum_ne_nil hne)
        (fun hb => by rw [substSum_map_fst]; exact hsum hb) fun p hp => ?_
      obtain ⟨q, hq, rfl⟩ := substSum_mem hp
      refine ih q hq fun i B hB => ?_
      exact wtyping_mono (fun h2 => (Bool.and_eq_true _ _).mp h2 |>.1)
        (hσ i B hB)
  | letcase hlen _ _ ihb ihr =>
      refine .letcase (by rw [substList_length]; exact hlen) (fun u hu => ?_) (ihr hσ)
      obtain ⟨u0, hu0, rfl⟩ := substList_mem hu
      exact ihb u0 hu0 wSubst_single
  | qlet _ _ ih1 ih2 => exact .qlet (ih1 hσ) (ih2 (wSubst_liftN hσ))

lemma wtyping_subst0 {b : Bool} {Γ : Ctx} {t r : Term} {A B : Ty}
    (ht : WTyping b (Ctx.cons (some A) Γ) t B) (hr : WTyping b Γ r A) :
    WTyping b Γ (Term.subst (Term.subst0 r) t) B := by
  refine wtyping_subst ?_ ht
  intro i C hC
  cases i with
  | zero =>
      simp [Ctx.cons] at hC
      subst hC
      exact hr
  | succ i =>
      exact .ax hC

lemma wtyping_subst_closed {b : Bool} {Γ : Ctx} {t r : Term} {A B : Ty}
    (ht : WTyping b (Ctx.single A) t B) (hr : WTyping b Γ r A) :
    WTyping b Γ (Term.subst (Term.subst0 r) t) B :=
  wtyping_subst0 (wtyping_weaken (fun i C hC => by
    cases i with
    | zero => exact hC
    | succ i => simp [Ctx.single, Ctx.cons, Ctx.empty] at hC) ht) hr

lemma wtyping_substMany {b : Bool} {Γ : Ctx} {n : Nat} {s : Term} {A : Ty}
    {rs : List Term} (hlen : rs.length = n)
    (hs : WTyping b (Ctx.consN n (some (.dens 1)) Γ) s A)
    (hrs : ∀ r ∈ rs, WTyping b Γ r (.dens 1)) :
    WTyping b Γ (Term.subst (Term.substMany rs) s) A := by
  refine wtyping_subst ?_ hs
  intro i B hB
  by_cases hi : i < n
  · rw [Ctx.consN_of_lt hi] at hB
    injection hB with hB
    subst hB
    have hir : i < rs.length := hlen ▸ hi
    rw [Term.substMany_lt hir]
    exact hrs rs[i] (List.getElem_mem hir)
  · have hge : n ≤ i := Nat.le_of_not_lt hi
    rw [Ctx.consN_of_ge hge] at hB
    have hge' : rs.length ≤ i := hlen ▸ hge
    rw [Term.substMany_ge hge', hlen]
    exact .ax hB

/-! ## Subject Reduction for `WTyping` -/

lemma wtyping_dens_inv {b : Bool} {Γ : Ctx} {n : Nat} {ρ : Op n} {A : Ty}
    (h : WTyping b Γ (.dens n ρ) A) :
    A = .dens n ∧ (b = true → IsUnitHerm ρ) := by
  cases h with
  | densAx hρ => exact ⟨rfl, hρ⟩

lemma wtyping_sum_inv {b : Bool} {Γ : Ctx} {xs : List (ℝ × Term)} {A : Ty}
    (h : WTyping b Γ (.sum xs) A) :
    xs ≠ [] ∧ (b = true → (xs.map Prod.fst).sum = 1) ∧
      ∀ p ∈ xs, WTyping (b && decide (p.1 ≠ 0)) Γ p.2 A := by
  cases h with
  | sum hne hsum hall => exact ⟨hne, hsum, hall⟩

/-- Subject Reduction holds unconditionally for `WTyping` under every
reduction rule of `Step`. -/
theorem wtyping_subject_reduction {b : Bool} {Γ : Ctx} {t r : Term} {A : Ty}
    (ht : WTyping b Γ t A) (hs : Step t r) : WTyping b Γ r A := by
  induction hs generalizing b Γ A with
  | beta _ _ _ _ =>
      cases ht with
      | lolliE hfn harg =>
          cases hfn with
          | lolliI hbody => exact wtyping_subst0 hbody harg
  | unitaryDens h U ρ =>
      cases ht with
      | unitary _ hU htρ =>
          have ⟨hden, hρ⟩ := wtyping_dens_inv htρ
          cases hden
          exact .densAx fun hb => isUnitHerm_evolve (isUnitary_padRight h hU) (hρ hb)
  | tensorDens ρ σ =>
      cases ht with
      | tensor htρ htσ =>
          have ⟨h1, hρ⟩ := wtyping_dens_inv htρ
          have ⟨h2, hσ⟩ := wtyping_dens_inv htσ
          cases h1; cases h2
          exact .densAx fun hb => isUnitHerm_kronOp (hρ hb) (hσ hb)
  | sumDens xs =>
      obtain ⟨hne, hsum, hall⟩ := wtyping_sum_inv ht
      cases xs with
      | nil => exact (hne rfl).elim
      | cons p ps =>
          have ⟨hA, _⟩ := wtyping_dens_inv (hall (p.1, .dens _ p.2) (by simp))
          subst hA
          refine .densAx fun hb => isUnitHerm_weightedSum ?_ ?_
          · have h1 := hsum hb
            simpa [List.map_map, Function.comp_def] using h1
          · intro q hq hnz
            have hmem : (q.1, Term.dens _ q.2) ∈
                (p :: ps).map fun r => (r.1, Term.dens _ r.2) :=
              List.mem_map.mpr ⟨q, hq, rfl⟩
            have hq' := hall _ hmem
            have htrue : (b && decide (q.1 ≠ 0)) = true := by simp [hb, hnz]
            rw [htrue] at hq'
            exact (wtyping_dens_inv hq').2 rfl
  | sumSame p t ps =>
      obtain ⟨_, hsum, hall⟩ := wtyping_sum_inv ht
      cases b with
      | false =>
          exact hall (p, t) (by simp)
      | true =>
          have h1 : p + ps.sum = 1 := by
            have := hsum rfl
            simpa [List.map_map, Function.comp_def] using this
          by_cases hp : p ≠ 0
          · have ht' := hall (p, t) (by simp)
            simpa [hp] using ht'
          · push Not at hp
            subst hp
            have hps : ps.sum = 1 := by linarith
            have hex : ∃ q ∈ ps, q ≠ 0 := by
              by_contra hall0
              push Not at hall0
              have : ps.sum = 0 := List.sum_eq_zero hall0
              linarith
            obtain ⟨q, hq, hqnz⟩ := hex
            have hmem : (q, t) ∈ (0, t) :: ps.map fun r => (r, t) :=
              List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨q, hq, rfl⟩))
            have ht' := hall (q, t) hmem
            simpa [hqnz] using ht'
  | sumMerge pref mid suff p q t =>
      obtain ⟨_, hsum, hall⟩ := wtyping_sum_inv ht
      refine .sum (by simp) (fun hb => ?_) fun r hr => ?_
      · have h1 := hsum hb
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h1 ⊢
        linarith
      · simp only [List.append_assoc, List.mem_append, List.mem_cons] at hr
        rcases hr with hr | (rfl | hr) | hr
        · exact hall r (by simp [hr])
        · by_cases hbpq : (b && decide (p + q ≠ 0)) = true
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbpq
            obtain ⟨rfl, hpq⟩ := hbpq
            by_cases hp : p ≠ 0
            · have ht' := hall (p, t) (by simp)
              simpa [hp, hpq] using ht'
            · push Not at hp
              have hq : q ≠ 0 := by intro hq0; exact hpq (by simp [hp, hq0])
              have ht' := hall (q, t) (by simp)
              simpa [hq, hpq] using ht'
          · have hfalse : (b && decide (p + q ≠ 0)) = false := by
              cases h : b && decide (p + q ≠ 0) <;> simp_all
            rw [hfalse]
            exact wtyping_mono (by simp) (hall (p, t) (by simp))
        · exact hall r (by simp [hr])
        · exact hall r (by simp [hr])
  | sumApp xs arg =>
      cases ht with
      | lolliE hsum harg =>
          obtain ⟨hne, hcoeff, hall⟩ := wtyping_sum_inv hsum
          refine .sum (by simpa using hne) (fun hb => by
            simpa [List.map_map, Function.comp_def] using hcoeff hb) fun p hp => ?_
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          exact .lolliE (hall q hq)
            (wtyping_mono (fun h => by simp only [Bool.and_eq_true] at h; exact h.1) harg)
  | letcaseMeas m n h ρ branches hlen =>
      cases ht with
      | letcase hlen' hbr hscrut =>
          cases hscrut with
          | meas _ htρ =>
              have ⟨hden, hρ⟩ := wtyping_dens_inv htρ
              cases hden
              refine .sum (by simp [List.finRange]) (fun hb => ?_) fun p hp => ?_
              · simp only [List.map_map, Function.comp_def]
                rw [finRange_map_sum]
                exact sum_bornProb_unitHerm h (hρ hb)
              · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
                have hi : i.val < branches.length := by have := i.isLt; omega
                have hget : branches.getD i.val
                    (.dens n (postMeas (padRight h (basisProj m i)) ρ)) =
                    branches[i.val] := by
                  exact getD_eq_get _ _ _ hi
                dsimp only
                rw [hget]
                refine wtyping_subst_closed
                  (wtyping_mono (fun h2 => ((Bool.and_eq_true _ _).mp h2).1)
                    (hbr branches[i.val] (List.getElem_mem hi)))
                  (.densAx fun h2 => ?_)
                simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
                have hπ := pad_basisProj_hermitian_idem h i
                exact isUnitHerm_postMeas hπ.1 hπ.2 (hρ h2.1) h2.2
  | letcaseSum m xs branches _ =>
      cases ht with
      | letcase hlen hbr hscrut =>
          obtain ⟨hne, hcoeff, hall⟩ := wtyping_sum_inv hscrut
          refine .sum (by simpa using hne) (fun hb => by
            simpa [List.map_map, Function.comp_def] using hcoeff hb) fun p hp => ?_
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          exact .letcase hlen (fun t ht => wtyping_mono
            (fun h2 => ((Bool.and_eq_true _ _).mp h2).1) (hbr t ht))
            (hall q hq)
  | qletDens n ρ body =>
      cases ht with
      | qlet htρ hbody =>
          have ⟨_, hρ⟩ := wtyping_dens_inv htρ
          refine .sum (by simpa using combinedDecomposition_ne_nil n ρ)
            (fun hb => by
              simpa [List.map_map, Function.comp_def] using combinedDecomposition_coeff_sum_unitHerm n (hρ hb))
            fun p hp => ?_
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          have hlen : (q.2.map fun σ => Term.dens 1 σ).length = n := by
            simp [combinedDecomposition_factors_length hq]
          refine wtyping_substMany hlen
            (wtyping_mono (fun h2 => ((Bool.and_eq_true _ _).mp h2).1) hbody)
            fun r hr => ?_
          obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hr
          exact .densAx fun _ =>
            isUnitHerm_of_isDensity (combinedDecomposition_factors_density hq σ hσ)
  | appL _ ih =>
      cases ht with
      | lolliE hfn harg => exact .lolliE (ih hfn) harg
  | appR _ ih =>
      cases ht with
      | lolliE hfn harg => exact .lolliE hfn (ih harg)
  | unitary _ ih =>
      cases ht with
      | unitary hle hU ht0 => exact .unitary hle hU (ih ht0)
  | meas _ ih =>
      cases ht with
      | meas hle ht0 => exact .meas hle (ih ht0)
  | tensorL _ ih =>
      cases ht with
      | tensor ht1 hr => exact .tensor (ih ht1) hr
  | tensorR _ ih =>
      cases ht with
      | tensor ht1 hr => exact .tensor ht1 (ih hr)
  | @sumAt pref p u u' suff _ ih =>
      obtain ⟨_, hsum, hall⟩ := wtyping_sum_inv ht
      refine .sum (by simp) (fun hb => by
        simpa [List.map_append, List.map_cons] using hsum hb) fun q hq => ?_
      simp only [List.mem_append, List.mem_cons] at hq
      rcases hq with hq | rfl | hq
      · exact hall q (by simp [hq])
      · exact ih (hall (p, u) (by simp))
      · exact hall q (by simp [hq])
  | letcaseScrut _ ih =>
      cases ht with
      | letcase hlen hbr hr => exact .letcase hlen hbr (ih hr)
  | qletSrc _ ih =>
      cases ht with
      | qlet ht1 hbody => exact .qlet (ih ht1) hbody

lemma wtyping_steps {b : Bool} {Γ : Ctx} {t r : Term} {A : Ty}
    (ht : WTyping b Γ t A) (hs : Steps t r) : WTyping b Γ r A := by
  induction hs with
  | refl => exact ht
  | tail _ hstep ih => exact wtyping_subject_reduction ih hstep

/-! ## Closed Progress for `WTyping` -/

private lemma not_hatValue_dens_le : ∀ (k : Nat) {v : Term}, Term.size v ≤ k →
    HatValue v → ∀ {b : Bool} {n : Nat}, ¬ WTyping b Ctx.empty v (.dens n)
  | 0, v, hsz, _, _, _, _ => by have := Term.size_pos v; omega
  | k + 1, v, hsz, hh, b, n, ht => by
      cases hh with
      | lam _ _ _ => cases ht
      | measDens _ _ _ => cases ht
      | @sum xs hne hhat =>
          obtain ⟨_, _, hall⟩ := wtyping_sum_inv ht
          cases xs with
          | nil => exact (hne rfl).elim
          | cons p ps =>
              have hszp : Term.size p.2 ≤ k :=
                Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Term.size_lt_sum (by simp)) hsz)
              exact not_hatValue_dens_le k hszp (hhat p (by simp)) (hall p (by simp))

private lemma not_hatValue_dens {v : Term} (hh : HatValue v) {b : Bool} {n : Nat} :
    ¬ WTyping b Ctx.empty v (.dens n) :=
  not_hatValue_dens_le (Term.size v) (le_refl _) hh

lemma wtyping_value_dens_inv {b : Bool} {v : Term} {n : Nat}
    (hv : Value v) (ht : WTyping b Ctx.empty v (.dens n)) :
    ∃ ρ : Op n, (b = true → IsUnitHerm ρ) ∧ v = .dens n ρ := by
  cases hv with
  | dens k ρ =>
      cases ht with
      | densAx hρ => exact ⟨ρ, hρ, rfl⟩
  | hat hh => exact (not_hatValue_dens hh ht).elim

lemma wtyping_value_lolli_inv {b : Bool} {v : Term} {A B : Ty}
    (hv : Value v) (ht : WTyping b Ctx.empty v (.lolli A B)) :
    (∃ A0 B0 body, v = .lam A0 B0 body) ∨ (∃ xs, v = .sum xs) := by
  cases hv with
  | dens _ _ => cases ht
  | hat hh =>
      cases hh with
      | lam A0 B0 body => exact Or.inl ⟨A0, B0, body, rfl⟩
      | measDens _ _ _ => cases ht
      | @sum xs _ _ => exact Or.inr ⟨xs, rfl⟩

lemma wtyping_value_meas_inv {b : Bool} {v : Term} {m n : Nat}
    (hv : Value v) (ht : WTyping b Ctx.empty v (.meas m n)) :
    (∃ ρ : Op n, m ≤ n ∧ v = .meas m (.dens n ρ)) ∨
      (∃ xs, v = .sum xs ∧ ∀ p ∈ xs, HatValue p.2) := by
  cases hv with
  | dens _ _ => cases ht
  | hat hh =>
      cases hh with
      | lam _ _ _ => cases ht
      | measDens m' k ρ =>
          cases ht with
          | meas hle htρ =>
              cases htρ with
              | densAx _ => exact Or.inl ⟨ρ, hle, rfl⟩
      | @sum xs _ hhat => exact Or.inr ⟨xs, rfl, hhat⟩

private lemma list_step_or_all_value :
    ∀ xs : List (ℝ × Term),
      (∀ p ∈ xs, Value p.2 ∨ ∃ r, Step p.2 r) →
      (∀ p ∈ xs, Value p.2) ∨
        ∃ pref p t t' suff, xs = pref ++ (p, t) :: suff ∧ Step t t'
  | [], _ => Or.inl fun _ h => by simp at h
  | (p, t) :: ps, h => by
      cases h (p, t) (by simp) with
      | inr hstep =>
          obtain ⟨t', hs⟩ := hstep
          exact Or.inr ⟨[], p, t, t', ps, rfl, hs⟩
      | inl hv =>
          cases list_step_or_all_value ps (fun q hq => h q (by simp [hq])) with
          | inl hall =>
              refine Or.inl fun q hq => ?_
              simp only [List.mem_cons] at hq
              rcases hq with rfl | hq
              · exact hv
              · exact hall q hq
          | inr hex =>
              obtain ⟨pref, q, u, u', suff, heq, hs⟩ := hex
              exact Or.inr ⟨(p, t) :: pref, q, u, u', suff, by simp [heq], hs⟩

private lemma extract_dens_list {b : Bool} {n : Nat} :
    ∀ xs : List (ℝ × Term),
      (∀ p ∈ xs, Value p.2) →
      (∀ p ∈ xs, WTyping (b && decide (p.1 ≠ 0)) Ctx.empty p.2 (.dens n)) →
      ∃ ys : List (ℝ × Op n), xs = ys.map fun q => (q.1, Term.dens n q.2)
  | [], _, _ => ⟨[], rfl⟩
  | (p, t) :: ps, hv, ht => by
      obtain ⟨ρ, _, rfl⟩ := wtyping_value_dens_inv (hv (p, t) (by simp)) (ht (p, t) (by simp))
      obtain ⟨ys, hys⟩ := extract_dens_list ps
        (fun q hq => hv q (by simp [hq]))
        (fun q hq => ht q (by simp [hq]))
      exact ⟨(p, ρ) :: ys, by simp [hys]⟩

private lemma all_hat_of_non_dens {b : Bool} {A : Ty}
    (hnd : ∀ n, A ≠ .dens n) :
    ∀ xs : List (ℝ × Term),
      (∀ p ∈ xs, Value p.2) →
      (∀ p ∈ xs, WTyping (b && decide (p.1 ≠ 0)) Ctx.empty p.2 A) →
      ∀ p ∈ xs, HatValue p.2 := by
  intro xs hv ht p hp
  rcases p with ⟨c, u⟩
  have hvp := hv (c, u) hp
  have htp := ht (c, u) hp
  cases hvp with
  | dens k ρ =>
      have ⟨hA, _⟩ := wtyping_dens_inv htp
      exact (hnd k hA).elim
  | hat hh => exact hh

/-- Closed Progress for `WTyping`. -/
theorem wtyping_progress {b : Bool} {t : Term} {A : Ty}
    (ht : WTyping b Ctx.empty t A) : Value t ∨ ∃ r, Step t r := by
  generalize hΓ : Ctx.empty = Γ at ht
  induction ht with
  | ax h =>
      subst hΓ
      simp [Ctx.empty] at h
  | lolliI _ => exact Or.inl (.hat (.lam _ _ _))
  | lolliE hfn harg ih1 ih2 =>
      subst hΓ
      cases ih1 rfl with
      | inr h =>
          obtain ⟨fn', hs⟩ := h
          exact Or.inr ⟨_, Step.appL hs⟩
      | inl hv1 =>
          cases ih2 rfl with
          | inr h =>
              obtain ⟨arg', hs⟩ := h
              exact Or.inr ⟨_, Step.appR hs⟩
          | inl _ =>
              rcases wtyping_value_lolli_inv hv1 hfn with ⟨A0, B0, body, rfl⟩ | ⟨xs, rfl⟩
              · exact Or.inr ⟨_, Step.beta A0 B0 body _⟩
              · exact Or.inr ⟨_, Step.sumApp xs _⟩
  | densAx _ => exact Or.inl (.dens _ _)
  | unitary hle _ ht0 ih =>
      subst hΓ
      cases ih rfl with
      | inr h =>
          obtain ⟨t', hs⟩ := h
          exact Or.inr ⟨_, Step.unitary hs⟩
      | inl hv =>
          obtain ⟨ρ, _, rfl⟩ := wtyping_value_dens_inv hv ht0
          exact Or.inr ⟨_, Step.unitaryDens hle _ ρ⟩
  | meas _ ht0 ih =>
      subst hΓ
      cases ih rfl with
      | inr h =>
          obtain ⟨t', hs⟩ := h
          exact Or.inr ⟨_, Step.meas hs⟩
      | inl hv =>
          obtain ⟨ρ, _, rfl⟩ := wtyping_value_dens_inv hv ht0
          exact Or.inl (.hat (.measDens _ _ ρ))
  | tensor ht1 ht2 ih1 ih2 =>
      subst hΓ
      cases ih1 rfl with
      | inr h =>
          obtain ⟨t', hs⟩ := h
          exact Or.inr ⟨_, Step.tensorL hs⟩
      | inl hv1 =>
          cases ih2 rfl with
          | inr h =>
              obtain ⟨r', hs⟩ := h
              exact Or.inr ⟨_, Step.tensorR hs⟩
          | inl hv2 =>
              obtain ⟨ρ, _, rfl⟩ := wtyping_value_dens_inv hv1 ht1
              obtain ⟨σ, _, rfl⟩ := wtyping_value_dens_inv hv2 ht2
              exact Or.inr ⟨_, Step.tensorDens ρ σ⟩
  | @sum bs _ A xs hne _ hall ih =>
      subst hΓ
      have hsub : ∀ p ∈ xs, Value p.2 ∨ ∃ r, Step p.2 r := fun p hp => ih p hp rfl
      cases list_step_or_all_value xs hsub with
      | inr hex =>
          obtain ⟨pref, p, u, u', suff, rfl, hs⟩ := hex
          exact Or.inr ⟨_, Step.sumAt pref p suff hs⟩
      | inl hallv =>
          cases A with
          | dens n =>
              obtain ⟨ys, rfl⟩ := extract_dens_list xs hallv hall
              exact Or.inr ⟨_, Step.sumDens ys⟩
          | meas m n =>
              cases nodup_or_dup xs with
              | inl hnodup =>
                  exact Or.inl (.hat (.sum hne
                    (all_hat_of_non_dens (fun _ h => by cases h) xs hallv hall) hnodup))
              | inr hdup => exact Or.inr (step_sum_of_dup hdup)
          | lolli A0 B0 =>
              cases nodup_or_dup xs with
              | inl hnodup =>
                  exact Or.inl (.hat (.sum hne
                    (all_hat_of_non_dens (fun _ h => by cases h) xs hallv hall) hnodup))
              | inr hdup => exact Or.inr (step_sum_of_dup hdup)
  | letcase hlen _ hscrut _ ihr =>
      subst hΓ
      cases ihr rfl with
      | inr h =>
          obtain ⟨r', hs⟩ := h
          exact Or.inr ⟨_, Step.letcaseScrut hs⟩
      | inl hv =>
          rcases wtyping_value_meas_inv hv hscrut with ⟨ρ, hle, rfl⟩ | ⟨xs, rfl, hhat⟩
          · exact Or.inr ⟨_, Step.letcaseMeas _ _ hle ρ _ hlen⟩
          · exact Or.inr ⟨_, Step.letcaseSum _ xs _ hhat⟩
  | qlet hsrc _ ih1 _ =>
      subst hΓ
      cases ih1 rfl with
      | inr h =>
          obtain ⟨t', hs⟩ := h
          exact Or.inr ⟨_, Step.qletSrc hs⟩
      | inl hv =>
          obtain ⟨ρ, _, rfl⟩ := wtyping_value_dens_inv hv hsrc
          exact Or.inr ⟨_, Step.qletDens _ ρ _⟩

/-! ## Type preservation and Soundness of the repaired semantics for `WTyping` -/

private lemma wtyping_sameTy_of_size (k : Nat)
    (ih : ∀ {b : Bool} {Γ : Ctx} {θ : Env} {t : Term} {A : Ty},
      Term.size t ≤ k → Models θ Γ → WTyping b Γ t A → (denote θ t).ty = A)
    {b : Bool} (θ : Env) (Γ : Ctx) (A : Ty) (hθ : Models θ Γ) :
    ∀ (ps : List (ℝ × Term)) {xs : List (ℝ × Term)},
      Term.size (.sum xs) ≤ k + 1 →
      (∀ p ∈ xs, WTyping (b && decide (p.1 ≠ 0)) Γ p.2 A) →
      (∀ p ∈ ps, p ∈ xs) →
      sameTy θ A ps = true
  | [], _, _, _, _ => by simp [sameTy]
  | q :: qs, xs, hsz, hall, hmem => by
      have hszq : Term.size q.2 ≤ k :=
        Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Term.size_lt_sum (hmem q (by simp))) hsz)
      have hq := ih hszq hθ (hall q (hmem q (by simp)))
      have htail := wtyping_sameTy_of_size k ih θ Γ A hθ qs hsz hall
        (fun p hp => hmem p (by simp [hp]))
      simp [sameTy, hq, htail]

lemma wtyping_denote_typed_le : ∀ k : Nat, ∀ {b : Bool} {Γ : Ctx} {θ : Env}
    {t : Term} {A : Ty},
    Term.size t ≤ k → Models θ Γ → WTyping b Γ t A → (denote θ t).ty = A := by
  intro k
  induction k with
  | zero =>
      intro _ _ _ t _ hsz _ _
      have := Term.size_pos t
      omega
  | succ k ih =>
      intro b Γ θ t A hsz hθ ht
      cases ht with
      | ax h => simpa [denote] using hθ _ _ h
      | lolliI _ => simp [denote]
      | @lolliE _ _ fn arg _ _ hfn harg =>
          have hszf : Term.size fn ≤ k :=
            Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Term.size_lt_appL fn arg) hsz)
          have hsza : Term.size arg ≤ k :=
            Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Term.size_lt_appR fn arg) hsz)
          have hf := ih hszf hθ hfn
          have ha := ih hsza hθ harg
          cases hfn' : denote θ fn with
          | mk ty fnv =>
              cases harg' : denote θ arg with
              | mk ty' argv =>
                  simp [hfn'] at hf
                  simp [harg'] at ha
                  subst hf; subst ha
                  simp [denote, hfn', harg', Val.apply]
      | densAx _ => simp [denote]
      | @unitary _ _ m n U t0 hle _ ht0 =>
          have hsz' : Term.size t0 ≤ k :=
            Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Term.size_lt_unitary m U t0) hsz)
          have ht' := ih hsz' hθ ht0
          cases hden : denote θ t0 with
          | mk ty val =>
              simp [hden] at ht'
              subst ht'
              simp [denote, hden, Val.asDens, hle]
      | @meas _ _ m n t0 hle ht0 =>
          have hsz' : Term.size t0 ≤ k :=
            Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Term.size_lt_meas m t0) hsz)
          have ht' := ih hsz' hθ ht0
          cases hden : denote θ t0 with
          | mk ty val =>
              simp [hden] at ht'
              subst ht'
              simp [denote, hden, Val.asDens, hle]
      | @tensor _ _ t1 t2 _ _ ht1 ht2 =>
          have hszt : Term.size t1 ≤ k :=
            Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Term.size_lt_tensorL t1 t2) hsz)
          have hszr : Term.size t2 ≤ k :=
            Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Term.size_lt_tensorR t1 t2) hsz)
          have ht' := ih hszt hθ ht1
          have hr' := ih hszr hθ ht2
          cases h1 : denote θ t1 with
          | mk ty1 v1 =>
              cases h2 : denote θ t2 with
              | mk ty2 v2 =>
                  simp [h1] at ht'
                  simp [h2] at hr'
                  subst ht'; subst hr'
                  simp [denote, h1, h2, Val.asDens]
      | @sum _ _ _ xs hne _ hall =>
          cases xs with
          | nil => exact (hne rfl).elim
          | cons p ps =>
              have hszp : Term.size p.2 ≤ k :=
                Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
                  (Term.size_lt_sum (by simp : p ∈ p :: ps)) hsz)
              have hp := ih hszp hθ (hall p (by simp))
              have hsame := wtyping_sameTy_of_size k ih θ Γ A hθ ps hsz hall
                (fun q hq => by simp [hq])
              simp [denote, denoteSum, hp, hsame]
      | @letcase _ _ m n r branches _ hlen hbr hr =>
          have hszr : Term.size r ≤ k :=
            Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Term.size_lt_letcase_scrut m r branches) hsz)
          have hr' := ih hszr hθ hr
          cases branches with
          | nil =>
              have hpow : 0 < 2 ^ m := Nat.pow_pos (by decide)
              simp at hlen
              omega
          | cons b0 bs =>
              have hszb : Term.size b0 ≤ k :=
                Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
                  (Term.size_lt_letcase_branch (m := m) (scrut := r) (by simp : b0 ∈ b0 :: bs)) hsz)
              have hmod : Models (θ.cons ⟨.dens n, (0 : Op n)⟩) (Ctx.single (.dens n)) :=
                Models.cons (fun i C hC => by simp [Ctx.empty] at hC) rfl
              have hb0 := ih hszb hmod (hbr b0 (by simp))
              cases hden : denote θ r with
              | mk ty val =>
                  simp [hden] at hr'
                  subst hr'
                  simp [denote, hden, branchTy, hb0]
      | @qlet _ _ n t s _ ht0 hs =>
          have hszt : Term.size t ≤ k :=
            Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Term.size_lt_qlet_src n t s) hsz)
          have hszs : Term.size s ≤ k :=
            Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Term.size_lt_qlet_body n t s) hsz)
          have ht' := ih hszt hθ ht0
          have hzeros : (List.replicate n (⟨.dens 1, (0 : Op 1)⟩ : Val)).length = n := by simp
          have hzty : ∀ v ∈ List.replicate n (⟨.dens 1, (0 : Op 1)⟩ : Val), v.ty = .dens 1 := by
            intro v hv; simp at hv; simp [hv]
          have hs' := ih hszs (Models.consN hθ hzeros hzty) hs
          cases hden : denote θ t with
          | mk ty val =>
              simp [hden] at ht'
              subst ht'
              simp [denote, hden, Val.asDens, hs']

lemma wtyping_denote_typed {b : Bool} {Γ : Ctx} {θ : Env} {t : Term} {A : Ty}
    (hθ : Models θ Γ) (ht : WTyping b Γ t A) : (denote θ t).ty = A :=
  wtyping_denote_typed_le (Term.size t) (le_refl _) hθ ht

private lemma wtyping_sameTy {b : Bool} {Γ : Ctx} {θ : Env} {A : Ty}
    (hθ : Models θ Γ) : ∀ xs : List (ℝ × Term),
      (∀ p ∈ xs, WTyping (b && decide (p.1 ≠ 0)) Γ p.2 A) →
      sameTy θ A xs = true
  | [], _ => by simp [sameTy]
  | p :: ps, hall => by
      simp [sameTy, wtyping_denote_typed hθ (hall p (by simp)),
        wtyping_sameTy hθ ps (fun q hq => hall q (by simp [hq]))]

private lemma semSum_append_rep (A : Ty) (xs ys : List (ℝ × Sem A)) :
    semSum A (xs ++ ys) = semAdd A (semSum A xs) (semSum A ys) := by
  rw [semSum_eq_sum, semSum_eq_sum, semSum_eq_sum, List.map_append, List.sum_append]
  rfl

private lemma semSmul_zero_rep (A : Ty) (v : Sem A) : semSmul A 0 v = semZero A := by
  cases A with
  | dens _ => simp [semSmul, semZero]
  | meas _ _ => simp [semSmul, semZero]
  | lolli _ B => funext x; exact semSmul_zero_rep B (v x)

private lemma semSmul_add_rep (A : Ty) (p q : ℝ) (v : Sem A) :
    semSmul A (p + q) v = semAdd A (semSmul A p v) (semSmul A q v) := by
  cases A with
  | dens _ => exact add_smul p q v
  | meas _ _ => exact add_smul p q v
  | lolli _ B => funext x; exact semSmul_add_rep B p q (v x)

private lemma semAdd_comm_rep (A : Ty) (x y : Sem A) :
    semAdd A x y = semAdd A y x := by
  cases A with
  | dens _ => exact add_comm x y
  | meas _ _ => exact add_comm x y
  | lolli _ B => funext z; exact semAdd_comm_rep B (x z) (y z)

private lemma semAdd_assoc_rep (A : Ty) (x y z : Sem A) :
    semAdd A (semAdd A x y) z = semAdd A x (semAdd A y z) := by
  cases A with
  | dens _ => exact add_assoc x y z
  | meas _ _ => exact add_assoc x y z
  | lolli _ B => funext w; exact semAdd_assoc_rep B (x w) (y w) (z w)

private lemma fold_smul_rep (A : Ty) (x : Sem A) : ∀ ps : List ℝ,
    (ps.map fun q => semSmul A q x).sum = semSmul A ps.sum x
  | [] => by simp [semSmul_zero_rep]; rfl
  | q :: qs => by
      simp only [List.map_cons, List.sum_cons]
      rw [fold_smul_rep A x qs]
      exact (semSmul_add_rep A q qs.sum x).symm

private lemma semSmul_one_rep (A : Ty) (x : Sem A) : semSmul A 1 x = x := by
  cases A with
  | dens _ => exact one_smul ℝ x
  | meas _ _ => exact one_smul ℝ x
  | lolli _ B => funext z; exact semSmul_one_rep B (x z)

private lemma weighted_eq_semSum_rep {n : Nat} : ∀ ys : List (ℝ × Op n),
    weightedSum ys = semSum (.dens n) ys
  | [] => rfl
  | (p, ρ) :: ps => by
      rw [weightedSum_cons_eq, weighted_eq_semSum_rep ps]
      simp [semSum, semAdd, semSmul]

private lemma proj_mk_rep (A : Ty) (v : Sem A) : (⟨A, v⟩ : Val).proj A = v := by
  simp [Val.proj]

private lemma map_dens_proj_rep {n : Nat} (θ : Env) : ∀ ys : List (ℝ × Op n),
    (ys.map fun p => (p.1, Term.dens n p.2)).map
        (fun r => (r.1, (denote θ r.2).proj (.dens n))) = ys
  | [] => rfl
  | (p, ρ) :: ps => by
      simp only [List.map_cons, denote, proj_mk_rep]
      exact congrArg ((p, ρ) :: ·) (map_dens_proj_rep θ ps)

private lemma denote_sum_same_rep {θ : Env} {A : Ty} {xs : List (ℝ × Term)}
    (hne : xs ≠ []) (hsame : sameTy θ A xs = true) :
    denote θ (.sum xs) = ⟨A, semSum A (xs.map fun r => (r.1, (denote θ r.2).proj A))⟩ :=
  denote_sum_of_same hne hsame

private lemma denote_eq_mk_rep {θ : Env} {t : Term} {A : Ty}
    (h : (denote θ t).ty = A) : denote θ t = ⟨A, (denote θ t).proj A⟩ :=
  val_eq_of_ty h



/-- Soundness of the repaired semantics for `WTyping true`: every operational
step preserves the repaired denotation. -/
theorem wtyping_soundness {Γ : Ctx} {θ : Env} {t r : Term} {A : Ty}
    (hθ : Models θ Γ) (ht : WTyping true Γ t A) (hs : Step t r) :
    denote θ t = denote θ r := by
  induction hs generalizing Γ θ A with
  | beta A0 B body arg =>
      cases ht with
      | lolliE hfn harg =>
          cases hfn with
          | lolliI hbody =>
              have hargTy := wtyping_denote_typed hθ harg
              have hbodyTy := wtyping_denote_typed (Models.cons hθ hargTy) hbody
              rw [denote_subst0, denote_eq_mk_rep hbodyTy, denote_eq_mk_rep hargTy]
              simp [denote, Val.apply, Val.proj, hargTy]
  | unitaryDens h U ρ =>
      cases ht with
      | unitary _ _ htρ =>
          have ⟨hden, _⟩ := wtyping_dens_inv htρ
          cases hden
          simp [denote, Val.asDens, h]
  | tensorDens ρ σ =>
      cases ht with
      | tensor htρ htσ =>
          have ⟨h1, _⟩ := wtyping_dens_inv htρ
          have ⟨h2, _⟩ := wtyping_dens_inv htσ
          cases h1; cases h2
          simp [denote, Val.asDens]
  | sumDens xs =>
      obtain ⟨hne, _, hall⟩ := wtyping_sum_inv ht
      cases xs with
      | nil => exact (hne rfl).elim
      | cons p ps =>
          have ⟨hA, _⟩ := wtyping_dens_inv (hall (p.1, .dens _ p.2) (by simp))
          subst hA
          have hsame := wtyping_sameTy hθ _ hall
          rw [denote_sum_same_rep (by simp) hsame]
          refine congrArg (Val.mk _) ?_
          rw [map_dens_proj_rep, weighted_eq_semSum_rep]
  | sumSame p t ps =>
      obtain ⟨_, hsum, hall⟩ := wtyping_sum_inv ht
      have hA := wtyping_denote_typed hθ (hall (p, t) (by simp))
      have hcoeff : p + ps.sum = 1 := by
        have := hsum rfl
        simpa [List.map_map, Function.comp_def] using this
      have hsame := wtyping_sameTy hθ _ hall
      rw [denote_sum_same_rep (by simp) hsame, denote_eq_mk_rep hA]
      refine congrArg (Val.mk _) ?_
      have hproj :
          ((p, t) :: ps.map fun q => (q, t)).map
              (fun r => (r.1, (denote θ r.2).proj A)) =
            (p, (denote θ t).proj A) :: ps.map fun q => (q, (denote θ t).proj A) := by
        simp [List.map_map]
      rw [hproj, semSum_eq_sum]
      simp only [List.map_cons, List.map_map, List.sum_cons, Function.comp_def]
      rw [fold_smul, ← add_smul, hcoeff, one_smul]
  | sumMerge pref mid suff p q t =>
      obtain ⟨_, _, hall⟩ := wtyping_sum_inv ht
      have hsameL := wtyping_sameTy hθ _ hall
      have hhtR : WTyping true Γ (.sum (pref ++ (p + q, t) :: mid ++ suff)) A :=
        wtyping_subject_reduction ht (Step.sumMerge pref mid suff p q t)
      have hsameR := wtyping_sameTy hθ _ (wtyping_sum_inv hhtR).2.2
      rw [denote_sum_same_rep (by simp) hsameL, denote_sum_same_rep (by simp) hsameR]
      refine congrArg (Val.mk _) ?_
      rw [semSum_eq_sum, semSum_eq_sum]
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, add_smul]
      abel
  | sumApp xs arg =>
      cases ht with
      | @lolliE _ _ _ _ A0 _ hsum harg =>
          obtain ⟨hne, _, hall⟩ := wtyping_sum_inv hsum
          have hsameL := wtyping_sameTy hθ _ hall
          have hargTy := wtyping_denote_typed hθ harg
          have hhtR := wtyping_subject_reduction (WTyping.lolliE hsum harg) (Step.sumApp xs arg)
          have hsameR := wtyping_sameTy hθ _ (wtyping_sum_inv hhtR).2.2
          rw [denote_sum_same_rep (by simpa using hne) hsameR]
          have hL : denote θ (.app (.sum xs) arg) =
              ⟨A, (semSum (.lolli A0 A) (xs.map fun r => (r.1, (denote θ r.2).proj (.lolli A0 A))))
                ((denote θ arg).proj A0)⟩ := by
            rw [denote, denote_sum_same_rep hne hsameL, denote_eq_mk_rep hargTy]
            simp [Val.apply, Val.proj]
          rw [hL]
          refine congrArg (Val.mk A) ?_
          have hlin : ∀ ps : List (ℝ × Term),
              (∀ q ∈ ps, (denote θ q.2).ty = .lolli A0 A) →
              (semSum (.lolli A0 A) (ps.map fun r => (r.1, (denote θ r.2).proj (.lolli A0 A))))
                ((denote θ arg).proj A0) =
              semSum A ((ps.map fun q => (q.1, Term.app q.2 arg)).map
                fun r => (r.1, (denote θ r.2).proj A)) := by
            intro ps
            induction ps with
            | nil => intro _; rfl
            | cons q qs ih =>
                intro hty
                have hq := hty q (by simp)
                simp only [List.map_cons, semSum, semAdd, semSmul, Pi.add_apply, Pi.smul_apply]
                rw [ih (fun s hs => hty s (by simp [hs]))]
                congr 2
                cases h1 : denote θ q.2 with
                | mk ty1 v1 =>
                    cases h2 : denote θ arg with
                    | mk ty2 v2 =>
                        simp [h1] at hq
                        simp [h2] at hargTy
                        subst hq; subst hargTy
                        have hval : Val.apply ⟨ty2.lolli A, v1⟩ ⟨ty2, v2⟩ = ⟨A, v1 v2⟩ := by
                          simp [Val.apply, Val.proj]
                        rw [denote, h1, h2, hval]
                        simp [Val.proj]
          exact hlin xs fun q hq => wtyping_denote_typed hθ (hall q hq)
  | letcaseMeas m n h ρ branches hlen =>
      cases ht with
      | letcase hlen' hbr hscrut =>
          cases hscrut with
          | meas _ htρ =>
              have ⟨hden, _⟩ := wtyping_dens_inv htρ
              cases hden
              have hhtR := wtyping_subject_reduction
                (WTyping.letcase hlen' hbr (WTyping.meas h htρ))
                (Step.letcaseMeas m n h ρ branches hlen)
              have hsameR := wtyping_sameTy hθ _ (wtyping_sum_inv hhtR).2.2
              rw [denote_sum_same_rep (by simp [List.finRange]) hsameR]
              have hbranch : branchTy θ n branches = A := by
                cases branches with
                | nil =>
                    have : 2 ^ m ≠ 0 := pow_ne_zero m (by decide)
                    exact (this hlen'.symm).elim
                | cons b bs =>
                    have hmodel : Models (θ.cons ⟨.dens n, (0 : Op n)⟩) (Ctx.single (.dens n)) :=
                      Models.cons (fun i C hC => by simp [Ctx.empty] at hC) rfl
                    simpa [branchTy] using wtyping_denote_typed hmodel (hbr b (by simp))
              have hscrDen : denote θ (.meas m (.dens n ρ)) =
                  ⟨.meas m n, Finsupp.single ρ 1⟩ := by
                simp [denote, Val.asDens, h]
              have hL := denote_letcase_of_meas hscrDen hbranch
              rw [hL]
              refine congrArg (Val.mk A) ?_
              simp only [letcaseSem, Finsupp.sum_single_index, zero_smul, one_smul, clause]
              congr 1
              apply List.ext_getElem
              · simp [branchVals_length, hlen']
              · intro j hj1 hj2
                have hj : j < 2 ^ m := by simpa using hj2
                have hjb : j < branches.length := by omega
                have hmod : j % 2 ^ m = j := Nat.mod_eq_of_lt hj
                have hget := branchVals_get (θ := θ) (m := m) (n := n) (A := A) (ρ := ρ)
                  branches 0 j hjb
                simp only [Nat.zero_add, hmod] at hget
                rw [hget]
                simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk,
                  padProj_of_le h]
                have hgetD : branches.getD j
                    (.dens n (postMeas (padRight h (basisProj m ⟨j, hj⟩)) ρ)) =
                    branches[j] := by
                  exact getD_eq_get _ _ _ hjb
                rw [hgetD, denote_subst0]
                simp [denote]
  | letcaseSum m xs branches hhat =>
      cases ht with
      | @letcase _ _ _ n _ _ _ hlen hbr hscrut =>
          obtain ⟨hne, _, hall⟩ := wtyping_sum_inv hscrut
          have hsameL := wtyping_sameTy hθ _ hall
          have hbranch : branchTy θ n branches = A := by
            cases branches with
            | nil =>
                have : 2 ^ m ≠ 0 := pow_ne_zero m (by decide)
                exact (this hlen.symm).elim
            | cons b bs =>
                have hmodel : Models (θ.cons ⟨.dens n, (0 : Op n)⟩) (Ctx.single (.dens n)) :=
                  Models.cons (fun i C hC => by simp [Ctx.empty] at hC) rfl
                simpa [branchTy] using wtyping_denote_typed hmodel (hbr b (by simp))
          cases xs with
          | nil => exact (hne rfl).elim
          | cons p ps =>
              have hsumden := denote_sum_same_rep (by simp) hsameL
              have hleft : denote θ (.letcase m (.sum (p :: ps)) branches) =
                  ⟨A, letcaseSem θ m n A
                    (semSum (.meas m n)
                      ((p :: ps).map fun q => (q.1, (denote θ q.2).proj (.meas m n))))
                    branches⟩ :=
                denote_letcase_of_meas hsumden hbranch
              rw [hleft]
              have hlin : ∀ ys : List (ℝ × Term),
                  (∀ q ∈ ys, (denote θ q.2).ty = .meas m n) →
                  letcaseSem θ m n A
                      (semSum (.meas m n)
                        (ys.map fun q => (q.1, (denote θ q.2).proj (.meas m n))))
                      branches =
                    semSum A (ys.map fun q =>
                      (q.1, letcaseSem θ m n A
                        ((denote θ q.2).proj (.meas m n)) branches)) := by
                intro ys
                induction ys with
                | nil => intro _; simp [semSum, semZero, letcaseSem]
                | cons q qs ih =>
                    intro hallq
                    simp [semSum, semAdd, semSmul]
                    rw [letcaseSem_add, letcaseSem_smul, ih (fun s hs => hallq s (by simp [hs]))]
              have hallTy : ∀ q ∈ p :: ps, (denote θ q.2).ty = .meas m n :=
                fun q hq => wtyping_denote_typed hθ (hall q hq)
              rw [hlin (p :: ps) hallTy]
              have hred : ∀ q ∈ p :: ps,
                  denote θ (.letcase m q.2 branches) =
                    ⟨A, letcaseSem θ m n A ((denote θ q.2).proj (.meas m n)) branches⟩ :=
                fun q hq => denote_letcase_of_meas (denote_eq_mk_rep (hallTy q hq)) hbranch
              have hhtR := wtyping_subject_reduction
                (WTyping.letcase hlen hbr hscrut) (Step.letcaseSum m (p :: ps) branches hhat)
              have hsameR := wtyping_sameTy hθ _ (wtyping_sum_inv hhtR).2.2
              rw [denote_sum_same_rep (by simp) hsameR]
              refine congrArg (Val.mk A) ?_
              have hmap : ∀ ys : List (ℝ × Term),
                  (∀ q ∈ ys, denote θ (.letcase m q.2 branches) =
                    ⟨A, letcaseSem θ m n A ((denote θ q.2).proj (.meas m n)) branches⟩) →
                  (ys.map fun q => (q.1, .letcase m q.2 branches)).map
                      (fun s => (s.1, (denote θ s.2).proj A)) =
                    ys.map fun q =>
                      (q.1, letcaseSem θ m n A ((denote θ q.2).proj (.meas m n)) branches) := by
                intro ys
                induction ys with
                | nil => intro _; rfl
                | cons q qs ih =>
                    intro hallq
                    have hq := hallq q (by simp)
                    simp only [List.map_cons, hq, proj_mk_rep, ih (fun s hs => hallq s (by simp [hs]))]
              rw [hmap (p :: ps) hred]
  | qletDens n ρ body =>
      cases ht with
      | qlet htρ hbody =>
          have hhtR := wtyping_subject_reduction
            (WTyping.qlet htρ hbody) (Step.qletDens n ρ body)
          have hsameR := wtyping_sameTy hθ _ (wtyping_sum_inv hhtR).2.2
          rw [denote_sum_same_rep (by simpa using combinedDecomposition_ne_nil n ρ) hsameR]
          have hzeros : (List.replicate n (⟨.dens 1, (0 : Op 1)⟩ : Val)).length = n := by simp
          have hzty : ∀ v ∈ List.replicate n (⟨.dens 1, (0 : Op 1)⟩ : Val), v.ty = .dens 1 := by
            intro v hv; simp at hv; simp [hv]
          have hbodyTy := wtyping_denote_typed (Models.consN hθ hzeros hzty) hbody
          have hL : denote θ (.qlet n (.dens n ρ) body) =
              ⟨A, qletSem A n ρ fun fs =>
                (denote (θ.consList (fs.map fun σ => ⟨.dens 1, σ⟩)) body).proj A⟩ := by
            simp only [denote, Val.asDens, castOp, dite_true]
            rw [hbodyTy]
          rw [hL]
          refine congrArg (Val.mk A) ?_
          simp only [qletSem, List.map_map, Function.comp_def]
          congr 1
          apply List.map_congr_left
          intro p _
          rw [denote_substMany]
          have hmap : ((p.2.map fun σ => Term.dens 1 σ).map (denote θ)) =
              p.2.map fun σ => (⟨.dens 1, σ⟩ : Val) := by
            induction p.2 with
            | nil => rfl
            | cons σ σs ih => simp [denote, ih]
          rw [hmap]
  | appL _ ih =>
      cases ht with
      | lolliE hfn _ => simp only [denote, ih hθ hfn]
  | appR _ ih =>
      cases ht with
      | lolliE _ harg => simp only [denote, ih hθ harg]
  | unitary _ ih =>
      cases ht with
      | unitary _ _ ht0 => simp only [denote, ih hθ ht0]
  | meas _ ih =>
      cases ht with
      | meas _ ht0 => simp only [denote, ih hθ ht0]
  | tensorL _ ih =>
      cases ht with
      | tensor ht1 _ => simp only [denote, ih hθ ht1]
  | tensorR _ ih =>
      cases ht with
      | tensor _ ht2 => simp only [denote, ih hθ ht2]
  | @sumAt pref p u u' suff hs0 ih =>
      obtain ⟨_, _, hall⟩ := wtyping_sum_inv ht
      have hsameL := wtyping_sameTy hθ _ hall
      have hhtR := wtyping_subject_reduction ht (Step.sumAt pref p suff hs0)
      have hsameR := wtyping_sameTy hθ _ (wtyping_sum_inv hhtR).2.2
      rw [denote_sum_same_rep (by simp) hsameL, denote_sum_same_rep (by simp) hsameR]
      refine congrArg (Val.mk _) ?_
      simp only [List.map_append, List.map_cons, semSum_append_rep, semSum]
      by_cases hp : p = 0
      · subst hp
        simp only [semSmul_zero_rep]
      · have ht0 := hall (p, u) (by simp)
        have htrue : (true && decide (p ≠ 0)) = true := by simp [hp]
        rw [htrue] at ht0
        rw [ih hθ ht0]
  | letcaseScrut _ ih =>
      cases ht with
      | letcase _ _ hr => simp only [denote, ih hθ hr]
  | qletSrc _ ih =>
      cases ht with
      | qlet ht1 _ => simp only [denote, ih hθ ht1]

lemma wtyping_soundness_steps {Γ : Ctx} {θ : Env} {t r : Term} {A : Ty}
    (hθ : Models θ Γ) (ht : WTyping true Γ t A) (hs : Steps t r) :
    denote θ t = denote θ r := by
  induction hs with
  | refl => rfl
  | tail hprev hstep ih =>
      rw [ih]
      exact wtyping_soundness hθ (wtyping_steps ht hprev) hstep

/-! ## Ground Normalisation and Adequacy for the repaired semantics -/

/-- Ground normalisation: every closed well-typed ground term reduces in
finitely many steps to a unit-trace Hermitian matrix constant whose matrix
matches its repaired denotation. -/
theorem ground_normalisation {t : Term} {n : Nat}
    (ht : Typing Ctx.empty t (.dens n)) :
    ∃ ρ : Op n, IsUnitHerm ρ ∧ Steps t (.dens n ρ) ∧
      denote Env.empty t = ⟨.dens n, ρ⟩ := by
  have hsn : SNStep t := strong_normalisation ht
  have hw : WTyping true Ctx.empty t (.dens n) := wtyping_of_typing ht
  clear ht
  revert hw
  induction hsn with
  | intro x _ ih =>
      intro hw
      cases wtyping_progress hw with
      | inl hv =>
          obtain ⟨ρ, hρ, rfl⟩ := wtyping_value_dens_inv hv hw
          exact ⟨ρ, hρ rfl, Relation.ReflTransGen.refl, rfl⟩
      | inr hstep =>
          obtain ⟨y, hy⟩ := hstep
          have hwy := wtyping_subject_reduction hw hy
          obtain ⟨ρ, hρ, hsteps, hden⟩ := ih y hy hwy
          refine ⟨ρ, hρ, Relation.ReflTransGen.head hy hsteps, ?_⟩
          rw [wtyping_soundness (fun _ _ h => by simp [Ctx.empty] at h) hw hy, hden]

private lemma free_fillVar : ∀ (C : Ctx') (k : Nat), Free k (C.fillVar k)
  | .hole, k => .var k
  | .lam _ _ body, k => .lam (free_fillVar body (k + 1))
  | .appL fn _, k => .appL (free_fillVar fn k)
  | .appR _ arg, k => .appR (free_fillVar arg k)
  | .unitary _ _ s, k => .unitary (free_fillVar s k)
  | .meas _ s, k => .meas (free_fillVar s k)
  | .tensorL s _, k => .tensorL (free_fillVar s k)
  | .tensorR _ r, k => .tensorR (free_fillVar r k)
  | .sumAt pref p s suff, k =>
      .sum (p := (p, s.fillVar k)) (by simp) (free_fillVar s k)
  | .letcaseScrut _ s _, k => .letcaseScrut (free_fillVar s k)
  | .letcaseBranch _ _ pref b suff, k =>
      .letcaseBranch (b := b.fillVar (k + 1)) (by simp) (free_fillVar b (k + 1))
  | .qletSrc _ s _, k => .qletSrc (free_fillVar s k)
  | .qletBody n _ body, k => .qletBody (free_fillVar body (k + n))

private lemma typing_free_some {Γ : Ctx} {t : Term} {A : Ty}
    (ht : Typing Γ t A) : ∀ {k : Nat}, Free k t → Γ k ≠ none := by
  induction ht with
  | ax h => intro k hk; cases hk; simp [h]
  | lolliI _ ih => intro k hk; cases hk with | lam hf => exact ih hf
  | lolliE hsplit _ _ ih1 ih2 =>
      intro k hk; cases hk with
      | appL hf =>
          have h1 := ih1 hf
          cases hsplit k with
          | inl h => exact fun h0 => h1 (h.1.trans h0)
          | inr h => exact (h1 h.2).elim
      | appR hf =>
          have h2 := ih2 hf
          cases hsplit k with
          | inl h => exact (h2 h.2).elim
          | inr h => exact fun h0 => h2 (h.1.trans h0)
  | densAx _ => intro k hk; cases hk
  | unitary _ _ _ ih => intro k hk; cases hk with | unitary hf => exact ih hf
  | meas _ _ ih => intro k hk; cases hk with | meas hf => exact ih hf
  | tensor hsplit _ _ ih1 ih2 =>
      intro k hk; cases hk with
      | tensorL hf =>
          have h1 := ih1 hf
          cases hsplit k with
          | inl h => exact fun h0 => h1 (h.1.trans h0)
          | inr h => exact (h1 h.2).elim
      | tensorR hf =>
          have h2 := ih2 hf
          cases hsplit k with
          | inl h => exact (h2 h.2).elim
          | inr h => exact fun h0 => h2 (h.1.trans h0)
  | sum _ _ _ ih => intro k hk; cases hk with | sum hm hf => exact ih _ hm hf
  | letcase _ _ _ ihb ihr =>
      intro k hk; cases hk with
      | letcaseScrut hf => exact ihr hf
      | letcaseBranch hm hf =>
          have := ihb _ hm hf
          simp [Ctx.single, Ctx.cons, Ctx.empty] at this
  | qlet hsplit _ _ ih1 ih2 =>
      intro k hk; cases hk with
      | qletSrc hf =>
          have h1 := ih1 hf
          cases hsplit k with
          | inl h => exact fun h0 => h1 (h.1.trans h0)
          | inr h => exact (h1 h.2).elim
      | qletBody hf =>
          have h2 := ih2 hf
          rw [Ctx.consN_of_ge (Nat.le_add_left _ _), Nat.add_sub_cancel] at h2
          cases hsplit k with
          | inl h => exact (h2 h.2).elim
          | inr h => exact fun h0 => h2 (h.1.trans h0)

private def dropAt (k : Nat) (Γ : Ctx) : Ctx :=
  fun i => if i = k then none else Γ i

private lemma split_dropAt_left {k : Nat} {Γ Γ1 Γ2 : Ctx}
    (hs : Split Γ Γ1 Γ2) (h2 : Γ2 k = none) :
    Split (dropAt k Γ) (dropAt k Γ1) Γ2 := by
  intro i
  by_cases hi : i = k
  · subst hi; exact Or.inl ⟨by simp [dropAt], h2⟩
  · simpa [dropAt, hi] using hs i

private lemma split_dropAt_right {k : Nat} {Γ Γ1 Γ2 : Ctx}
    (hs : Split Γ Γ1 Γ2) (h1 : Γ1 k = none) :
    Split (dropAt k Γ) Γ1 (dropAt k Γ2) := by
  intro i
  by_cases hi : i = k
  · subst hi; exact Or.inr ⟨by simp [dropAt], h1⟩
  · simpa [dropAt, hi] using hs i

private lemma split_dropAt_both {k : Nat} {Γ Γ1 Γ2 : Ctx}
    (hs : Split Γ Γ1 Γ2) : Split (dropAt k Γ) (dropAt k Γ1) (dropAt k Γ2) := by
  intro i
  by_cases hi : i = k
  · subst hi; exact Or.inl ⟨by simp [dropAt], by simp [dropAt]⟩
  · simpa [dropAt, hi] using hs i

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

private lemma typing_dropAt_of_not_free {Γ : Ctx} {t : Term} {A : Ty}
    (ht : Typing Γ t A) : ∀ {k : Nat}, ¬ Free k t → Typing (dropAt k Γ) t A := by
  induction ht with
  | @ax _ i _ h =>
      intro k hk
      have hne : i ≠ k := fun heq => hk (by subst heq; exact Free.var i)
      exact Typing.ax (by simp [dropAt, hne, h])
  | @lolliI Γ0 _ A0 _ _ ih =>
      intro k hk
      have hcons : Ctx.cons (some A0) (dropAt k Γ0) = dropAt (k + 1) (Ctx.cons (some A0) Γ0) := by
        funext i; cases i <;> simp [Ctx.cons, dropAt]
      refine Typing.lolliI ?_
      rw [hcons]
      exact ih fun hf => hk (.lam hf)
  | lolliE hsplit _ _ ih1 ih2 =>
      intro k hk
      exact Typing.lolliE (split_dropAt_both hsplit)
        (ih1 fun hf => hk (.appL hf)) (ih2 fun hf => hk (.appR hf))
  | densAx hρ => intro _ _; exact Typing.densAx hρ
  | unitary hle hU _ ih => intro k hk; exact Typing.unitary hle hU (ih fun hf => hk (.unitary hf))
  | meas hle _ ih => intro k hk; exact Typing.meas hle (ih fun hf => hk (.meas hf))
  | tensor hsplit _ _ ih1 ih2 =>
      intro k hk
      exact Typing.tensor (split_dropAt_both hsplit)
        (ih1 fun hf => hk (.tensorL hf)) (ih2 fun hf => hk (.tensorR hf))
  | sum hne hcoeff _ ih =>
      intro k hk
      exact Typing.sum hne hcoeff fun p hp => ih p hp fun hf => hk (.sum hp hf)
  | letcase hlen hbr _ _ ihr =>
      intro k hk
      exact Typing.letcase hlen hbr (ihr fun hf => hk (.letcaseScrut hf))
  | @qlet _ _ Γ2 n _ _ _ hsplit _ _ ih1 ih2 =>
      intro k hk
      have hconsN : Ctx.consN n (some (.dens 1)) (dropAt k Γ2) =
          dropAt (k + n) (Ctx.consN n (some (.dens 1)) Γ2) := by
        funext i
        by_cases hi : i < n
        · have hne : i ≠ k + n := by omega
          simp [Ctx.consN_of_lt hi, dropAt, hne]
        · have hge : n ≤ i := Nat.le_of_not_lt hi
          by_cases hik : i = k + n
          · subst hik; simp [Ctx.consN_of_ge hge, dropAt]
          · have hsub : i - n ≠ k := by omega
            simp [Ctx.consN_of_ge hge, dropAt, hik, hsub]
      refine Typing.qlet (split_dropAt_both hsplit) (ih1 fun hf => hk (.qletSrc hf)) ?_
      rw [hconsN]
      exact ih2 fun hf => hk (.qletBody hf)

private lemma ctx_plug_typing_aux {A : Ty} {t : Term} (ht : Typing Ctx.empty t A) :
    ∀ (C : Ctx') (k : Nat) (Γ : Ctx) (B : Ty),
      HoleFresh C k →
      Γ k = some A →
      Typing Γ (C.fillVar k) B →
      Typing (dropAt k Γ) (C.plug t) B
  | .hole, k, Γ, B, _, hΓ, hty => by
      cases hty with
      | ax hax =>
          rw [hΓ] at hax
          injection hax with hAB
          subst hAB
          exact typing_weaken (fun i C hC => by simp [Ctx.empty] at hC) ht
  | .lam A0 B0 body, k, Γ, B, hfr, hΓ, hty => by
      cases hty with
      | lolliI hbody =>
          have hcons : Ctx.cons (some A0) (dropAt k Γ) =
              dropAt (k + 1) (Ctx.cons (some A0) Γ) := by
            funext i
            cases i with
            | zero => simp [Ctx.cons, dropAt]
            | succ i => simp [Ctx.cons, dropAt]
          refine Typing.lolliI ?_
          rw [hcons]
          exact ctx_plug_typing_aux ht body (k + 1) _ _ hfr hΓ hbody
  | .appL fn arg, k, Γ, B, hfr, hΓ, hty => by
      cases hty with
      | lolliE hsplit hfn harg =>
          have h1ne := typing_free_some hfn (free_fillVar fn k)
          rcases hsplit k with ⟨h1, h2⟩ | ⟨_, h1⟩
          · exact Typing.lolliE (split_dropAt_left hsplit h2)
              (ctx_plug_typing_aux ht fn k _ _ hfr (h1.trans hΓ) hfn) harg
          · exact (h1ne h1).elim
  | .appR fn arg, k, Γ, B, hfr, hΓ, hty => by
      cases hty with
      | lolliE hsplit hfn harg =>
          have h2ne := typing_free_some harg (free_fillVar arg k)
          rcases hsplit k with ⟨_, h2⟩ | ⟨h2, h1⟩
          · exact (h2ne h2).elim
          · exact Typing.lolliE (split_dropAt_right hsplit h1) hfn
              (ctx_plug_typing_aux ht arg k _ _ hfr (h2.trans hΓ) harg)
  | .unitary m U s, k, Γ, B, hfr, hΓ, hty => by
      cases hty with
      | unitary hle hU hs =>
          exact Typing.unitary hle hU (ctx_plug_typing_aux ht s k _ _ hfr hΓ hs)
  | .meas m s, k, Γ, B, hfr, hΓ, hty => by
      cases hty with
      | meas hle hs =>
          exact Typing.meas hle (ctx_plug_typing_aux ht s k _ _ hfr hΓ hs)
  | .tensorL s r, k, Γ, B, hfr, hΓ, hty => by
      cases hty with
      | tensor hsplit hs hr =>
          have h1ne := typing_free_some hs (free_fillVar s k)
          rcases hsplit k with ⟨h1, h2⟩ | ⟨_, h1⟩
          · exact Typing.tensor (split_dropAt_left hsplit h2)
              (ctx_plug_typing_aux ht s k _ _ hfr (h1.trans hΓ) hs) hr
          · exact (h1ne h1).elim
  | .tensorR s r, k, Γ, B, hfr, hΓ, hty => by
      cases hty with
      | tensor hsplit hs hr =>
          have h2ne := typing_free_some hr (free_fillVar r k)
          rcases hsplit k with ⟨_, h2⟩ | ⟨h2, h1⟩
          · exact (h2ne h2).elim
          · exact Typing.tensor (split_dropAt_right hsplit h1) hs
              (ctx_plug_typing_aux ht r k _ _ hfr (h2.trans hΓ) hr)
  | .sumAt pref p s suff, k, Γ, B, hfr, hΓ, hty => by
      obtain ⟨hpref, hsfr, hsuff⟩ := hfr
      cases hty with
      | sum _ hcoeff hall =>
          refine Typing.sum (by simp) (by simpa [List.map_append, List.map_cons] using hcoeff)
            fun q hq => ?_
          simp only [List.mem_append, List.mem_cons] at hq
          rcases hq with hq | rfl | hq
          · exact typing_dropAt_of_not_free (hall q (by simp [hq])) (hpref q hq)
          · exact ctx_plug_typing_aux ht s k _ _ hsfr hΓ (hall (p, s.fillVar k) (by simp))
          · exact typing_dropAt_of_not_free (hall q (by simp [hq])) (hsuff q hq)
  | .letcaseScrut m s bs, k, Γ, B, hfr, hΓ, hty => by
      cases hty with
      | letcase hlen hbr hs =>
          exact Typing.letcase hlen hbr (ctx_plug_typing_aux ht s k _ _ hfr hΓ hs)
  | .letcaseBranch m s pref b suff, k, Γ, B, _, _, hty => by
      cases hty with
      | letcase _ hbr _ =>
          have hne := typing_free_some (hbr (b.fillVar (k + 1)) (by simp))
            (free_fillVar b (k + 1))
          simp [Ctx.single, Ctx.cons, Ctx.empty] at hne
  | .qletSrc n s body, k, Γ, B, hfr, hΓ, hty => by
      cases hty with
      | qlet hsplit hs hbody =>
          have h1ne := typing_free_some hs (free_fillVar s k)
          rcases hsplit k with ⟨h1, h2⟩ | ⟨_, h1⟩
          · exact Typing.qlet (split_dropAt_left hsplit h2)
              (ctx_plug_typing_aux ht s k _ _ hfr (h1.trans hΓ) hs) hbody
          · exact (h1ne h1).elim
  | .qletBody n s body, k, Γ, B, hfr, hΓ, hty => by
      cases hty with
      | @qlet _ _ Γ2 _ _ _ _ hsplit hs hbody =>
          have h2ne := typing_free_some hbody (free_fillVar body (k + n))
          rw [Ctx.consN_of_ge (Nat.le_add_left _ _), Nat.add_sub_cancel] at h2ne
          rcases hsplit k with ⟨_, h2⟩ | ⟨h2, h1⟩
          · exact (h2ne h2).elim
          · have hconsN : Ctx.consN n (some (.dens 1)) (dropAt k Γ2) =
                dropAt (k + n) (Ctx.consN n (some (.dens 1)) Γ2) := by
              funext i
              by_cases hi : i < n
              · have hne : i ≠ k + n := by omega
                simp [Ctx.consN_of_lt hi, dropAt, hne]
              · have hge : n ≤ i := Nat.le_of_not_lt hi
                by_cases hik : i = k + n
                · subst hik
                  simp [Ctx.consN_of_ge hge, dropAt]
                · have hsub : i - n ≠ k := by omega
                  simp [Ctx.consN_of_ge hge, dropAt, hik, hsub]
            refine Typing.qlet (split_dropAt_right hsplit h1) hs ?_
            rw [hconsN]
            refine ctx_plug_typing_aux ht body (k + n) _ _ hfr ?_ hbody
            rw [Ctx.consN_of_ge (Nat.le_add_left _ _), Nat.add_sub_cancel]
            exact h2.trans hΓ

/-- Observational equivalence up to unit-trace Hermitian matrix normal forms
(the natural refinement of Definition 5.1 for Section 3.4's affine real
combinations). -/
def ObsEqHerm (A : Ty) (t r : Term) : Prop :=
  ∀ (C : Ctx') (n : Nat),
    HoleFresh C 0 →
    Typing (Ctx.single A) (C.fillVar 0) (.dens n) →
    ∃ ρ : Op n, IsUnitHerm ρ ∧
      Steps (C.plug t) (.dens n ρ) ∧ Steps (C.plug r) (.dens n ρ)

/-- Theorem 5.5 (Adequacy) for the repaired semantics, up to unit-trace
Hermitian matrix normal forms. -/
theorem adequacy_repaired {A : Ty} {t r : Term}
    (ht : Typing Ctx.empty t A) (hr : Typing Ctx.empty r A)
    (heq : denote Env.empty t = denote Env.empty r) :
    ObsEqHerm A t r := by
  intro C n hfr hC
  have hdrop : dropAt 0 (Ctx.single A) = Ctx.empty := by
    funext i; cases i <;> simp [dropAt, Ctx.single, Ctx.cons, Ctx.empty]
  have hCt : Typing Ctx.empty (C.plug t) (.dens n) := by
    rw [← hdrop]
    exact ctx_plug_typing_aux ht C 0 (Ctx.single A) (.dens n) hfr rfl hC
  have hCr : Typing Ctx.empty (C.plug r) (.dens n) := by
    rw [← hdrop]
    exact ctx_plug_typing_aux hr C 0 (Ctx.single A) (.dens n) hfr rfl hC
  obtain ⟨ρ1, hρ1, hst1, hden1⟩ := ground_normalisation hCt
  obtain ⟨ρ2, _, hst2, hden2⟩ := ground_normalisation hCr
  have hct : Closed t := fun i hi => typing_free_some ht hi rfl
  have hcr : Closed r := fun i hi => typing_free_some hr hi rfl
  have hcomp : denote Env.empty (C.plug t) = denote Env.empty (C.plug r) :=
    compositionality_repaired C t r hct hcr Env.empty heq
  rw [hden1, hden2] at hcomp
  have hρeq : ρ1 = ρ2 := by cases hcomp; rfl
  subst hρeq
  exact ⟨ρ1, hρ1, hst1, hst2⟩

/-! ## Why literal `ObsEq` (requiring `IsDensity`) fails even for `t = r` -/

private lemma step_srCounter_inv {u : Term}
    (h : Step subjectReductionCounterTerm u) :
    u = .dens 1 subjectReductionCounterMatrix := by
  have hne : proj0 ≠ proj1 := by
    intro heq
    have := congrFun (congrFun heq 0) 0
    simp [proj0, proj1] at this
  rcases AdequacyCE.step_sum_inv' h with
    ⟨pref, p, t, t', suff, hxs, hstep, _⟩ |
    ⟨m, ys, hxs, rfl⟩ |
    ⟨p, t, ps, hxs, _⟩ |
    ⟨pref, mid, suff, p, q, t, hxs, _⟩
  · cases pref with
    | nil =>
        simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at hxs
        obtain ⟨⟨_, rfl⟩, _⟩ := hxs
        cases hstep
    | cons a pref' =>
        cases pref' with
        | nil =>
            simp only [List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq] at hxs
            obtain ⟨_, ⟨_, rfl⟩, _⟩ := hxs
            cases hstep
        | cons _ _ => simp at hxs
  · rcases ys with _ | ⟨⟨c1, ρ1⟩, _ | ⟨⟨c2, ρ2⟩, _ | _⟩⟩ <;> simp at hxs
    obtain ⟨⟨rfl, hm, h1⟩, ⟨rfl, _, h2⟩⟩ := hxs
    subst hm
    cases eq_of_heq h1
    cases eq_of_heq h2
    rfl
  · rcases ps with _ | ⟨q, _ | _⟩ <;> simp at hxs
    obtain ⟨⟨_, rfl⟩, ⟨_, h01⟩⟩ := hxs
    exact (hne (eq_of_heq (AdequacyCE.dens_inj h01).2).symm).elim
  · have hlen := congrArg List.length hxs
    rcases pref with _ | _ <;> rcases mid with _ | _ <;> rcases suff with _ | _
    · simp only [List.nil_append] at hxs
      injection hxs with h1 hrest
      injection hrest with h2 _
      have ht1 : Term.dens 1 proj0 = t := congrArg Prod.snd h1
      have ht2 : Term.dens 1 proj1 = t := congrArg Prod.snd h2
      exact (hne (eq_of_heq (AdequacyCE.dens_inj (ht1.trans ht2.symm)).2)).elim
    all_goals (simp only [List.length_cons, List.length_nil, List.length_append] at hlen; omega)

/-- Even for the repaired semantics and `t = r`, literal `ObsEq` (which
demands a positive-semidefinite `IsDensity` normal form) fails on
`subjectReductionCounterTerm`, because Section 3.4 allows negative weights
that collapse to a unit-trace Hermitian matrix with a negative eigenvalue. -/
theorem not_adequacy_repaired_density :
    ∃ (A : Ty) (t : Term),
      Typing Ctx.empty t A ∧
      denote Env.empty t = denote Env.empty t ∧
      ¬ ObsEq A t t := by
  refine ⟨.dens 1, subjectReductionCounterTerm, subjectReductionCounterTerm_typed, rfl, ?_⟩
  intro hobs
  obtain ⟨k, ρ, hdens, hst, _⟩ := hobs .hole 1 (Typing.ax (by simp [Ctx.single, Ctx.cons]))
  rcases Relation.ReflTransGen.cases_head hst with heq | ⟨u, hu, hrest⟩
  · simp [Ctx'.plug, subjectReductionCounterTerm] at heq
  · have hu' := step_srCounter_inv hu
    subst hu'
    have heq : Term.dens k ρ = Term.dens 1 subjectReductionCounterMatrix := by
      rcases Relation.ReflTransGen.cases_head hrest with h1 | ⟨_, hstep, _⟩
      · exact h1.symm
      · cases hstep
    injection heq with hk hρ
    subst hk
    cases eq_of_heq hρ
    exact not_isDensity_subjectReductionCounterMatrix hdens

end LambdaRhoCirc.Repaired
