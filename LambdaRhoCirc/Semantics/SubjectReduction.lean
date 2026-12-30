module

public import LambdaRhoCirc.Quantum.MatrixLemmas
public import LambdaRhoCirc.Quantum.PauliProp
public import LambdaRhoCirc.Semantics.Reduction
public import LambdaRhoCirc.Semantics.SubstitutionLemma
public import LambdaRhoCirc.Semantics.Typing

/-!
# Subject reduction

Theorem 5.1 of arXiv:2608.29380, proved as in Appendix C.2. The proof is
by induction on the reduction derivation. Beta uses the substitution
lemma. The main `let` rule uses simultaneous substitution of the
single-qubit factors of the combined decomposition.

Appendix C.2 treats the collapse `∑ p_i ρ_i → ρ'` by rule `ax_ρ`. That
step needs `ρ'` to be a density matrix. Table 2 states the collapse with
no such side condition, and Section 3.4 allows negative coefficients, so
the weighted sum need not be positive semidefinite. The collapse case of
Theorem 5.1 therefore does not go through. The other cases of Appendix
C.2 are proved below, and a concrete counterexample is proved after them.
-/

@[expose] public section

open scoped ComplexOrder

namespace LambdaRhoCirc

lemma typing_dens_inv {Γ : Ctx} {n : Nat} {ρ : Op n} {A : Ty}
    (h : Typing Γ (.dens n ρ) A) : A = .dens n ∧ IsDensity ρ := by
  cases h with
  | densAx hρ => exact ⟨rfl, hρ⟩

lemma typing_sum_inv {Γ : Ctx} {xs : List (ℝ × Term)} {A : Ty}
    (h : Typing Γ (.sum xs) A) :
    xs ≠ [] ∧ (xs.map Prod.fst).sum = 1 ∧ ∀ p ∈ xs, Typing Γ p.2 A := by
  cases h with
  | sum hne hsum hall => exact ⟨hne, hsum, hall⟩

lemma typing_app_inv {Γ : Ctx} {t r : Term} {B : Ty}
    (h : Typing Γ (.app t r) B) :
    ∃ Γ1 Γ2 A, Split Γ Γ1 Γ2 ∧ Typing Γ1 t (.lolli A B) ∧ Typing Γ2 r A := by
  cases h with
  | lolliE hs ht hr => exact ⟨_, _, _, hs, ht, hr⟩

lemma typing_lam_inv {Γ : Ctx} {t : Term} {A B : Ty}
    (h : Typing Γ (.lam A B t) (.lolli A B)) :
    Typing (Ctx.cons (some A) Γ) t B := by
  cases h with
  | lolliI h => exact h

lemma typing_unitary_inv {Γ : Ctx} {m : Nat} {U : Op m} {t : Term} {A : Ty}
    (h : Typing Γ (.unitary m U t) A) :
    ∃ n, A = .dens n ∧ m ≤ n ∧ IsUnitary U ∧ Typing Γ t (.dens n) := by
  cases h with
  | unitary hle hU ht => exact ⟨_, rfl, hle, hU, ht⟩

lemma typing_meas_inv {Γ : Ctx} {m : Nat} {t : Term} {A : Ty}
    (h : Typing Γ (.meas m t) A) :
    ∃ n, A = .meas m n ∧ m ≤ n ∧ Typing Γ t (.dens n) := by
  cases h with
  | meas hle ht => exact ⟨_, rfl, hle, ht⟩

lemma typing_tensor_inv {Γ : Ctx} {t r : Term} {A : Ty}
    (h : Typing Γ (.tensor t r) A) :
    ∃ Γ1 Γ2 n m, A = .dens (n + m) ∧ Split Γ Γ1 Γ2 ∧
      Typing Γ1 t (.dens n) ∧ Typing Γ2 r (.dens m) := by
  cases h with
  | tensor hs ht hr => exact ⟨_, _, _, _, rfl, hs, ht, hr⟩

lemma typing_letcase_inv {Γ : Ctx} {m : Nat} {r : Term} {branches : List Term}
    {A : Ty} (h : Typing Γ (.letcase m r branches) A) :
    ∃ n, branches.length = 2 ^ m ∧
      (∀ t ∈ branches, Typing (Ctx.single (.dens n)) t A) ∧
      Typing Γ r (.meas m n) := by
  cases h with
  | letcase hlen hbr hr => exact ⟨_, hlen, hbr, hr⟩

lemma typing_qlet_inv {Γ : Ctx} {n : Nat} {t s : Term} {A : Ty}
    (h : Typing Γ (.qlet n t s) A) :
    ∃ Γ1 Γ2, Split Γ Γ1 Γ2 ∧ Typing Γ1 t (.dens n) ∧
      Typing (Ctx.consN n (some (.dens 1)) Γ2) s A := by
  cases h with
  | qlet hs ht hsbody => exact ⟨_, _, hs, ht, hsbody⟩

lemma sumMerge_map_fst (pref mid suff : List (ℝ × Term)) (p q : ℝ) (t : Term) :
    ((pref ++ (p + q, t) :: mid ++ suff).map Prod.fst).sum =
      ((pref ++ (p, t) :: mid ++ (q, t) :: suff).map Prod.fst).sum := by
  simp [List.map_append, List.sum_append, add_assoc, add_left_comm]

lemma sumMerge_ne_nil (pref mid suff : List (ℝ × Term)) (p q : ℝ) (t : Term) :
    pref ++ (p + q, t) :: mid ++ suff ≠ [] := by
  simp

lemma sumMerge_typed {Γ : Ctx} {A : Ty} {pref mid suff : List (ℝ × Term)}
    {p q : ℝ} {t : Term}
    (hall : ∀ s ∈ pref ++ (p, t) :: mid ++ (q, t) :: suff, Typing Γ s.2 A)
    {r : ℝ × Term} (hr : r ∈ pref ++ (p + q, t) :: mid ++ suff) :
    Typing Γ r.2 A := by
  have ht : Typing Γ t A := hall (p, t) (by simp [List.mem_append])
  simp [List.mem_append, List.mem_cons] at hr
  rcases hr with hr | hr | hr | hr
  · exact hall r (by simp [List.mem_append, hr])
  · subst hr
    exact ht
  · exact hall r (by simp [List.mem_append, hr])
  · exact hall r (by simp [List.mem_append, hr])

lemma sumApp_map_fst (xs : List (ℝ × Term)) (r : Term) :
    ((xs.map fun p => (p.1, Term.app p.2 r)).map Prod.fst) = xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons p ps ih => simp [ih]

lemma sumApp_ne_nil {xs : List (ℝ × Term)} (h : xs ≠ []) (r : Term) :
    xs.map (fun p => (p.1, Term.app p.2 r)) ≠ [] := by
  cases xs with
  | nil => exact (h rfl).elim
  | cons _ _ => simp

lemma sumApp_mem {xs : List (ℝ × Term)} {r : Term} {p : ℝ × Term}
    (hp : p ∈ xs.map fun q => (q.1, Term.app q.2 r)) :
    ∃ q ∈ xs, p = (q.1, Term.app q.2 r) :=
  let ⟨q, hq, heq⟩ := List.mem_map.mp hp
  ⟨q, hq, heq.symm⟩

lemma letcaseSum_map_fst (m : Nat) (xs : List (ℝ × Term)) (branches : List Term) :
    ((xs.map fun p => (p.1, Term.letcase m p.2 branches)).map Prod.fst) =
      xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons p ps ih => simp [ih]

lemma letcaseSum_ne_nil {xs : List (ℝ × Term)} (h : xs ≠ [])
    (m : Nat) (branches : List Term) :
    xs.map (fun p => (p.1, Term.letcase m p.2 branches)) ≠ [] := by
  cases xs with
  | nil => exact (h rfl).elim
  | cons _ _ => simp

lemma letcaseSum_mem {m : Nat} {xs : List (ℝ × Term)} {branches : List Term}
    {p : ℝ × Term}
    (hp : p ∈ xs.map fun q => (q.1, Term.letcase m q.2 branches)) :
    ∃ q ∈ xs, p = (q.1, Term.letcase m q.2 branches) :=
  let ⟨q, hq, heq⟩ := List.mem_map.mp hp
  ⟨q, hq, heq.symm⟩

lemma sumAt_map_fst (pref : List (ℝ × Term)) (p : ℝ) (t t' : Term)
    (suff : List (ℝ × Term)) :
    ((pref ++ (p, t') :: suff).map Prod.fst) =
      ((pref ++ (p, t) :: suff).map Prod.fst) := by
  simp [List.map_append]

lemma sumAt_ne_nil (pref : List (ℝ × Term)) (p : ℝ) (t : Term)
    (suff : List (ℝ × Term)) :
    pref ++ (p, t) :: suff ≠ [] := by
  simp

lemma sumAt_typed {Γ : Ctx} {A : Ty} {pref suff : List (ℝ × Term)} {p : ℝ}
    {t t' : Term}
    (hall : ∀ s ∈ pref ++ (p, t) :: suff, Typing Γ s.2 A)
    (ht' : Typing Γ t' A)
    {q : ℝ × Term} (hq : q ∈ pref ++ (p, t') :: suff) :
    Typing Γ q.2 A := by
  simp [List.mem_append, List.mem_cons] at hq
  rcases hq with hq | hq | hq
  · exact hall q (by simp [List.mem_append, hq])
  · subst hq
    exact ht'
  · exact hall q (by simp [List.mem_append, hq])

lemma finRange_map_sum {n : Nat} (f : Fin n → ℝ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  simp [Fin.sum_univ_def, List.finRange]

lemma combinedDecomposition_ne_nil (n : Nat) (ρ : Op n) :
    combinedDecomposition n ρ ≠ [] := by
  intro h
  let s : Fin n → Pauli := fun _ => Pauli.I
  let ls : Fin n → Fin 2 := fun _ => 0
  have hs : s ∈ (Finset.univ : Finset (Fin n → Pauli)).toList :=
    Finset.mem_toList.mpr (Finset.mem_univ _)
  have hls : ls ∈ (Finset.univ : Finset (Fin n → Fin 2)).toList :=
    Finset.mem_toList.mpr (Finset.mem_univ _)
  have hmem : (pauliCoeff (pauliStringOp n s) ρ * eigProdFun n s ls,
      combinedFactors n s ls) ∈ combinedDecomposition n ρ := by
    refine List.mem_flatMap.mpr ⟨s, hs, ?_⟩
    exact List.mem_map.mpr ⟨ls, hls, rfl⟩
  simp [h] at hmem

lemma combinedDecomposition_map_fst (n : Nat) (ρ : Op n) (body : Term) :
    (((combinedDecomposition n ρ).map fun p =>
        (p.1, Term.subst (Term.substMany (p.2.map fun σ => Term.dens 1 σ)) body)).map
      Prod.fst) =
      (combinedDecomposition n ρ).map Prod.fst := by
  induction combinedDecomposition n ρ with
  | nil => rfl
  | cons p ps ih => simp [ih]

lemma qlet_factors_typed {n : Nat} {ρ : Op n} {p : ℝ × List (Op 1)}
    (hp : p ∈ combinedDecomposition n ρ) :
    (p.2.map fun σ => Term.dens 1 σ).length = n ∧
      ∀ i, (hi : i < n) →
        Typing Ctx.empty
          ((p.2.map fun σ => Term.dens 1 σ)[i]'(by
            simpa [combinedDecomposition_factors_length hp] using hi))
          (.dens 1) := by
  have hlen : p.2.length = n := combinedDecomposition_factors_length hp
  refine ⟨by simp [hlen], ?_⟩
  intro i hi
  have hi' : i < p.2.length := by simpa [hlen] using hi
  have hmem : p.2[i] ∈ p.2 := List.getElem_mem hi'
  have hdens : IsDensity p.2[i] := combinedDecomposition_factors_density hp _ hmem
  simpa [List.getElem_map] using Typing.densAx (Γ := Ctx.empty) hdens

/-- Every collapse step in a reduction derivation produces a density matrix.
Appendix C.2 uses this tacitly when it types the collapsed matrix by
`ax_ρ`. Table 2 does not guarantee it. -/
inductive CollapsesDensity : ∀ {t r : Term}, Step t r → Prop where
  | beta (A B : Ty) (t r : Term) :
      CollapsesDensity (Step.beta A B t r)
  | unitaryDens {m n : Nat} (h : m ≤ n) (U : Op m) (ρ : Op n) :
      CollapsesDensity (Step.unitaryDens h U ρ)
  | tensorDens {n m : Nat} (ρ : Op n) (σ : Op m) :
      CollapsesDensity (Step.tensorDens ρ σ)
  | sumDens {n : Nat} (xs : List (ℝ × Op n))
      (hρ : IsDensity (weightedSum xs)) :
      CollapsesDensity (Step.sumDens xs)
  | sumSame (p : ℝ) (t : Term) (ps : List ℝ) :
      CollapsesDensity (Step.sumSame p t ps)
  | sumMerge (pref mid suff : List (ℝ × Term)) (p q : ℝ) (t : Term) :
      CollapsesDensity (Step.sumMerge pref mid suff p q t)
  | sumApp (xs : List (ℝ × Term)) (r : Term) :
      CollapsesDensity (Step.sumApp xs r)
  | letcaseMeas (m n : Nat) (h : m ≤ n) (ρ : Op n) (branches : List Term)
      (hlen : branches.length = 2 ^ m) :
      CollapsesDensity (Step.letcaseMeas m n h ρ branches hlen)
  | letcaseSum (m : Nat) (xs : List (ℝ × Term)) (branches : List Term)
      (hhat : ∀ p ∈ xs, HatValue p.2) :
      CollapsesDensity (Step.letcaseSum m xs branches hhat)
  | qletDens (n : Nat) (ρ : Op n) (body : Term) :
      CollapsesDensity (Step.qletDens n ρ body)
  | appL {t t' r : Term} {hs : Step t t'} :
      CollapsesDensity hs → CollapsesDensity (Step.appL hs)
  | appR {t r r' : Term} {hs : Step r r'} :
      CollapsesDensity hs → CollapsesDensity (Step.appR hs)
  | unitary {m : Nat} {U : Op m} {t t' : Term} {hs : Step t t'} :
      CollapsesDensity hs → CollapsesDensity (Step.unitary hs)
  | meas {m : Nat} {t t' : Term} {hs : Step t t'} :
      CollapsesDensity hs → CollapsesDensity (Step.meas hs)
  | tensorL {t t' r : Term} {hs : Step t t'} :
      CollapsesDensity hs → CollapsesDensity (Step.tensorL hs)
  | tensorR {t r r' : Term} {hs : Step r r'} :
      CollapsesDensity hs → CollapsesDensity (Step.tensorR hs)
  | sumAt (pref : List (ℝ × Term)) (p : ℝ) {t t' : Term}
      (suff : List (ℝ × Term)) {hs : Step t t'} :
      CollapsesDensity hs → CollapsesDensity (Step.sumAt pref p suff hs)
  | letcaseScrut {m : Nat} {r r' : Term} {branches : List Term}
      {hs : Step r r'} :
      CollapsesDensity hs → CollapsesDensity (Step.letcaseScrut hs)
  | qletSrc {n : Nat} {t t' body : Term} {hs : Step t t'} :
      CollapsesDensity hs → CollapsesDensity (Step.qletSrc hs)

/-- Subject reduction for a derivation in which every collapse produces a
density matrix. The unrestricted statement of Theorem 5.1 is false; the
counterexample is `subject_reduction_counterexample`. -/
theorem subject_reduction_of_density_collapses {Γ : Ctx} {t r : Term} {A : Ty}
    (ht : Typing Γ t A) (hs : Step t r) (hc : CollapsesDensity hs) :
    Typing Γ r A := by
  induction hc generalizing Γ A with
  | beta A' B' t r =>
      obtain ⟨Γ1, Γ2, Aarg, hsplit, hlam, hr⟩ := typing_app_inv ht
      cases hlam with
      | lolliI hbody =>
          exact typing_subst_beta hsplit hbody hr
  | unitaryDens h U ρ =>
      obtain ⟨n0, hA, hle, hU, htρ⟩ := typing_unitary_inv ht
      obtain ⟨hden, hρ⟩ := typing_dens_inv htρ
      subst hA
      have hn : n0 = _ := Ty.dens.inj hden
      subst hn
      exact Typing.densAx (isDensity_evolve (isUnitary_padRight hle hU) hρ)
  | tensorDens ρ σ =>
      obtain ⟨Γ1, Γ2, n, m, hA, _, htρ, htσ⟩ := typing_tensor_inv ht
      obtain ⟨hρty, hρ⟩ := typing_dens_inv htρ
      obtain ⟨hσty, hσ⟩ := typing_dens_inv htσ
      subst hA
      have hn : n = _ := Ty.dens.inj hρty
      have hm : m = _ := Ty.dens.inj hσty
      subst hn
      subst hm
      exact Typing.densAx (isDensity_kronOp hρ hσ)
  | sumDens xs hρ =>
      obtain ⟨hne, _, hall⟩ := typing_sum_inv ht
      cases xs with
      | nil => exact (hne rfl).elim
      | cons p ps =>
          have hA : A = .dens _ :=
            (typing_dens_inv (hall (p.1, Term.dens _ p.2) (by simp))).1
          subst hA
          exact Typing.densAx hρ
  | sumSame p t ps =>
      obtain ⟨_, _, hall⟩ := typing_sum_inv ht
      exact hall (p, t) (by simp)
  | sumMerge pref mid suff p q t =>
      obtain ⟨_, hsum, hall⟩ := typing_sum_inv ht
      refine Typing.sum (sumMerge_ne_nil pref mid suff p q t) ?_ ?_
      · rw [sumMerge_map_fst]
        exact hsum
      · intro r hr
        exact sumMerge_typed hall hr
  | sumApp xs r =>
      obtain ⟨Γ1, Γ2, B, hsplit, hsum, hr⟩ := typing_app_inv ht
      obtain ⟨hne, hcoeff, hall⟩ := typing_sum_inv hsum
      refine Typing.sum (sumApp_ne_nil hne r) (by rw [sumApp_map_fst]; exact hcoeff) ?_
      intro p hp
      obtain ⟨q, hq, rfl⟩ := sumApp_mem hp
      exact Typing.lolliE hsplit (hall q hq) hr
  | letcaseMeas m n h ρ branches hlen =>
      obtain ⟨n0, hlen', hbr, hmeas⟩ := typing_letcase_inv ht
      obtain ⟨n1, hmeasTy, hle, htρ⟩ := typing_meas_inv hmeas
      obtain ⟨hden, hρ⟩ := typing_dens_inv htρ
      have hn0 : n0 = n1 := (Ty.meas.inj hmeasTy).2
      have hn1 : n1 = n := Ty.dens.inj hden
      rw [hn0, hn1] at hbr
      rw [hn1] at hle htρ
      have hne : ((List.finRange (2 ^ m)).map fun i =>
          let π := padRight h (basisProj m i)
          let p := bornProb π ρ
          let ρi := postMeas π ρ
          (p, Term.subst (Term.subst0 (.dens n ρi))
            (branches.getD i.val (.dens n ρi)))) ≠ [] := by
        simp [List.finRange]
      refine Typing.sum hne ?_ ?_
      · have hmap :
            (((List.finRange (2 ^ m)).map fun i =>
                let π := padRight h (basisProj m i)
                let p := bornProb π ρ
                let ρi := postMeas π ρ
                (p, Term.subst (Term.subst0 (.dens n ρi))
                  (branches.getD i.val (.dens n ρi)))).map Prod.fst) =
              (List.finRange (2 ^ m)).map fun i =>
                bornProb (padRight h (basisProj m i)) ρ := by
          simp [List.map_map]
        rw [hmap, finRange_map_sum]
        exact sum_bornProb h hρ
      · intro p hp
        simp [List.mem_map] at hp
        obtain ⟨i, _, rfl⟩ := hp
        have hi : i.val < branches.length := by
          simp [hlen']
        have hmem : branches[i.val] ∈ branches := List.getElem_mem hi
        have hbr' := hbr branches[i.val] hmem
        have hπ := pad_basisProj_hermitian_idem h i
        have hpost : IsDensity (postMeas (padRight h (basisProj m i)) ρ) :=
          isDensity_postMeas hπ.1 hπ.2 hρ
        have hget :
            branches[i.val]?.getD (.dens n (postMeas (padRight h (basisProj m i)) ρ)) =
              branches[i.val] := by
          simp [List.getElem?_eq_getElem hi]
        rw [hget]
        exact typing_subst_closed hbr' (Typing.densAx (Γ := Γ) hpost)
  | letcaseSum m xs branches _ =>
      obtain ⟨n, hlen, hbr, hsum⟩ := typing_letcase_inv ht
      obtain ⟨hne, hcoeff, hall⟩ := typing_sum_inv hsum
      refine Typing.sum (letcaseSum_ne_nil hne m branches)
        (by rw [letcaseSum_map_fst]; exact hcoeff) ?_
      intro p hp
      obtain ⟨q, hq, rfl⟩ := letcaseSum_mem hp
      exact Typing.letcase hlen hbr (hall q hq)
  | qletDens n ρ body =>
      obtain ⟨Γ1, Γ2, hsplit, htρ, hbody⟩ := typing_qlet_inv ht
      obtain ⟨_, hρ⟩ := typing_dens_inv htρ
      have hne :
          ((combinedDecomposition n ρ).map fun p =>
            (p.1, Term.subst (Term.substMany (p.2.map fun σ => Term.dens 1 σ)) body)) ≠
            [] := by
        simpa using combinedDecomposition_ne_nil n ρ
      refine Typing.sum hne ?_ ?_
      · rw [combinedDecomposition_map_fst]
        exact combinedDecomposition_coeff_sum n hρ
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        have hfacts := qlet_factors_typed (ρ := ρ) hq
        have hsubst :=
          typing_subst_many (Δ := Γ2) (n := n) hfacts.1 hbody hfacts.2
        exact typing_weaken hsplit.right_weakens hsubst
  | appL _ ih =>
      obtain ⟨Γ1, Γ2, B, hsplit, ht1, hr⟩ := typing_app_inv ht
      exact Typing.lolliE hsplit (ih ht1) hr
  | appR _ ih =>
      obtain ⟨Γ1, Γ2, B, hsplit, ht1, hr⟩ := typing_app_inv ht
      exact Typing.lolliE hsplit ht1 (ih hr)
  | unitary _ ih =>
      obtain ⟨n, rfl, hle, hU, ht0⟩ := typing_unitary_inv ht
      exact Typing.unitary hle hU (ih ht0)
  | meas _ ih =>
      obtain ⟨n, rfl, hle, ht0⟩ := typing_meas_inv ht
      exact Typing.meas hle (ih ht0)
  | tensorL _ ih =>
      obtain ⟨Γ1, Γ2, n, m, rfl, hsplit, ht1, hr⟩ := typing_tensor_inv ht
      exact Typing.tensor hsplit (ih ht1) hr
  | tensorR _ ih =>
      obtain ⟨Γ1, Γ2, n, m, rfl, hsplit, ht1, hr⟩ := typing_tensor_inv ht
      exact Typing.tensor hsplit ht1 (ih hr)
  | sumAt pref p suff _ ih =>
      obtain ⟨_, hsum, hall⟩ := typing_sum_inv ht
      refine Typing.sum (sumAt_ne_nil pref p _ suff) ?_ ?_
      · simpa [sumAt_map_fst] using hsum
      · intro q hq
        exact sumAt_typed hall (ih (hall (p, _) (by simp [List.mem_append]))) hq
  | letcaseScrut _ ih =>
      obtain ⟨n, hlen, hbr, hr⟩ := typing_letcase_inv ht
      exact Typing.letcase hlen hbr (ih hr)
  | qletSrc _ ih =>
      obtain ⟨Γ1, Γ2, hsplit, ht1, hbody⟩ := typing_qlet_inv ht
      exact Typing.qlet hsplit (ih ht1) hbody

/-- The matrix `2 |0⟩⟨0| + (-1) |1⟩⟨1|`. -/
noncomputable def subjectReductionCounterMatrix : Op 1 :=
  weightedSum [(2, proj0), (-1, proj1)]

/-- The closed term `2 |0⟩⟨0| + (-1) |1⟩⟨1|`. -/
noncomputable def subjectReductionCounterTerm : Term :=
  .sum [(2, .dens 1 proj0), (-1, .dens 1 proj1)]

lemma subjectReductionCounterTerm_typed :
    Typing Ctx.empty subjectReductionCounterTerm (.dens 1) := by
  refine Typing.sum (by simp) ?_ ?_
  · simp
    norm_num
  · intro p hp
    simp at hp
    rcases hp with hp | hp
    · subst hp
      exact Typing.densAx isDensity_proj0
    · subst hp
      exact Typing.densAx isDensity_proj1

lemma subjectReductionCounterTerm_step :
    Step subjectReductionCounterTerm (.dens 1 subjectReductionCounterMatrix) := by
  simpa [subjectReductionCounterTerm, subjectReductionCounterMatrix] using
    Step.sumDens (n := 1) [(2, proj0), (-1, proj1)]

lemma subjectReductionCounterMatrix_entry :
    subjectReductionCounterMatrix ⟨1, by decide⟩ ⟨1, by decide⟩ = -1 := by
  simp [subjectReductionCounterMatrix, weightedSum, proj0, proj1]

lemma not_posSemidef_subjectReductionCounterMatrix :
    ¬ subjectReductionCounterMatrix.PosSemidef := by
  intro h
  let x : Qubit 1 →₀ ℂ := Finsupp.single ⟨1, by decide⟩ 1
  have hnn := h.2 x
  have hval :
      (x.sum fun i xi => x.sum fun j xj => star xi * subjectReductionCounterMatrix i j * xj) =
        (-1 : ℂ) := by
    simp [x, Finsupp.sum_single_index]
    exact subjectReductionCounterMatrix_entry
  rw [hval] at hnn
  exact (not_le_of_gt (by norm_num : (-1 : ℂ) < 0)) hnn

lemma not_isDensity_subjectReductionCounterMatrix :
    ¬ IsDensity subjectReductionCounterMatrix := by
  intro h
  exact not_posSemidef_subjectReductionCounterMatrix h.2.1

lemma not_typing_subjectReductionCounterReduct {Γ : Ctx} :
    ¬ Typing Γ (.dens 1 subjectReductionCounterMatrix) (.dens 1) := by
  intro h
  exact not_isDensity_subjectReductionCounterMatrix (typing_dens_inv h).2

/-- Theorem 5.1 fails for the unguarded collapse of Table 2. The closed term
`2 |0⟩⟨0| + (-1) |1⟩⟨1|` has type `1`, and it reduces to the matrix
`2 |0⟩⟨0| - |1⟩⟨1|`, which is not positive semidefinite and therefore is
not typed by `ax_ρ`. -/
theorem subject_reduction_counterexample :
    Typing Ctx.empty subjectReductionCounterTerm (.dens 1) ∧
      Step subjectReductionCounterTerm (.dens 1 subjectReductionCounterMatrix) ∧
      ¬ Typing Ctx.empty (.dens 1 subjectReductionCounterMatrix) (.dens 1) :=
  ⟨subjectReductionCounterTerm_typed, subjectReductionCounterTerm_step,
    not_typing_subjectReductionCounterReduct⟩

/-- Theorem 5.1, as stated, does not hold for the calculus of Tables 2 and 3
with the coefficient revision of Section 3.4. -/
theorem not_subject_reduction :
    ¬ ∀ (Γ : Ctx) (t r : Term) (A : Ty),
        Typing Γ t A → Step t r → Typing Γ r A := by
  intro h
  exact not_typing_subjectReductionCounterReduct
    (h Ctx.empty _ _ _ subjectReductionCounterTerm_typed
      subjectReductionCounterTerm_step)

end LambdaRhoCirc


