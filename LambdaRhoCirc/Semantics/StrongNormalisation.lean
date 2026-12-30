module

public import LambdaRhoCirc.Semantics.Reduction
public import LambdaRhoCirc.Semantics.Typing
public import LambdaRhoCirc.Quantum.PauliProp

/-!
# Strong Normalisation (Theorem 5.3)

Girard's reducibility candidates proof of Strong Normalisation for the
extended calculus, following Appendix C.4 of arXiv:2608.29380.

The reduction relation is augmented with the projection rule
`∑ p_i t_i →_ext t_j` (Díaz-Caro and Dowek). Because the proof does not rely
on Subject Reduction, Theorem 5.3 holds as stated for every well-typed term
of the calculus of Tables 2–4, even though Subject Reduction fails for the
unguarded sum collapse.
-/

@[expose] public section

namespace LambdaRhoCirc

/-- Extended one-step reduction: operational steps plus projection from a
linear combination onto any of its summands (Appendix C.4). -/
inductive ExtStep : Term → Term → Prop where
  | step {t r : Term} : Step t r → ExtStep t r
  | sumProj {xs : List (ℝ × Term)} {p : ℝ × Term} :
      p ∈ xs → ExtStep (.sum xs) p.2

/-- Multi-step extended reduction. -/
abbrev ExtSteps := Relation.ReflTransGen ExtStep

/-- Strong normalisation under the extended reduction relation. -/
def SN (t : Term) : Prop :=
  Acc (fun r t => ExtStep t r) t

/-- Strong normalisation under the operational reduction relation `Step`. -/
def SNStep (t : Term) : Prop :=
  Acc (fun r t => Step t r) t

/-- Strong normalisation under `ExtStep` implies strong normalisation under
`Step`. -/
lemma sn_imp_snStep {t : Term} (h : SN t) : SNStep t := by
  induction h with
  | intro x _ ih =>
      exact Acc.intro x fun y hy => ih y (ExtStep.step hy)

/-! ## Normal forms and basic `SN` properties -/

lemma not_extStep_var (i : Nat) {u : Term} (h : ExtStep (.var i) u) : False := by
  cases h with
  | step hs => cases hs

lemma not_extStep_dens (n : Nat) (ρ : Op n) {u : Term}
    (h : ExtStep (.dens n ρ) u) : False := by
  cases h with
  | step hs => cases hs

lemma not_extStep_lam (A B : Ty) (body : Term) {u : Term}
    (h : ExtStep (.lam A B body) u) : False := by
  cases h with
  | step hs => cases hs

lemma sn_var (i : Nat) : SN (.var i) :=
  Acc.intro _ fun _ h => (not_extStep_var i h).elim

lemma sn_dens (n : Nat) (ρ : Op n) : SN (.dens n ρ) :=
  Acc.intro _ fun _ h => (not_extStep_dens n ρ h).elim

lemma sn_lam (A B : Ty) (body : Term) : SN (.lam A B body) :=
  Acc.intro _ fun _ h => (not_extStep_lam A B body h).elim

lemma sn_step {t r : Term} (h : SN t) (hs : ExtStep t r) : SN r :=
  h.inv hs

lemma sn_steps {t r : Term} (h : SN t) (hs : ExtSteps t r) : SN r := by
  induction hs with
  | refl => exact h
  | tail _ hstep ih => exact sn_step ih hstep

lemma extSteps_dens_inv {n : Nat} {ρ : Op n} {u : Term}
    (h : ExtSteps (.dens n ρ) u) : u = .dens n ρ := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨_, hstep, _⟩
  · rfl
  · exact (not_extStep_dens n ρ hstep).elim

lemma extSteps_lam_inv {A B : Ty} {body u : Term}
    (h : ExtSteps (.lam A B body) u) : u = .lam A B body := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨_, hstep, _⟩
  · rfl
  · exact (not_extStep_lam A B body hstep).elim

/-! ## Reducibility candidates `SN(A)` -/

/-- The reducibility set `SN(A)` of Appendix C.4. -/
def Red : Ty → Term → Prop
  | .dens _, t => SN t
  | .meas _ _, t => SN t
  | .lolli A B, t =>
      SN t ∧
        ∀ A' B' u, ExtSteps t (.lam A' B' u) →
          ∀ v, Red A v → Red B (Term.subst (Term.subst0 v) u)

lemma red_sn {A : Ty} {t : Term} (h : Red A t) : SN t := by
  cases A with
  | dens _ => exact h
  | meas _ _ => exact h
  | lolli _ _ => exact h.1

lemma red_step {A : Ty} {t r : Term} (h : Red A t) (hs : ExtStep t r) : Red A r := by
  cases A with
  | dens _ => exact sn_step h hs
  | meas _ _ => exact sn_step h hs
  | lolli A B =>
      refine ⟨sn_step h.1 hs, fun A' B' u hsteps v hv => ?_⟩
      exact h.2 A' B' u (Relation.ReflTransGen.head hs hsteps) v hv

lemma red_steps {A : Ty} {t r : Term} (h : Red A t) (hs : ExtSteps t r) : Red A r := by
  induction hs with
  | refl => exact h
  | tail _ hstep ih => exact red_step ih hstep

lemma red_var (A : Ty) (i : Nat) : Red A (.var i) := by
  cases A with
  | dens _ => exact sn_var i
  | meas _ _ => exact sn_var i
  | lolli A B =>
      refine ⟨sn_var i, fun A' B' u hsteps _ _ => ?_⟩
      rcases Relation.ReflTransGen.cases_head hsteps with heq | ⟨_, hstep, _⟩
      · simp at heq
      · exact (not_extStep_var i hstep).elim

lemma red_dens (n m : Nat) (ρ : Op m) : Red (.dens n) (.dens m ρ) :=
  sn_dens m ρ

/-! ## Neutral terms and CR3 (Lemma C.3) -/

/-- Neutral terms: neither a λ-abstraction nor a linear combination
(Definition C.1). -/
def Neutral : Term → Prop
  | .lam _ _ _ => False
  | .sum _ => False
  | _ => True

lemma extStep_of_neutral {t u : Term} (hn : Neutral t) (h : ExtStep t u) : Step t u := by
  cases h with
  | step hs => exact hs
  | sumProj _ => exact hn.elim

lemma neutral_ne_lam {t : Term} (hn : Neutral t) (A B : Ty) (u : Term) :
    t ≠ .lam A B u := by
  intro heq
  subst heq
  exact hn

/-- Lemma C.3 (CR3): forward closure for neutral terms. -/
lemma cr3 {A : Ty} {t : Term} (hn : Neutral t)
    (h : ∀ u, Step t u → Red A u) : Red A t := by
  have hsn : SN t :=
    Acc.intro t fun u hu => red_sn (h u (extStep_of_neutral hn hu))
  cases A with
  | dens _ => exact hsn
  | meas _ _ => exact hsn
  | lolli B C =>
      refine ⟨hsn, fun A' B' u hsteps v hv => ?_⟩
      cases hsteps using Relation.ReflTransGen.head_induction_on with
      | refl => exact (neutral_ne_lam hn A' B' u rfl).elim
      | head hstep hrest _ =>
          exact (h _ (extStep_of_neutral hn hstep)).2 A' B' u hrest v hv

/-! ## Closure under sums (Lemmas C.2 and C.4) -/

/-- Auxiliary well-founded step on lists of terms: either step one element
under `ExtStep`, or drop one element (decreasing the list length). -/
inductive ListStep : List Term → List Term → Prop where
  | stepAt (pref : List Term) {t t' : Term} (suff : List Term) :
      ExtStep t t' → ListStep (pref ++ t :: suff) (pref ++ t' :: suff)
  | dropAt (pref : List Term) (t : Term) (suff : List Term) :
      ListStep (pref ++ t :: suff) (pref ++ suff)

lemma listStep_nil {bs : List Term} (h : ListStep [] bs) : False := by
  generalize heq : ([] : List Term) = l at h
  cases h with
  | stepAt pref suff _ => cases pref <;> simp at heq
  | dropAt pref t suff => cases pref <;> simp at heq

lemma listStep_cons_inv {a : Term} {as bs : List Term}
    (h : ListStep (a :: as) bs) :
    (∃ a', ExtStep a a' ∧ bs = a' :: as) ∨
      bs = as ∨
      (∃ as', ListStep as as' ∧ bs = a :: as') := by
  generalize heq : a :: as = l at h
  cases h with
  | stepAt pref suff hstep =>
      cases pref with
      | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact Or.inl ⟨_, hstep, rfl⟩
      | cons p pref' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact Or.inr (Or.inr ⟨pref' ++ _ :: suff, ListStep.stepAt pref' suff hstep, rfl⟩)
  | dropAt pref t suff =>
      cases pref with
      | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact Or.inr (Or.inl rfl)
      | cons p pref' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact Or.inr (Or.inr ⟨pref' ++ suff, ListStep.dropAt pref' t suff, rfl⟩)

lemma acc_listStep_cons {a : Term} (ha : SN a) :
    ∀ {as : List Term}, Acc (fun y x => ListStep x y) as →
      Acc (fun y x => ListStep x y) (a :: as) := by
  induction ha with
  | intro a _ iha =>
      intro as has
      induction has with
      | intro as hrec ihas =>
          refine Acc.intro (a :: as) fun bs hbs => ?_
          rcases listStep_cons_inv hbs with ⟨a', ha', rfl⟩ | rfl | ⟨as', has', rfl⟩
          · exact iha a' ha' (Acc.intro _ hrec)
          · exact Acc.intro _ hrec
          · exact ihas as' has'

lemma acc_listStep : ∀ ts : List Term, (∀ t ∈ ts, SN t) →
    Acc (fun y x => ListStep x y) ts
  | [], _ => Acc.intro [] fun _ h => (listStep_nil h).elim
  | a :: as, h =>
      acc_listStep_cons (h a (by simp))
        (acc_listStep as fun t ht => h t (by simp [ht]))

/-- Lemma C.2: `SN` is closed under linear combinations. -/
lemma sn_sum {xs : List (ℝ × Term)} (h : ∀ p ∈ xs, SN p.2) : SN (.sum xs) := by
  have hacc : Acc (fun y x => ListStep x y) (xs.map Prod.snd) :=
    acc_listStep (xs.map Prod.snd) fun t ht => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
      exact h p hp
  generalize hts : xs.map Prod.snd = ts at hacc
  induction hacc generalizing xs with
  | intro ts _ ih =>
      refine Acc.intro (Term.sum xs) fun u hu => ?_
      cases hu with
      | sumProj hp => exact h _ hp
      | step hstep =>
          generalize hc : Term.sum xs = c at hstep
          cases hstep with
          | sumDens ys => exact sn_dens _ _
          | sumSame p _ ps =>
              injection hc with hxs
              rw [hxs] at h
              exact h (p, _) (by simp)
          | sumMerge pref mid suff p q t =>
              injection hc with hxs
              subst hxs
              have hlist : ListStep ((pref ++ (p, t) :: mid ++ (q, t) :: suff).map Prod.snd)
                  ((pref ++ (p + q, t) :: mid ++ suff).map Prod.snd) := by
                have h1 : (pref ++ (p, t) :: mid ++ (q, t) :: suff).map Prod.snd =
                    (pref.map Prod.snd ++ t :: mid.map Prod.snd) ++ t :: suff.map Prod.snd := by
                  simp [List.append_assoc]
                have h2 : (pref ++ (p + q, t) :: mid ++ suff).map Prod.snd =
                    (pref.map Prod.snd ++ t :: mid.map Prod.snd) ++ suff.map Prod.snd := by
                  simp [List.append_assoc]
                rw [h1, h2]
                exact ListStep.dropAt _ t _
              rw [hts] at hlist
              refine ih _ hlist ?_ rfl
              intro r hr
              simp only [List.append_assoc, List.mem_append, List.mem_cons] at hr
              rcases hr with hr | (rfl | hr) | hr
              · exact h r (by simp [hr])
              · exact h (p, t) (by simp)
              · exact h r (by simp [hr])
              · exact h r (by simp [hr])
          | sumAt pref p suff hs =>
              rename_i t t'
              injection hc with hxs
              subst hxs
              have hlist : ListStep ((pref ++ (p, t) :: suff).map Prod.snd)
                  ((pref ++ (p, t') :: suff).map Prod.snd) := by
                simp only [List.map_append, List.map_cons]
                exact ListStep.stepAt (pref.map Prod.snd) (suff.map Prod.snd) (ExtStep.step hs)
              rw [hts] at hlist
              refine ih _ hlist ?_ rfl
              intro r hr
              simp only [List.mem_append, List.mem_cons] at hr
              rcases hr with hr | rfl | hr
              · exact h r (by simp [hr])
              · exact sn_step (h (p, t) (by simp)) (ExtStep.step hs)
              · exact h r (by simp [hr])
          | _ => simp at hc

lemma sum_steps_lam {B C A' B' : Ty} {u s : Term}
    (hs : ExtSteps s (.lam A' B' u)) :
    ∀ xs : List (ℝ × Term), s = .sum xs →
      (∀ p ∈ xs, Red (.lolli B C) p.2) →
      ∀ v, Red B v → Red C (Term.subst (Term.subst0 v) u) := by
  induction hs using Relation.ReflTransGen.head_induction_on with
  | refl =>
      intro xs heq
      simp at heq
  | head hstep hrest ih =>
      intro xs heq hxs v hv
      subst heq
      cases hstep with
      | sumProj hp =>
          exact (hxs _ hp).2 A' B' u hrest v hv
      | step h =>
          generalize hc : Term.sum xs = c at h
          cases h with
          | sumDens ys =>
              have := extSteps_dens_inv hrest
              simp at this
          | sumSame p _ ps =>
              injection hc with hx
              rw [hx] at hxs
              exact (hxs (p, _) (by simp)).2 A' B' u hrest v hv
          | sumMerge pref mid suff p q t =>
              injection hc with hx
              subst hx
              refine ih _ rfl ?_ v hv
              intro r hr
              simp only [List.append_assoc, List.mem_append, List.mem_cons] at hr
              rcases hr with hr | (rfl | hr) | hr
              · exact hxs r (by simp [hr])
              · exact hxs (p, t) (by simp)
              · exact hxs r (by simp [hr])
              · exact hxs r (by simp [hr])
          | sumAt pref p suff hs =>
              rename_i t t'
              injection hc with hx
              subst hx
              refine ih _ rfl ?_ v hv
              intro r hr
              simp only [List.mem_append, List.mem_cons] at hr
              rcases hr with hr | rfl | hr
              · exact hxs r (by simp [hr])
              · exact red_step (hxs (p, t) (by simp)) (ExtStep.step hs)
              · exact hxs r (by simp [hr])
          | _ => simp at hc

/-- Lemma C.4: `SN(A)` is closed under linear combinations. -/
lemma red_sum {A : Ty} {xs : List (ℝ × Term)}
    (h : ∀ p ∈ xs, Red A p.2) : Red A (.sum xs) := by
  have hsn : SN (.sum xs) := sn_sum fun p hp => red_sn (h p hp)
  cases A with
  | dens _ => exact hsn
  | meas _ _ => exact hsn
  | lolli B C =>
      refine ⟨hsn, fun A' B' u hsteps v hv => ?_⟩
      exact sum_steps_lam hsteps xs rfl h v hv

/-! ## Per-construct closure lemmas (Lemmas C.5–C.10) -/

/-- Lemma C.5: closure under λ-abstraction. -/
lemma red_lam {A B : Ty} {body : Term}
    (h : ∀ v, Red A v → Red B (Term.subst (Term.subst0 v) body)) :
    Red (.lolli A B) (.lam A B body) := by
  refine ⟨sn_lam A B body, fun A' B' u hsteps v hv => ?_⟩
  have heq := extSteps_lam_inv hsteps
  injection heq with _ _ hu
  subst hu
  exact h v hv

/-- Lemma C.6: closure under application. -/
lemma red_app {A B : Ty} {t s : Term}
    (ht : Red (.lolli A B) t) (hs : Red A s) : Red B (.app t s) := by
  have htsn : SN t := red_sn ht
  induction htsn generalizing s with
  | intro t _ iht =>
      have hssn : SN s := red_sn hs
      induction hssn with
      | intro s _ ihs =>
          refine cr3 (t := .app t s) trivial fun u hu => ?_
          generalize hc : Term.app t s = c at hu
          cases hu with
          | beta A0 B0 body arg =>
              injection hc with h1 h2
              subst h1; subst h2
              exact ht.2 A0 B0 body Relation.ReflTransGen.refl s hs
          | sumApp xs arg =>
              injection hc with h1 h2
              subst h1; subst h2
              refine red_sum fun p hp => ?_
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
              have hproj : ExtStep (.sum xs) q.2 := ExtStep.sumProj hq
              exact iht q.2 hproj (red_step ht hproj) hs
          | appL hstep =>
              rename_i t1 t1' arg
              injection hc with h1 h2
              subst h1; subst h2
              exact iht t1' (ExtStep.step hstep) (red_step ht (ExtStep.step hstep)) hs
          | appR hstep =>
              rename_i fn r1 r1'
              injection hc with h1 h2
              subst h1; subst h2
              exact ihs r1' (ExtStep.step hstep) (red_step hs (ExtStep.step hstep))
          | _ => simp at hc

/-- Lemma C.7 (unitary): closure under unitary application. -/
lemma red_unitary {m n : Nat} {U : Op m} {t : Term}
    (ht : Red (.dens n) t) : Red (.dens n) (.unitary m U t) := by
  have hsn : SN t := red_sn ht
  induction hsn with
  | intro t _ ih =>
      refine cr3 (t := .unitary m U t) trivial fun u hu => ?_
      generalize hc : Term.unitary m U t = c at hu
      cases hu with
      | unitaryDens _ _ _ => exact sn_dens _ _
      | unitary hstep =>
          rename_i m' U' t1 t1'
          injection hc with hm hU h1
          subst hm; cases hU; subst h1
          exact ih t1' (ExtStep.step hstep) (red_step ht (ExtStep.step hstep))
      | _ => simp at hc

/-- Lemma C.7 (measurement): closure under measurement. -/
lemma red_meas {m n : Nat} {t : Term}
    (ht : Red (.dens n) t) : Red (.meas m n) (.meas m t) := by
  have hsn : SN t := red_sn ht
  induction hsn with
  | intro t _ ih =>
      refine cr3 (t := .meas m t) trivial fun u hu => ?_
      generalize hc : Term.meas m t = c at hu
      cases hu with
      | meas hstep =>
          rename_i m' t1 t1'
          injection hc with hm h1
          subst hm; subst h1
          exact ih t1' (ExtStep.step hstep) (red_step ht (ExtStep.step hstep))
      | _ => simp at hc

/-- Lemma C.8: closure under tensor product. -/
lemma red_tensor {n m : Nat} {t s : Term}
    (ht : Red (.dens n) t) (hs : Red (.dens m) s) :
    Red (.dens (n + m)) (.tensor t s) := by
  have htsn : SN t := red_sn ht
  induction htsn generalizing s with
  | intro t _ iht =>
      have hssn : SN s := red_sn hs
      induction hssn with
      | intro s _ ihs =>
          refine cr3 (t := .tensor t s) trivial fun u hu => ?_
          generalize hc : Term.tensor t s = c at hu
          cases hu with
          | tensorDens _ _ => exact sn_dens _ _
          | tensorL hstep =>
              rename_i t1 t1' r1
              injection hc with h1 h2
              subst h1; subst h2
              exact iht t1' (ExtStep.step hstep) (red_step ht (ExtStep.step hstep)) hs
          | tensorR hstep =>
              rename_i t1 r1 r1'
              injection hc with h1 h2
              subst h1; subst h2
              exact ihs r1' (ExtStep.step hstep) (red_step hs (ExtStep.step hstep))
          | _ => simp at hc

/-- Lemma C.9: closure under `letcase^∘`. -/
lemma red_letcase {m n : Nat} {A : Ty} {r : Term} {branches : List Term}
    (hr : Red (.meas m n) r)
    (hbr : ∀ b ∈ branches, ∀ k (ρ : Op k),
      Red A (Term.subst (Term.subst0 (.dens k ρ)) b)) :
    Red A (.letcase m r branches) := by
  have hsn : SN r := red_sn hr
  induction hsn with
  | intro r _ ih =>
      refine cr3 (t := .letcase m r branches) trivial fun u hu => ?_
      generalize hc : Term.letcase m r branches = c at hu
      cases hu with
      | letcaseMeas m' k hle ρ bs hlen =>
          injection hc with hm h1 h2
          subst hm; subst h1; subst h2
          refine red_sum fun p hp => ?_
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
          have hi : i.val < branches.length := by omega
          have hget : branches.getD i.val (.dens k (postMeas (padRight hle (basisProj m i)) ρ)) =
              branches[i.val] := by
            simp [List.getD, List.getElem?_eq_getElem hi]
          dsimp only
          rw [hget]
          exact hbr branches[i.val] (List.getElem_mem hi) k _
      | letcaseSum m' xs bs _ =>
          injection hc with hm h1 h2
          subst hm; subst h1; subst h2
          refine red_sum fun p hp => ?_
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          have hproj : ExtStep (.sum xs) q.2 := ExtStep.sumProj hq
          exact ih q.2 hproj (red_step hr hproj)
      | letcaseScrut hstep =>
          rename_i m' r1 r1' bs
          injection hc with hm h1 h2
          subst hm; subst h1; subst h2
          exact ih r1' (ExtStep.step hstep) (red_step hr (ExtStep.step hstep))
      | _ => simp at hc

/-- Lemma C.10: closure under quantum `let`. -/
lemma red_qlet {n : Nat} {A : Ty} {t body : Term}
    (ht : Red (.dens n) t)
    (hbody : ∀ fs : List (Op 1), fs.length = n →
      Red A (Term.subst (Term.substMany (fs.map fun σ => .dens 1 σ)) body)) :
    Red A (.qlet n t body) := by
  have hsn : SN t := red_sn ht
  induction hsn with
  | intro t _ ih =>
      refine cr3 (t := .qlet n t body) trivial fun u hu => ?_
      generalize hc : Term.qlet n t body = c at hu
      cases hu with
      | qletDens n' ρ body' =>
          injection hc with hn h1 h2
          subst hn; subst h1; subst h2
          refine red_sum fun p hp => ?_
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          exact hbody q.2 (combinedDecomposition_factors_length hq)
      | qletSrc hstep =>
          rename_i n' t1 t1' body'
          injection hc with hn h1 h2
          subst hn; subst h1; subst h2
          exact ih t1' (ExtStep.step hstep) (red_step ht (ExtStep.step hstep))
      | _ => simp at hc

/-! ## Substitution composition identities -/

private lemma liftRen_id : Term.liftRen id = id := by
  funext i; cases i <;> rfl

private lemma liftRenN_id : ∀ n, Term.liftRenN n id = id
  | 0 => rfl
  | n + 1 => by simp only [Term.liftRenN, liftRenN_id n, liftRen_id]

mutual
  private lemma rename_id : ∀ t : Term, Term.rename id t = t
    | .var _ => rfl
    | .lam _ _ body => by simp only [Term.rename, liftRen_id, rename_id body]
    | .app fn arg => by simp only [Term.rename, rename_id fn, rename_id arg]
    | .dens _ _ => rfl
    | .unitary _ _ t => by simp only [Term.rename, rename_id t]
    | .meas _ t => by simp only [Term.rename, rename_id t]
    | .tensor t r => by simp only [Term.rename, rename_id t, rename_id r]
    | .sum xs => by simp only [Term.rename, renameSum_id xs]
    | .letcase _ scrut bs => by
        simp only [Term.rename, liftRen_id, rename_id scrut, renameList_id bs]
    | .qlet n src body => by
        simp only [Term.rename, liftRenN_id n, rename_id src, rename_id body]

  private lemma renameList_id : ∀ ts : List Term, Term.renameList id ts = ts
    | [] => rfl
    | t :: ts => by simp only [Term.renameList, rename_id t, renameList_id ts]

  private lemma renameSum_id :
      ∀ xs : List (ℝ × Term), Term.renameSum id xs = xs
    | [] => rfl
    | p :: ps => by simp only [Term.renameSum, rename_id p.2, renameSum_id ps]
end

private lemma liftSubst_var : Term.liftSubst Term.var = Term.var := by
  funext i; cases i <;> rfl

private lemma liftSubstN_var : ∀ n, Term.liftSubstN n Term.var = Term.var
  | 0 => rfl
  | n + 1 => by simp only [Term.liftSubstN, liftSubstN_var n, liftSubst_var]

mutual
  lemma subst_var : ∀ t : Term, Term.subst Term.var t = t
    | .var _ => rfl
    | .lam _ _ body => by simp only [Term.subst, liftSubst_var, subst_var body]
    | .app fn arg => by simp only [Term.subst, subst_var fn, subst_var arg]
    | .dens _ _ => rfl
    | .unitary _ _ t => by simp only [Term.subst, subst_var t]
    | .meas _ t => by simp only [Term.subst, subst_var t]
    | .tensor t r => by simp only [Term.subst, subst_var t, subst_var r]
    | .sum xs => by simp only [Term.subst, substSum_var xs]
    | .letcase _ scrut bs => by
        simp only [Term.subst, liftSubst_var, subst_var scrut, substList_var bs]
    | .qlet n src body => by
        simp only [Term.subst, liftSubstN_var n, subst_var src, subst_var body]

  private lemma substList_var : ∀ ts : List Term, Term.substList Term.var ts = ts
    | [] => rfl
    | t :: ts => by simp only [Term.substList, subst_var t, substList_var ts]

  private lemma substSum_var :
      ∀ xs : List (ℝ × Term), Term.substSum Term.var xs = xs
    | [] => rfl
    | p :: ps => by simp only [Term.substSum, subst_var p.2, substSum_var ps]
end

private lemma liftRen_comp (ρ1 ρ2 : Nat → Nat) :
    (fun i => Term.liftRen ρ1 (Term.liftRen ρ2 i)) = Term.liftRen (fun i => ρ1 (ρ2 i)) := by
  funext i; cases i <;> rfl

private lemma liftRenN_comp : ∀ n (ρ1 ρ2 : Nat → Nat),
    (fun i => Term.liftRenN n ρ1 (Term.liftRenN n ρ2 i)) =
      Term.liftRenN n (fun i => ρ1 (ρ2 i))
  | 0, _, _ => rfl
  | n + 1, ρ1, ρ2 => by
      simp only [Term.liftRenN]
      rw [liftRen_comp, liftRenN_comp n ρ1 ρ2]

mutual
  private lemma rename_rename (ρ1 ρ2 : Nat → Nat) : ∀ t : Term,
      Term.rename ρ1 (Term.rename ρ2 t) = Term.rename (fun i => ρ1 (ρ2 i)) t
    | .var _ => rfl
    | .lam _ _ body => by
        simp only [Term.rename]
        rw [rename_rename (Term.liftRen ρ1) (Term.liftRen ρ2) body, liftRen_comp]
    | .app fn arg => by
        simp only [Term.rename, rename_rename ρ1 ρ2 fn, rename_rename ρ1 ρ2 arg]
    | .dens _ _ => rfl
    | .unitary _ _ t => by simp only [Term.rename, rename_rename ρ1 ρ2 t]
    | .meas _ t => by simp only [Term.rename, rename_rename ρ1 ρ2 t]
    | .tensor t r => by
        simp only [Term.rename, rename_rename ρ1 ρ2 t, rename_rename ρ1 ρ2 r]
    | .sum xs => by simp only [Term.rename, renameSum_rename ρ1 ρ2 xs]
    | .letcase _ scrut bs => by
        simp only [Term.rename, rename_rename ρ1 ρ2 scrut]
        rw [renameList_rename (Term.liftRen ρ1) (Term.liftRen ρ2) bs, liftRen_comp]
    | .qlet n src body => by
        simp only [Term.rename, rename_rename ρ1 ρ2 src]
        rw [rename_rename (Term.liftRenN n ρ1) (Term.liftRenN n ρ2) body, liftRenN_comp]

  private lemma renameList_rename (ρ1 ρ2 : Nat → Nat) : ∀ ts : List Term,
      Term.renameList ρ1 (Term.renameList ρ2 ts) =
        Term.renameList (fun i => ρ1 (ρ2 i)) ts
    | [] => rfl
    | t :: ts => by
        simp only [Term.renameList, rename_rename ρ1 ρ2 t, renameList_rename ρ1 ρ2 ts]

  private lemma renameSum_rename (ρ1 ρ2 : Nat → Nat) : ∀ xs : List (ℝ × Term),
      Term.renameSum ρ1 (Term.renameSum ρ2 xs) =
        Term.renameSum (fun i => ρ1 (ρ2 i)) xs
    | [] => rfl
    | p :: ps => by
        simp only [Term.renameSum, rename_rename ρ1 ρ2 p.2, renameSum_rename ρ1 ρ2 ps]
end

private lemma liftSubst_comp_liftRen (σ : Nat → Term) (ρ : Nat → Nat) :
    (fun i => Term.liftSubst σ (Term.liftRen ρ i)) =
      Term.liftSubst (fun i => σ (ρ i)) := by
  funext i; cases i <;> rfl

private lemma liftSubstN_comp_liftRenN : ∀ n (σ : Nat → Term) (ρ : Nat → Nat),
    (fun i => Term.liftSubstN n σ (Term.liftRenN n ρ i)) =
      Term.liftSubstN n (fun i => σ (ρ i))
  | 0, _, _ => rfl
  | n + 1, σ, ρ => by
      simp only [Term.liftSubstN, Term.liftRenN]
      rw [liftSubst_comp_liftRen, liftSubstN_comp_liftRenN n σ ρ]

mutual
  private lemma subst_rename (σ : Nat → Term) (ρ : Nat → Nat) : ∀ t : Term,
      Term.subst σ (Term.rename ρ t) = Term.subst (fun i => σ (ρ i)) t
    | .var _ => rfl
    | .lam _ _ body => by
        simp only [Term.rename, Term.subst]
        rw [subst_rename (Term.liftSubst σ) (Term.liftRen ρ) body, liftSubst_comp_liftRen]
    | .app fn arg => by
        simp only [Term.rename, Term.subst, subst_rename σ ρ fn, subst_rename σ ρ arg]
    | .dens _ _ => rfl
    | .unitary _ _ t => by simp only [Term.rename, Term.subst, subst_rename σ ρ t]
    | .meas _ t => by simp only [Term.rename, Term.subst, subst_rename σ ρ t]
    | .tensor t r => by
        simp only [Term.rename, Term.subst, subst_rename σ ρ t, subst_rename σ ρ r]
    | .sum xs => by simp only [Term.rename, Term.subst, substSum_rename σ ρ xs]
    | .letcase _ scrut bs => by
        simp only [Term.rename, Term.subst, subst_rename σ ρ scrut]
        rw [substList_rename (Term.liftSubst σ) (Term.liftRen ρ) bs, liftSubst_comp_liftRen]
    | .qlet n src body => by
        simp only [Term.rename, Term.subst, subst_rename σ ρ src]
        rw [subst_rename (Term.liftSubstN n σ) (Term.liftRenN n ρ) body,
          liftSubstN_comp_liftRenN]

  private lemma substList_rename (σ : Nat → Term) (ρ : Nat → Nat) : ∀ ts : List Term,
      Term.substList σ (Term.renameList ρ ts) =
        Term.substList (fun i => σ (ρ i)) ts
    | [] => rfl
    | t :: ts => by
        simp only [Term.renameList, Term.substList, subst_rename σ ρ t,
          substList_rename σ ρ ts]

  private lemma substSum_rename (σ : Nat → Term) (ρ : Nat → Nat) :
      ∀ xs : List (ℝ × Term),
        Term.substSum σ (Term.renameSum ρ xs) =
          Term.substSum (fun i => σ (ρ i)) xs
    | [] => rfl
    | p :: ps => by
        simp only [Term.renameSum, Term.substSum, subst_rename σ ρ p.2,
          substSum_rename σ ρ ps]
end

private lemma liftRen_comp_liftSubst (ρ : Nat → Nat) (σ : Nat → Term) :
    (fun i => Term.rename (Term.liftRen ρ) (Term.liftSubst σ i)) =
      Term.liftSubst (fun i => Term.rename ρ (σ i)) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
      simp only [Term.liftSubst, Term.lift, rename_rename]
      rfl

private lemma liftRenN_comp_liftSubstN : ∀ n (ρ : Nat → Nat) (σ : Nat → Term),
    (fun i => Term.rename (Term.liftRenN n ρ) (Term.liftSubstN n σ i)) =
      Term.liftSubstN n (fun i => Term.rename ρ (σ i))
  | 0, _, _ => rfl
  | n + 1, ρ, σ => by
      simp only [Term.liftRenN, Term.liftSubstN]
      rw [liftRen_comp_liftSubst, liftRenN_comp_liftSubstN n ρ σ]

mutual
  private lemma rename_subst (ρ : Nat → Nat) (σ : Nat → Term) : ∀ t : Term,
      Term.rename ρ (Term.subst σ t) = Term.subst (fun i => Term.rename ρ (σ i)) t
    | .var _ => rfl
    | .lam _ _ body => by
        simp only [Term.subst, Term.rename]
        rw [rename_subst (Term.liftRen ρ) (Term.liftSubst σ) body, liftRen_comp_liftSubst]
    | .app fn arg => by
        simp only [Term.subst, Term.rename, rename_subst ρ σ fn, rename_subst ρ σ arg]
    | .dens _ _ => rfl
    | .unitary _ _ t => by simp only [Term.subst, Term.rename, rename_subst ρ σ t]
    | .meas _ t => by simp only [Term.subst, Term.rename, rename_subst ρ σ t]
    | .tensor t r => by
        simp only [Term.subst, Term.rename, rename_subst ρ σ t, rename_subst ρ σ r]
    | .sum xs => by simp only [Term.subst, Term.rename, renameSum_subst ρ σ xs]
    | .letcase _ scrut bs => by
        simp only [Term.subst, Term.rename, rename_subst ρ σ scrut]
        rw [renameList_subst (Term.liftRen ρ) (Term.liftSubst σ) bs, liftRen_comp_liftSubst]
    | .qlet n src body => by
        simp only [Term.subst, Term.rename, rename_subst ρ σ src]
        rw [rename_subst (Term.liftRenN n ρ) (Term.liftSubstN n σ) body,
          liftRenN_comp_liftSubstN]

  private lemma renameList_subst (ρ : Nat → Nat) (σ : Nat → Term) : ∀ ts : List Term,
      Term.renameList ρ (Term.substList σ ts) =
        Term.substList (fun i => Term.rename ρ (σ i)) ts
    | [] => rfl
    | t :: ts => by
        simp only [Term.substList, Term.renameList, rename_subst ρ σ t,
          renameList_subst ρ σ ts]

  private lemma renameSum_subst (ρ : Nat → Nat) (σ : Nat → Term) :
      ∀ xs : List (ℝ × Term),
        Term.renameSum ρ (Term.substSum σ xs) =
          Term.substSum (fun i => Term.rename ρ (σ i)) xs
    | [] => rfl
    | p :: ps => by
        simp only [Term.substSum, Term.renameSum, rename_subst ρ σ p.2,
          renameSum_subst ρ σ ps]
end

private lemma liftSubst_comp (σ1 σ2 : Nat → Term) :
    (fun i => Term.subst (Term.liftSubst σ1) (Term.liftSubst σ2 i)) =
      Term.liftSubst (fun i => Term.subst σ1 (σ2 i)) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
      simp only [Term.liftSubst, Term.lift]
      rw [subst_rename, rename_subst]
      rfl

private lemma liftSubstN_comp : ∀ n (σ1 σ2 : Nat → Term),
    (fun i => Term.subst (Term.liftSubstN n σ1) (Term.liftSubstN n σ2 i)) =
      Term.liftSubstN n (fun i => Term.subst σ1 (σ2 i))
  | 0, _, _ => rfl
  | n + 1, σ1, σ2 => by
      simp only [Term.liftSubstN]
      rw [liftSubst_comp, liftSubstN_comp n σ1 σ2]

mutual
  lemma subst_subst (σ1 σ2 : Nat → Term) : ∀ t : Term,
      Term.subst σ1 (Term.subst σ2 t) = Term.subst (fun i => Term.subst σ1 (σ2 i)) t
    | .var _ => rfl
    | .lam _ _ body => by
        simp only [Term.subst]
        rw [subst_subst (Term.liftSubst σ1) (Term.liftSubst σ2) body, liftSubst_comp]
    | .app fn arg => by
        simp only [Term.subst, subst_subst σ1 σ2 fn, subst_subst σ1 σ2 arg]
    | .dens _ _ => rfl
    | .unitary _ _ t => by simp only [Term.subst, subst_subst σ1 σ2 t]
    | .meas _ t => by simp only [Term.subst, subst_subst σ1 σ2 t]
    | .tensor t r => by
        simp only [Term.subst, subst_subst σ1 σ2 t, subst_subst σ1 σ2 r]
    | .sum xs => by simp only [Term.subst, substSum_subst σ1 σ2 xs]
    | .letcase _ scrut bs => by
        simp only [Term.subst, subst_subst σ1 σ2 scrut]
        rw [substList_subst (Term.liftSubst σ1) (Term.liftSubst σ2) bs, liftSubst_comp]
    | .qlet n src body => by
        simp only [Term.subst, subst_subst σ1 σ2 src]
        rw [subst_subst (Term.liftSubstN n σ1) (Term.liftSubstN n σ2) body, liftSubstN_comp]

  private lemma substList_subst (σ1 σ2 : Nat → Term) : ∀ ts : List Term,
      Term.substList σ1 (Term.substList σ2 ts) =
        Term.substList (fun i => Term.subst σ1 (σ2 i)) ts
    | [] => rfl
    | t :: ts => by
        simp only [Term.substList, subst_subst σ1 σ2 t, substList_subst σ1 σ2 ts]

  private lemma substSum_subst (σ1 σ2 : Nat → Term) : ∀ xs : List (ℝ × Term),
      Term.substSum σ1 (Term.substSum σ2 xs) =
        Term.substSum (fun i => Term.subst σ1 (σ2 i)) xs
    | [] => rfl
    | p :: ps => by
        simp only [Term.substSum, subst_subst σ1 σ2 p.2, substSum_subst σ1 σ2 ps]
end

private lemma substList_eq_map (σ : Nat → Term) : ∀ ts : List Term,
    Term.substList σ ts = ts.map (Term.subst σ)
  | [] => rfl
  | t :: ts => by simp only [Term.substList, List.map_cons, substList_eq_map σ ts]

private lemma substSum_eq_map (σ : Nat → Term) : ∀ xs : List (ℝ × Term),
    Term.substSum σ xs = xs.map (fun p => (p.1, Term.subst σ p.2))
  | [] => rfl
  | p :: ps => by simp only [Term.substSum, List.map_cons, substSum_eq_map σ ps]

/-- Extend a substitution by a single term at index `0`. -/
def consSubst (v : Term) (σ : Nat → Term) : Nat → Term
  | 0 => v
  | i + 1 => σ i

lemma subst_subst0_liftSubst (v : Term) (σ : Nat → Term) (t : Term) :
    Term.subst (Term.subst0 v) (Term.subst (Term.liftSubst σ) t) =
      Term.subst (consSubst v σ) t := by
  rw [subst_subst]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
      simp only [Term.liftSubst, Term.lift, consSubst]
      rw [subst_rename]
      exact subst_var (σ i)

/-- Extend a substitution by `rs` at indices `0, …, rs.length - 1`. -/
def consSubstN (rs : List Term) (σ : Nat → Term) (i : Nat) : Term :=
  if h : i < rs.length then rs[i] else σ (i - rs.length)

private lemma liftSubstN_lt : ∀ {n i : Nat} {σ : Nat → Term}, i < n →
    Term.liftSubstN n σ i = .var i
  | 0, _, _, h => (Nat.not_lt_zero _ h).elim
  | n + 1, 0, _, _ => rfl
  | n + 1, i + 1, σ, h => by
      simp only [Term.liftSubstN, Term.liftSubst, Term.lift,
        liftSubstN_lt (Nat.lt_of_succ_lt_succ h), Term.rename]

private lemma liftSubstN_ge : ∀ {n i : Nat} {σ : Nat → Term}, n ≤ i →
    Term.liftSubstN n σ i = Term.rename (· + n) (σ (i - n))
  | 0, i, σ, _ => by
      simp only [Term.liftSubstN, Nat.sub_zero]
      exact (rename_id (σ i)).symm
  | n + 1, 0, _, h => (Nat.not_succ_le_zero _ h).elim
  | n + 1, i + 1, σ, h => by
      have hi : n ≤ i := Nat.le_of_succ_le_succ h
      simp only [Term.liftSubstN, Term.liftSubst, Term.lift,
        liftSubstN_ge hi, rename_rename, Nat.succ_sub_succ_eq_sub]
      rfl

lemma subst_substMany_liftSubstN {n : Nat} {rs : List Term} (hlen : rs.length = n)
    (σ : Nat → Term) (t : Term) :
    Term.subst (Term.substMany rs) (Term.subst (Term.liftSubstN n σ) t) =
      Term.subst (consSubstN rs σ) t := by
  rw [subst_subst]
  congr 1
  funext i
  by_cases hi : i < n
  · have hir : i < rs.length := hlen ▸ hi
    rw [liftSubstN_lt hi]
    simp [Term.subst, Term.substMany, consSubstN, hir]
  · have hge : n ≤ i := Nat.le_of_not_lt hi
    have hnot : ¬ i < rs.length := hlen ▸ hi
    rw [liftSubstN_ge hge, subst_rename]
    have hfun : (fun j => Term.substMany rs (j + n)) = Term.var := by
      funext j
      simp [Term.substMany, hlen]
    rw [hfun, subst_var]
    simp [consSubstN, hlen, hi]

/-! ## Fundamental lemma (Lemma C.11) and Theorem 5.3 -/

/-- A substitution `σ` is valid for `Γ` when every used index maps to a
reducible term of its declared type. -/
def Valid (σ : Nat → Term) (Γ : Ctx) : Prop :=
  ∀ i A, Γ i = some A → Red A (σ i)

lemma valid_weaken {σ : Nat → Term} {Γ Δ : Ctx} (hσ : Valid σ Γ)
    (hw : Weakens Γ Δ) : Valid σ Δ :=
  fun i A hA => hσ i A (hw i A hA)

lemma valid_cons {σ : Nat → Term} {Γ : Ctx} {A : Ty} {v : Term}
    (hσ : Valid σ Γ) (hv : Red A v) :
    Valid (consSubst v σ) (Ctx.cons (some A) Γ) := by
  intro i B hB
  cases i with
  | zero =>
      simp [Ctx.cons] at hB
      subst hB
      exact hv
  | succ i =>
      simp [Ctx.cons] at hB
      exact hσ i B hB

lemma valid_consN {σ : Nat → Term} {Γ : Ctx} {n : Nat} {rs : List Term}
    (hσ : Valid σ Γ) (hlen : rs.length = n)
    (hrs : ∀ r ∈ rs, Red (.dens 1) r) :
    Valid (consSubstN rs σ) (Ctx.consN n (some (.dens 1)) Γ) := by
  intro i B hB
  by_cases hi : i < n
  · rw [Ctx.consN_of_lt hi] at hB
    injection hB with hB
    subst hB
    have hir : i < rs.length := hlen ▸ hi
    simp only [consSubstN, hir, dite_true]
    exact hrs rs[i] (List.getElem_mem hir)
  · have hge : n ≤ i := Nat.le_of_not_lt hi
    rw [Ctx.consN_of_ge hge] at hB
    simp only [consSubstN, hlen, hi, dite_false]
    exact hσ (i - n) B hB

lemma valid_var (Γ : Ctx) : Valid Term.var Γ :=
  fun i A _ => red_var A i

/-- Lemma C.11 (Fundamental lemma): every well-typed term under a valid
substitution is reducible. -/
theorem fundamental {Γ : Ctx} {t : Term} {A : Ty} {σ : Nat → Term}
    (ht : Typing Γ t A) (hσ : Valid σ Γ) : Red A (Term.subst σ t) := by
  induction ht generalizing σ with
  | ax h => exact hσ _ _ h
  | lolliI _ ih =>
      simp only [Term.subst]
      refine red_lam fun v hv => ?_
      rw [subst_subst0_liftSubst]
      exact ih (valid_cons hσ hv)
  | lolliE hsplit _ _ ih1 ih2 =>
      simp only [Term.subst]
      exact red_app (ih1 (valid_weaken hσ hsplit.left_weakens))
        (ih2 (valid_weaken hσ hsplit.right_weakens))
  | densAx _ =>
      simp only [Term.subst]
      exact red_dens _ _ _
  | unitary _ _ _ ih =>
      simp only [Term.subst]
      exact red_unitary (ih hσ)
  | meas _ _ ih =>
      simp only [Term.subst]
      exact red_meas (ih hσ)
  | tensor hsplit _ _ ih1 ih2 =>
      simp only [Term.subst]
      exact red_tensor (ih1 (valid_weaken hσ hsplit.left_weakens))
        (ih2 (valid_weaken hσ hsplit.right_weakens))
  | sum _ _ _ ih =>
      simp only [Term.subst, substSum_eq_map]
      refine red_sum fun p hp => ?_
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact ih q hq hσ
  | letcase _ _ _ ihb ihs =>
      simp only [Term.subst, substList_eq_map]
      refine red_letcase (ihs hσ) fun b hb k ρ => ?_
      obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
      rw [subst_subst0_liftSubst]
      refine ihb b0 hb0 (valid_cons (σ := σ) (Γ := Ctx.empty) ?_ (red_dens _ k ρ))
      intro i B hB
      simp [Ctx.empty] at hB
  | @qlet _ _ _ n _ _ _ hsplit _ _ ih1 ih2 =>
      simp only [Term.subst]
      refine red_qlet (ih1 (valid_weaken hσ hsplit.left_weakens)) fun fs hlen => ?_
      have hlen' : (fs.map fun ρ => Term.dens 1 ρ).length = n := by
        simp [hlen]
      rw [subst_substMany_liftSubstN hlen']
      refine ih2 (valid_consN (valid_weaken hσ hsplit.right_weakens) hlen' ?_)
      intro r hr
      obtain ⟨ρ, _, rfl⟩ := List.mem_map.mp hr
      exact red_dens 1 1 ρ

/-- Every well-typed term (open or closed) is strongly normalising under the
extended reduction relation, and hence under `Step`. -/
theorem strong_normalisation_open {Γ : Ctx} {t : Term} {A : Ty}
    (ht : Typing Γ t A) : SNStep t := by
  have h := fundamental ht (valid_var Γ)
  rw [subst_var] at h
  exact sn_imp_snStep (red_sn h)

/-- Theorem 5.3 (Strong Normalisation): every closed well-typed term is
strongly normalising under `Step`. -/
theorem strong_normalisation {t : Term} {A : Ty}
    (ht : Typing Ctx.empty t A) : SNStep t :=
  strong_normalisation_open ht

end LambdaRhoCirc
