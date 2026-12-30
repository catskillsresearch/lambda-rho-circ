module

public import LambdaRhoCirc.Quantum.PartialTrace
public import LambdaRhoCirc.Semantics.Reduction
public import LambdaRhoCirc.Semantics.Typing

/-!
# Discard as partial trace (Proposition 5.1 and Example 5.2)

This module formalizes Section 5.1 of arXiv:2608.29380:

* Proposition 5.1 (`proposition_5_1` and `discard_as_partial_trace_lift`):
  discarding the first qubit variable in `let x^{⊗(n+1)} = ρ in s` is
  joinable with `let y^{⊗n} = tr_1(ρ) in s[y_1/x_2, ..., y_n/x_{n+1}]`.
* Example 5.2 (`example_5_2`): `let x^{⊗2} = β_00 in x_2` reduces to
  `I / 2 = tr_1(β_00)`.

The proof follows the paper's sketch: both sides fire the main `let` rule
`Step.qletDens`. Since index `0` (`x_1`) does not occur free in `s`,
substituting the single-qubit factors of `combinedDecomposition (n + 1) ρ`
ignores the leading factor. Repeated applications of `Step.sumMerge` combine
the two eigenspaces `l = 0, 1` for each leading Pauli `P ∈ {I, X, Y, Z}`:
for `P = I` the two halves sum to `pauliCoeff (P_{s'}) (tr_1 ρ) * eigProd`,
while for `P ∈ {X, Y, Z}` the `+1` and `-1` eigenvalues cancel to `0`,
and merging those zero-coefficient blocks into the leading `I` block yields
the exact one-step reduct of the right-hand side.
-/

@[expose] public section

namespace LambdaRhoCirc

/-! ### Renaming and substitution helpers -/

private lemma liftRen_comp (ρ1 ρ2 : Nat → Nat) :
    Term.liftRen (fun i => ρ1 (ρ2 i)) = fun i => Term.liftRen ρ1 (Term.liftRen ρ2 i) := by
  funext i
  cases i <;> rfl

private lemma liftRenN_comp : ∀ (n : Nat) (ρ1 ρ2 : Nat → Nat),
    Term.liftRenN n (fun i => ρ1 (ρ2 i)) =
      fun i => Term.liftRenN n ρ1 (Term.liftRenN n ρ2 i)
  | 0, _, _ => rfl
  | n + 1, ρ1, ρ2 => by
      simp only [Term.liftRenN]
      rw [liftRenN_comp n ρ1 ρ2, liftRen_comp]

private lemma liftRen_id : Term.liftRen id = id := by
  funext i
  cases i <;> rfl

private lemma liftRenN_id : ∀ (n : Nat), Term.liftRenN n id = id
  | 0 => rfl
  | n + 1 => by simp only [Term.liftRenN, liftRenN_id n, liftRen_id]

mutual
  private lemma rename_rename (ρ1 ρ2 : Nat → Nat) : ∀ t : Term,
      Term.rename ρ1 (Term.rename ρ2 t) = Term.rename (fun i => ρ1 (ρ2 i)) t
    | .var _ => rfl
    | .lam A B body => by
        simp only [Term.rename]
        rw [rename_rename (Term.liftRen ρ1) (Term.liftRen ρ2) body, ← liftRen_comp]
    | .app fn arg => by
        simp only [Term.rename, rename_rename ρ1 ρ2 fn, rename_rename ρ1 ρ2 arg]
    | .dens _ _ => rfl
    | .unitary _ _ t => by simp only [Term.rename, rename_rename ρ1 ρ2 t]
    | .meas _ t => by simp only [Term.rename, rename_rename ρ1 ρ2 t]
    | .tensor t r => by
        simp only [Term.rename, rename_rename ρ1 ρ2 t, rename_rename ρ1 ρ2 r]
    | .sum xs => by simp only [Term.rename, renameSum_renameSum ρ1 ρ2 xs]
    | .letcase _ scrut branches => by
        simp only [Term.rename, rename_rename ρ1 ρ2 scrut]
        rw [renameList_renameList (Term.liftRen ρ1) (Term.liftRen ρ2) branches, ← liftRen_comp]
    | .qlet n src body => by
        simp only [Term.rename, rename_rename ρ1 ρ2 src]
        rw [rename_rename (Term.liftRenN n ρ1) (Term.liftRenN n ρ2) body, ← liftRenN_comp]

  private lemma renameList_renameList (ρ1 ρ2 : Nat → Nat) : ∀ ts : List Term,
      Term.renameList ρ1 (Term.renameList ρ2 ts) =
        Term.renameList (fun i => ρ1 (ρ2 i)) ts
    | [] => rfl
    | t :: ts => by
        simp only [Term.renameList, rename_rename ρ1 ρ2 t, renameList_renameList ρ1 ρ2 ts]

  private lemma renameSum_renameSum (ρ1 ρ2 : Nat → Nat) : ∀ xs : List (ℝ × Term),
      Term.renameSum ρ1 (Term.renameSum ρ2 xs) =
        Term.renameSum (fun i => ρ1 (ρ2 i)) xs
    | [] => rfl
    | p :: ps => by
        simp only [Term.renameSum, rename_rename ρ1 ρ2 p.2, renameSum_renameSum ρ1 ρ2 ps]
end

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
    | .letcase _ scrut branches => by
        simp only [Term.rename, liftRen_id, rename_id scrut, renameList_id branches]
    | .qlet n src body => by
        simp only [Term.rename, liftRenN_id n, rename_id src, rename_id body]

  private lemma renameList_id : ∀ ts : List Term, Term.renameList id ts = ts
    | [] => rfl
    | t :: ts => by simp only [Term.renameList, rename_id t, renameList_id ts]

  private lemma renameSum_id : ∀ xs : List (ℝ × Term), Term.renameSum id xs = xs
    | [] => rfl
    | p :: ps => by simp only [Term.renameSum, rename_id p.2, renameSum_id ps]
end

private lemma liftSubst_comp_liftRen (σ : Nat → Term) (ρ : Nat → Nat) :
    (fun i => Term.liftSubst σ (Term.liftRen ρ i)) =
      Term.liftSubst (fun i => σ (ρ i)) := by
  funext i
  cases i <;> rfl

private lemma liftSubstN_comp_liftRenN : ∀ (n : Nat) (σ : Nat → Term) (ρ : Nat → Nat),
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
    | .sum xs => by simp only [Term.rename, Term.subst, substSum_renameSum σ ρ xs]
    | .letcase _ scrut branches => by
        simp only [Term.rename, Term.subst, subst_rename σ ρ scrut]
        rw [substList_renameList (Term.liftSubst σ) (Term.liftRen ρ) branches,
          liftSubst_comp_liftRen]
    | .qlet n src body => by
        simp only [Term.rename, Term.subst, subst_rename σ ρ src]
        rw [subst_rename (Term.liftSubstN n σ) (Term.liftRenN n ρ) body,
          liftSubstN_comp_liftRenN]

  private lemma substList_renameList (σ : Nat → Term) (ρ : Nat → Nat) : ∀ ts : List Term,
      Term.substList σ (Term.renameList ρ ts) =
        Term.substList (fun i => σ (ρ i)) ts
    | [] => rfl
    | t :: ts => by
        simp only [Term.renameList, Term.substList, subst_rename σ ρ t,
          substList_renameList σ ρ ts]

  private lemma substSum_renameSum (σ : Nat → Term) (ρ : Nat → Nat) : ∀ xs : List (ℝ × Term),
      Term.substSum σ (Term.renameSum ρ xs) =
        Term.substSum (fun i => σ (ρ i)) xs
    | [] => rfl
    | p :: ps => by
        simp only [Term.renameSum, Term.substSum, subst_rename σ ρ p.2,
          substSum_renameSum σ ρ ps]
end

private lemma substMany_cons_succ (r : Term) (rs : List Term) :
    (fun i => Term.substMany (r :: rs) (i + 1)) = Term.substMany rs := by
  funext i
  simp only [Term.substMany, List.length_cons]
  by_cases h : i < rs.length
  · have h' : i + 1 < rs.length + 1 := Nat.succ_lt_succ h
    simp [h, h']
  · have h' : ¬ i + 1 < rs.length + 1 := fun hc => h (Nat.lt_of_succ_lt_succ hc)
    simp [h, h']

private lemma subst_substMany_cons_lift (r : Term) (rs : List Term) (s' : Term) :
    Term.subst (Term.substMany (r :: rs)) (Term.lift s') =
      Term.subst (Term.substMany rs) s' := by
  unfold Term.lift
  rw [subst_rename, substMany_cons_succ]

private lemma rename_pred_lift (s' : Term) :
    Term.rename Nat.pred (Term.lift s') = s' := by
  unfold Term.lift
  rw [rename_rename]
  exact rename_id s'

/-! ### Strengthening for an unused variable slot -/

/-- Shift indices at or above `k` up by one, leaving `0, ..., k - 1` fixed. -/
private def bumpAt (k i : Nat) : Nat :=
  if i < k then i else i + 1

private lemma bumpAt_zero : bumpAt 0 = Nat.succ := by
  funext i
  simp [bumpAt]

private lemma liftRen_bumpAt (k : Nat) : Term.liftRen (bumpAt k) = bumpAt (k + 1) := by
  funext i
  cases i with
  | zero => simp [Term.liftRen, bumpAt]
  | succ j =>
      simp only [Term.liftRen, bumpAt]
      by_cases h : j < k
      · have h' : j + 1 < k + 1 := Nat.succ_lt_succ h
        simp [h, h']
      · have h' : ¬ j + 1 < k + 1 := fun hc => h (Nat.lt_of_succ_lt_succ hc)
        simp [h, h']

private lemma liftRenN_bumpAt : ∀ (n k : Nat),
    Term.liftRenN n (bumpAt k) = bumpAt (k + n)
  | 0, k => by simp [Term.liftRenN]
  | n + 1, k => by
      simp only [Term.liftRenN, liftRenN_bumpAt n k, liftRen_bumpAt]
      rw [Nat.add_assoc]

private lemma renameList_map (ρ : Nat → Nat) (ts : List Term) :
    Term.renameList ρ ts = ts.map (Term.rename ρ) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [Term.renameList, ih]

private lemma renameSum_map (ρ : Nat → Nat) (xs : List (ℝ × Term)) :
    Term.renameSum ρ xs = xs.map (fun p => (p.1, Term.rename ρ p.2)) := by
  induction xs with
  | nil => rfl
  | cons p ps ih => simp [Term.renameSum, ih]

private lemma exists_renameList_of_forall {ρ : Nat → Nat} {ts : List Term}
    (h : ∀ t ∈ ts, ∃ t', t = Term.rename ρ t') :
    ∃ ts' : List Term, ts = Term.renameList ρ ts' := by
  induction ts with
  | nil => exact ⟨[], rfl⟩
  | cons t ts ih =>
      obtain ⟨t', ht'⟩ := h t (by simp)
      obtain ⟨ts', hts'⟩ := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
      exact ⟨t' :: ts', by simp [Term.renameList, ht', hts']⟩

private lemma exists_renameSum_of_forall {ρ : Nat → Nat} {xs : List (ℝ × Term)}
    (h : ∀ p ∈ xs, ∃ t', p.2 = Term.rename ρ t') :
    ∃ xs' : List (ℝ × Term), xs = Term.renameSum ρ xs' := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons p ps ih =>
      obtain ⟨t', ht'⟩ := h p (by simp)
      obtain ⟨ps', hps'⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
      exact ⟨(p.1, t') :: ps', by
        cases p
        simp only [Term.renameSum]
        simp only at ht'
        rw [ht', hps']⟩

/-- If slot `k` is unused in `Γ` and `Γ ⊢ s : A`, then `s` does not
mention de Bruijn index `k`, so `s = Term.rename (bumpAt k) s'`. -/
private lemma exists_rename_bumpAt_of_typing {Γ : Ctx} {s : Term} {A : Ty}
    (ht : Typing Γ s A) :
    ∀ k : Nat, Γ k = none → ∃ s' : Term, s = Term.rename (bumpAt k) s' := by
  induction ht with
  | @ax Γ i A hi =>
      intro k hk
      have hne : i ≠ k := by
        intro heq
        subst heq
        simp [hk] at hi
      by_cases hlt : i < k
      · exact ⟨.var i, by simp [Term.rename, bumpAt, hlt]⟩
      · have hgt : k < i := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm
        have hnot : ¬ i - 1 < k := by omega
        refine ⟨.var (i - 1), ?_⟩
        simp only [Term.rename, bumpAt, hnot, ↓reduceIte]
        congr 1
        omega
  | @lolliI Γ t A B _ ih =>
      intro k hk
      obtain ⟨t', ht'⟩ := ih (k + 1) (by simpa [Ctx.cons_succ] using hk)
      refine ⟨.lam A B t', ?_⟩
      simp only [Term.rename, liftRen_bumpAt, ht']
  | @lolliE Γ Γ1 Γ2 t r A B hsp _ _ iht ihr =>
      intro k hk
      have h1 : Γ1 k = none := by
        cases hsp k with
        | inl h => exact h.1.trans hk
        | inr h => exact h.2
      have h2 : Γ2 k = none := by
        cases hsp k with
        | inl h => exact h.2
        | inr h => exact h.1.trans hk
      obtain ⟨t', ht'⟩ := iht k h1
      obtain ⟨r', hr'⟩ := ihr k h2
      exact ⟨.app t' r', by simp [Term.rename, ht', hr']⟩
  | @densAx Γ n ρ _ =>
      intro _ _
      exact ⟨.dens n ρ, rfl⟩
  | @unitary Γ m n U t _ _ _ ih =>
      intro k hk
      obtain ⟨t', ht'⟩ := ih k hk
      exact ⟨.unitary m U t', by simp [Term.rename, ht']⟩
  | @meas Γ m n t _ _ ih =>
      intro k hk
      obtain ⟨t', ht'⟩ := ih k hk
      exact ⟨.meas m t', by simp [Term.rename, ht']⟩
  | @tensor Γ Γ1 Γ2 t r n m hsp _ _ iht ihr =>
      intro k hk
      have h1 : Γ1 k = none := by
        cases hsp k with
        | inl h => exact h.1.trans hk
        | inr h => exact h.2
      have h2 : Γ2 k = none := by
        cases hsp k with
        | inl h => exact h.2
        | inr h => exact h.1.trans hk
      obtain ⟨t', ht'⟩ := iht k h1
      obtain ⟨r', hr'⟩ := ihr k h2
      exact ⟨.tensor t' r', by simp [Term.rename, ht', hr']⟩
  | @letcase Γ m n r branches A _ _ _ ihb ihr =>
      intro k hk
      obtain ⟨r', hr'⟩ := ihr k hk
      have hbr : ∀ t ∈ branches, ∃ t', t = Term.rename (bumpAt (k + 1)) t' := by
        intro t ht
        exact ihb t ht (k + 1) (by simp [Ctx.single, Ctx.cons_succ, Ctx.empty])
      obtain ⟨branches', hbranches'⟩ := exists_renameList_of_forall hbr
      refine ⟨.letcase m r' branches', ?_⟩
      simp only [Term.rename, liftRen_bumpAt, hr', hbranches']
  | @sum Γ xs A _ _ _ ih =>
      intro k hk
      have hxs : ∀ p ∈ xs, ∃ t', p.2 = Term.rename (bumpAt k) t' :=
        fun p hp => ih p hp k hk
      obtain ⟨xs', hxs'⟩ := exists_renameSum_of_forall hxs
      exact ⟨.sum xs', by simp [Term.rename, hxs']⟩
  | @qlet Γ Γ1 Γ2 n t s A hsp _ _ iht ihs =>
      intro k hk
      have h1 : Γ1 k = none := by
        cases hsp k with
        | inl h => exact h.1.trans hk
        | inr h => exact h.2
      have h2 : Γ2 k = none := by
        cases hsp k with
        | inl h => exact h.2
        | inr h => exact h.1.trans hk
      obtain ⟨t', ht'⟩ := iht k h1
      have hkn : Ctx.consN n (some (.dens 1)) Γ2 (k + n) = none := by
        rw [Ctx.consN_of_ge (Nat.le_add_left n k)]
        simpa [Nat.add_sub_cancel] using h2
      obtain ⟨s', hs'⟩ := ihs (k + n) hkn
      refine ⟨.qlet n t' s', ?_⟩
      simp only [Term.rename, liftRenN_bumpAt, ht', hs']

/-- If `x_1` is absent from the typing context of `s` (`Ctx.cons none Γ ⊢ s : A`),
then `s = Term.lift (Term.rename Nat.pred s)`. -/
lemma lift_rename_pred_of_typing {Γ : Ctx} {s : Term} {A : Ty}
    (hs : Typing (Ctx.cons none Γ) s A) :
    s = Term.lift (Term.rename Nat.pred s) := by
  obtain ⟨s', hs'⟩ := exists_rename_bumpAt_of_typing hs 0 rfl
  rw [bumpAt_zero] at hs'
  have hlift : s = Term.lift s' := hs'
  rw [hlift, rename_pred_lift]

/-! ### Multi-step merging lemmas for linear combinations -/

/-- Merge two aligned sublists with identical terms term-by-term via `Step.sumMerge`. -/
lemma steps_sumMerge_zip_add {ι : Type*} (pref suff : List (ℝ × Term))
    (xs : List ι) (f g : ι → ℝ) (t : ι → Term) :
    Steps (.sum (pref ++ xs.map (fun x => (f x, t x)) ++
              xs.map (fun x => (g x, t x)) ++ suff))
          (.sum (pref ++ xs.map (fun x => (f x + g x, t x)) ++ suff)) := by
  induction xs generalizing pref with
  | nil =>
      simpa using (Relation.ReflTransGen.refl : Steps (.sum (pref ++ suff)) _)
  | cons a as ih =>
      have hstep :
          Step (.sum (pref ++ (f a, t a) :: as.map (fun x => (f x, t x)) ++
                  (g a, t a) :: as.map (fun x => (g x, t x)) ++ suff))
               (.sum (pref ++ (f a + g a, t a) :: as.map (fun x => (f x, t x)) ++
                  as.map (fun x => (g x, t x)) ++ suff)) := by
        simpa [List.append_assoc] using
          Step.sumMerge pref (as.map fun x => (f x, t x))
            (as.map (fun x => (g x, t x)) ++ suff) (f a) (g a) (t a)
      have hrest := ih (pref ++ [(f a + g a, t a)])
      have h1 :
          pref ++ (f a + g a, t a) :: as.map (fun x => (f x, t x)) ++
            as.map (fun x => (g x, t x)) ++ suff =
          (pref ++ [(f a + g a, t a)]) ++ as.map (fun x => (f x, t x)) ++
            as.map (fun x => (g x, t x)) ++ suff := by
        simp [List.append_assoc]
      have h2 :
          (pref ++ [(f a + g a, t a)]) ++ as.map (fun x => (f x + g x, t x)) ++ suff =
          pref ++ (a :: as).map (fun x => (f x + g x, t x)) ++ suff := by
        simp [List.append_assoc]
      have hstep' :
          Step (.sum (pref ++ (a :: as).map (fun x => (f x, t x)) ++
                  (a :: as).map (fun x => (g x, t x)) ++ suff))
               (.sum (pref ++ (f a + g a, t a) :: as.map (fun x => (f x, t x)) ++
                  as.map (fun x => (g x, t x)) ++ suff)) := by
        simpa [List.map_cons, List.append_assoc] using hstep
      refine Relation.ReflTransGen.head hstep' ?_
      rw [h1, ← h2]
      exact hrest

/-- Apply `steps_sumMerge_zip_add` inside every block of a `flatMap`. -/
lemma steps_sumMerge_flatMap_pair {α β : Type*} (pref suff : List (ℝ × Term))
    (as : List α) (bs : List β) (f g : α → β → ℝ) (t : α → β → Term) :
    Steps (.sum (pref ++
              (as.flatMap fun a =>
                bs.map (fun b => (f a b, t a b)) ++
                bs.map (fun b => (g a b, t a b))) ++ suff))
          (.sum (pref ++
              (as.flatMap fun a =>
                bs.map (fun b => (f a b + g a b, t a b))) ++ suff)) := by
  induction as generalizing pref with
  | nil =>
      simpa using (Relation.ReflTransGen.refl : Steps (.sum (pref ++ suff)) _)
  | cons a as' ih =>
      let tail :=
        (as'.flatMap fun a' =>
          bs.map (fun b => (f a' b, t a' b)) ++
          bs.map (fun b => (g a' b, t a' b))) ++ suff
      have hhead :
          Steps (.sum (pref ++ bs.map (fun b => (f a b, t a b)) ++
                    bs.map (fun b => (g a b, t a b)) ++ tail))
                (.sum (pref ++ bs.map (fun b => (f a b + g a b, t a b)) ++ tail)) :=
        steps_sumMerge_zip_add pref tail bs (f a) (g a) (t a)
      have hrest := ih (pref ++ bs.map (fun b => (f a b + g a b, t a b)))
      have hstart :
          pref ++
            ((a :: as').flatMap fun a' =>
              bs.map (fun b => (f a' b, t a' b)) ++
              bs.map (fun b => (g a' b, t a' b))) ++ suff =
          pref ++ bs.map (fun b => (f a b, t a b)) ++
            bs.map (fun b => (g a b, t a b)) ++ tail := by
        simp [tail, List.flatMap_cons, List.append_assoc]
      have hmid :
          pref ++ bs.map (fun b => (f a b + g a b, t a b)) ++ tail =
          (pref ++ bs.map (fun b => (f a b + g a b, t a b))) ++
            (as'.flatMap fun a' =>
              bs.map (fun b => (f a' b, t a' b)) ++
              bs.map (fun b => (g a' b, t a' b))) ++ suff := by
        simp [tail, List.append_assoc]
      have hend :
          (pref ++ bs.map (fun b => (f a b + g a b, t a b))) ++
            (as'.flatMap fun a' =>
              bs.map (fun b => (f a' b + g a' b, t a' b))) ++ suff =
          pref ++
            ((a :: as').flatMap fun a' =>
              bs.map (fun b => (f a' b + g a' b, t a' b))) ++ suff := by
        simp [List.flatMap_cons, List.append_assoc]
      rw [hstart]
      refine Relation.ReflTransGen.trans hhead ?_
      rw [hmid, ← hend]
      exact hrest

/-! ### Proposition 5.1: Discard as Partial Trace -/

/-- Substituted body for a given `n`-qubit Pauli string and choice vector. -/
private noncomputable def bodyOf {n : Nat} (s' : Term)
    (s : Fin n → Pauli) (ls : Fin n → Fin 2) : Term :=
  Term.subst (Term.substMany ((combinedFactors n s ls).map fun σ => .dens 1 σ)) s'

/-- Combined-decomposition coefficient for `(P, s', l, ls')`. -/
private noncomputable def coeffSucc {n : Nat} (ρ : Op (n + 1)) (P : Pauli)
    (s' : Fin n → Pauli) (l : Fin 2) (ls' : Fin n → Fin 2) : ℝ :=
  pauliCoeff (pauliStringOp (n + 1) (Fin.cons P s')) ρ *
    eigProdFun (n + 1) (Fin.cons P s') (Fin.cons l ls')

/-- Combined-decomposition coefficient for `tr_1(ρ)` at `(s', ls')`. -/
private noncomputable def coeffTrace {n : Nat} (ρ : Op (n + 1))
    (s' : Fin n → Pauli) (ls' : Fin n → Fin 2) : ℝ :=
  pauliCoeff (pauliStringOp n s') (partialTrace1 ρ) * eigProdFun n s' ls'

private lemma coeffSucc_I_add {n : Nat} (ρ : Op (n + 1))
    (s' : Fin n → Pauli) (ls' : Fin n → Fin 2) :
    coeffSucc ρ .I s' 0 ls' + coeffSucc ρ .I s' 1 ls' = coeffTrace ρ s' ls' := by
  unfold coeffSucc coeffTrace
  rw [eigProdFun_succ, eigProdFun_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, pauliEig, one_mul]
  have h := two_mul_pauliCoeff_I s' ρ
  linarith [congrArg (fun x => x * eigProdFun n s' ls') h]

private lemma coeffSucc_ne_I_add {n : Nat} (ρ : Op (n + 1)) {P : Pauli} (hP : P ≠ .I)
    (s' : Fin n → Pauli) (ls' : Fin n → Fin 2) :
    coeffSucc ρ P s' 0 ls' + coeffSucc ρ P s' 1 ls' = 0 := by
  unfold coeffSucc
  rw [eigProdFun_succ, eigProdFun_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  cases P with
  | I => exact (hP rfl).elim
  | X => simp [pauliEig]
  | Y => simp [pauliEig]
  | Z => simp [pauliEig]

private lemma combinedFactors_cons {n : Nat} (P : Pauli) (s' : Fin n → Pauli)
    (l : Fin 2) (ls' : Fin n → Fin 2) :
    combinedFactors (n + 1) (Fin.cons P s') (Fin.cons l ls') =
      pauliProj P l :: combinedFactors n s' ls' := by
  simp [combinedFactors, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]

private lemma subst_body_cons_lift {n : Nat} (s' : Term) (P : Pauli)
    (s : Fin n → Pauli) (l : Fin 2) (ls : Fin n → Fin 2) :
    Term.subst
        (Term.substMany ((combinedFactors (n + 1) (Fin.cons P s) (Fin.cons l ls)).map
          fun σ => .dens 1 σ))
        (Term.lift s') =
      bodyOf s' s ls := by
  rw [combinedFactors_cons, List.map_cons, subst_substMany_cons_lift]
  rfl

private noncomputable def pauliBlock {n : Nat} (ρ : Op (n + 1)) (s' : Term) (P : Pauli) :
    List (ℝ × Term) :=
  (allPauliStrings n).flatMap fun s =>
    ((allChoices n).map fun ls => (coeffSucc ρ P s 0 ls, bodyOf s' s ls)) ++
    ((allChoices n).map fun ls => (coeffSucc ρ P s 1 ls, bodyOf s' s ls))

private noncomputable def rhsSummands {n : Nat} (ρ : Op (n + 1)) (s' : Term) :
    List (ℝ × Term) :=
  (allPauliStrings n).flatMap fun s =>
    (allChoices n).map fun ls => (coeffTrace ρ s ls, bodyOf s' s ls)

private noncomputable def zeroSummands (n : Nat) (s' : Term) : List (ℝ × Term) :=
  (allPauliStrings n).flatMap fun s =>
    (allChoices n).map fun ls => ((0 : ℝ), bodyOf s' s ls)

private lemma lhsSummands_eq_blocks {n : Nat} (ρ : Op (n + 1)) (s' : Term) :
    ((combinedDecomposition (n + 1) ρ).map fun p =>
        (p.1, Term.subst (Term.substMany (p.2.map fun σ => .dens 1 σ)) (Term.lift s'))) =
      pauliBlock ρ s' .I ++ pauliBlock ρ s' .X ++
        pauliBlock ρ s' .Y ++ pauliBlock ρ s' .Z := by
  unfold combinedDecomposition allPauliStrings pauliList allChoices bitList
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.map_append, List.map_flatMap, List.flatMap_append, List.flatMap_map,
    List.map_map, Function.comp_def, List.append_assoc]
  have hblk : ∀ P : Pauli,
      ((allPauliStrings n).flatMap fun s =>
        ((allChoices n).map fun ls =>
          (pauliCoeff (pauliStringOp (n + 1) (Fin.cons P s)) ρ *
              eigProdFun (n + 1) (Fin.cons P s) (Fin.cons 0 ls),
            Term.subst
              (Term.substMany
                ((combinedFactors (n + 1) (Fin.cons P s) (Fin.cons 0 ls)).map
                  fun σ => .dens 1 σ))
              (Term.lift s'))) ++
        ((allChoices n).map fun ls =>
          (pauliCoeff (pauliStringOp (n + 1) (Fin.cons P s)) ρ *
              eigProdFun (n + 1) (Fin.cons P s) (Fin.cons 1 ls),
            Term.subst
              (Term.substMany
                ((combinedFactors (n + 1) (Fin.cons P s) (Fin.cons 1 ls)).map
                  fun σ => .dens 1 σ))
              (Term.lift s')))) =
      pauliBlock ρ s' P := by
    intro P
    unfold pauliBlock coeffSucc
    refine List.flatMap_congr fun s _ => ?_
    congr 1 <;> refine List.map_congr_left fun ls _ => ?_ <;>
      simp [subst_body_cons_lift]
  simp only [hblk]

private lemma rhsSummands_eq {n : Nat} (ρ : Op (n + 1)) (s' : Term) :
    ((combinedDecomposition n (partialTrace1 ρ)).map fun p =>
        (p.1, Term.subst (Term.substMany (p.2.map fun σ => .dens 1 σ)) s')) =
      rhsSummands ρ s' := by
  unfold combinedDecomposition rhsSummands coeffTrace bodyOf
  simp only [List.map_flatMap, List.map_map, Function.comp_def]

/-- Merging all `P ∈ {I, X, Y, Z}` and `l ∈ {0, 1}` blocks reduces the LHS
reduct to the exact RHS reduct. -/
private lemma steps_lhs_to_rhsSummands {n : Nat} (ρ : Op (n + 1)) (s' : Term) :
    Steps (.sum (pauliBlock ρ s' .I ++ pauliBlock ρ s' .X ++
              pauliBlock ρ s' .Y ++ pauliBlock ρ s' .Z))
          (.sum (rhsSummands ρ s')) := by
  -- Step 1: merge l = 0 and l = 1 inside the I block -> rhsSummands
  have hI :
      Steps (.sum (pauliBlock ρ s' .I ++ pauliBlock ρ s' .X ++
                pauliBlock ρ s' .Y ++ pauliBlock ρ s' .Z))
            (.sum (rhsSummands ρ s' ++ pauliBlock ρ s' .X ++
                pauliBlock ρ s' .Y ++ pauliBlock ρ s' .Z)) := by
    have h := steps_sumMerge_flatMap_pair []
      (pauliBlock ρ s' .X ++ pauliBlock ρ s' .Y ++ pauliBlock ρ s' .Z)
      (allPauliStrings n) (allChoices n)
      (fun s ls => coeffSucc ρ .I s 0 ls)
      (fun s ls => coeffSucc ρ .I s 1 ls)
      (bodyOf s')
    simpa [pauliBlock, rhsSummands, coeffSucc_I_add, List.append_assoc] using h
  -- Step 2: merge l = 0 and l = 1 inside X, Y, Z blocks -> zeroSummands
  have hX :
      Steps (.sum (rhsSummands ρ s' ++ pauliBlock ρ s' .X ++
                pauliBlock ρ s' .Y ++ pauliBlock ρ s' .Z))
            (.sum (rhsSummands ρ s' ++ zeroSummands n s' ++
                pauliBlock ρ s' .Y ++ pauliBlock ρ s' .Z)) := by
    have h := steps_sumMerge_flatMap_pair (rhsSummands ρ s')
      (pauliBlock ρ s' .Y ++ pauliBlock ρ s' .Z)
      (allPauliStrings n) (allChoices n)
      (fun s ls => coeffSucc ρ .X s 0 ls)
      (fun s ls => coeffSucc ρ .X s 1 ls)
      (bodyOf s')
    simpa [pauliBlock, zeroSummands, coeffSucc_ne_I_add ρ (by decide : Pauli.X ≠ .I),
      List.append_assoc] using h
  have hY :
      Steps (.sum (rhsSummands ρ s' ++ zeroSummands n s' ++
                pauliBlock ρ s' .Y ++ pauliBlock ρ s' .Z))
            (.sum (rhsSummands ρ s' ++ zeroSummands n s' ++
                zeroSummands n s' ++ pauliBlock ρ s' .Z)) := by
    have h := steps_sumMerge_flatMap_pair (rhsSummands ρ s' ++ zeroSummands n s')
      (pauliBlock ρ s' .Z)
      (allPauliStrings n) (allChoices n)
      (fun s ls => coeffSucc ρ .Y s 0 ls)
      (fun s ls => coeffSucc ρ .Y s 1 ls)
      (bodyOf s')
    simpa [pauliBlock, zeroSummands, coeffSucc_ne_I_add ρ (by decide : Pauli.Y ≠ .I),
      List.append_assoc] using h
  have hZ :
      Steps (.sum (rhsSummands ρ s' ++ zeroSummands n s' ++
                zeroSummands n s' ++ pauliBlock ρ s' .Z))
            (.sum (rhsSummands ρ s' ++ zeroSummands n s' ++
                zeroSummands n s' ++ zeroSummands n s')) := by
    have h := steps_sumMerge_flatMap_pair
      (rhsSummands ρ s' ++ zeroSummands n s' ++ zeroSummands n s') []
      (allPauliStrings n) (allChoices n)
      (fun s ls => coeffSucc ρ .Z s 0 ls)
      (fun s ls => coeffSucc ρ .Z s 1 ls)
      (bodyOf s')
    simpa [pauliBlock, zeroSummands, coeffSucc_ne_I_add ρ (by decide : Pauli.Z ≠ .I),
      List.append_assoc] using h
  -- Step 3: absorb each zeroSummands block into rhsSummands
  let pairs : List ((Fin n → Pauli) × (Fin n → Fin 2)) :=
    (allPauliStrings n).flatMap fun s => (allChoices n).map fun ls => (s, ls)
  have hrhs_pairs :
      rhsSummands ρ s' =
        pairs.map fun p => (coeffTrace ρ p.1 p.2, bodyOf s' p.1 p.2) := by
    simp [pairs, rhsSummands, List.map_flatMap, List.map_map, Function.comp_def]
  have hzero_pairs :
      zeroSummands n s' =
        pairs.map fun p => ((0 : ℝ), bodyOf s' p.1 p.2) := by
    simp [pairs, zeroSummands, List.map_flatMap, List.map_map, Function.comp_def]
  have habsorb : ∀ suff : List (ℝ × Term),
      Steps (.sum (rhsSummands ρ s' ++ zeroSummands n s' ++ suff))
            (.sum (rhsSummands ρ s' ++ suff)) := by
    intro suff
    rw [hrhs_pairs, hzero_pairs]
    have h := steps_sumMerge_zip_add [] suff pairs
      (fun p => coeffTrace ρ p.1 p.2)
      (fun _ => (0 : ℝ))
      (fun p => bodyOf s' p.1 p.2)
    simpa [add_zero] using h
  have hA1 := habsorb (zeroSummands n s' ++ zeroSummands n s')
  have hA2 := habsorb (zeroSummands n s')
  have hA3 := habsorb []
  have hA1' :
      Steps (.sum (rhsSummands ρ s' ++ zeroSummands n s' ++
                zeroSummands n s' ++ zeroSummands n s'))
            (.sum (rhsSummands ρ s' ++ zeroSummands n s' ++ zeroSummands n s')) := by
    simpa [List.append_assoc] using hA1
  have hA3' :
      Steps (.sum (rhsSummands ρ s' ++ zeroSummands n s'))
            (.sum (rhsSummands ρ s')) := by
    simpa using hA3
  exact hI.trans (hX.trans (hY.trans (hZ.trans (hA1'.trans (hA2.trans hA3')))))

/-- Proposition 5.1 (de Bruijn lifted-body form): discarding the first qubit in
`let x^{⊗(n+1)} = ρ in lift s'` is joinable with
`let y^{⊗n} = tr_1(ρ) in s'`. -/
theorem discard_as_partial_trace_lift {n : Nat} (ρ : Op (n + 1)) (s' : Term) :
    Join (.qlet (n + 1) (.dens (n + 1) ρ) (Term.lift s'))
         (.qlet n (.dens n (partialTrace1 ρ)) s') := by
  refine ⟨.sum (rhsSummands ρ s'), ?_, ?_⟩
  · have h1 := Step.qletDens (n + 1) ρ (Term.lift s')
    rw [lhsSummands_eq_blocks] at h1
    exact Relation.ReflTransGen.head h1 (steps_lhs_to_rhsSummands ρ s')
  · have h2 := Step.qletDens n (partialTrace1 ρ) s'
    rw [rhsSummands_eq] at h2
    exact Relation.ReflTransGen.single h2

/-- Proposition 5.1 (Discard as Partial Trace), Section 5.1 of arXiv:2608.29380:
if `ρ` is an `(n + 1)`-qubit density matrix and `s` is typed without the
first qubit variable (`Ctx.cons none Γ ⊢ s : A`), then
`let x^{⊗(n+1)} = ρ in s ↓ let y^{⊗n} = tr_1(ρ) in s[y_1/x_2, ..., y_n/x_{n+1}]`. -/
theorem proposition_5_1 {n : Nat} {Γ : Ctx} {A : Ty}
    (ρ : Op (n + 1)) (_hρ : IsDensity ρ)
    {s : Term} (hs : Typing (Ctx.cons none Γ) s A) :
    Join (.qlet (n + 1) (.dens (n + 1) ρ) s)
         (.qlet n (.dens n (partialTrace1 ρ)) (Term.rename Nat.pred s)) := by
  have hlift := lift_rename_pred_of_typing hs
  conv_lhs => rw [hlift]
  exact discard_as_partial_trace_lift ρ (Term.rename Nat.pred s)

/-! ### Example 5.2: Discard on the Bell state computes `I / 2` -/

private lemma combinedMatrix_one (σ : Op 1) : combinedMatrix 1 [σ] = σ := by
  simp only [combinedMatrix, List.length_singleton, ↓reduceDIte, kronFun, castSuccOp]
  ext i j
  simp only [castOp_apply, kronOp_apply]
  have h1 : (prodIndexEquiv 1 0).symm (i.cast (succPow 0)) = (i, 0) := by
    apply Prod.ext
    · apply Fin.ext
      simp [prodIndexEquiv]
    · apply Fin.ext
      simp [prodIndexEquiv]
  have h2 : (prodIndexEquiv 1 0).symm (j.cast (succPow 0)) = (j, 0) := by
    apply Prod.ext
    · apply Fin.ext
      simp [prodIndexEquiv]
    · apply Fin.ext
      simp [prodIndexEquiv]
  rw [h1, h2]
  simp

private lemma rhsSummands_var0 {ρ : Op 2} :
    rhsSummands ρ (.var 0) =
      ((combinedDecomposition 1 (partialTrace1 ρ)).map fun p =>
          (p.1, p.2.getD 0 (maximallyMixed 1))).map
        fun q => (q.1, Term.dens 1 q.2) := by
  rw [← rhsSummands_eq]
  rw [List.map_map]
  refine List.map_congr_left fun p hp => ?_
  have hlen : p.2.length = 1 := combinedDecomposition_factors_length hp
  cases h2 : p.2 with
  | nil => simp [h2] at hlen
  | cons σ tl =>
      cases tl with
      | nil => simp [h2, Term.subst, Term.substMany]
      | cons _ _ => simp [h2] at hlen

private lemma weightedSum_one_decomposition (σ : Op 1) (hσ : σ.IsHermitian) :
    weightedSum ((combinedDecomposition 1 σ).map fun p =>
        (p.1, p.2.getD 0 (maximallyMixed 1))) = σ := by
  conv_rhs => rw [← reconstructed_eq 1 hσ]
  unfold weightedSum reconstructed
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  have hlen : p.2.length = 1 := combinedDecomposition_factors_length hp
  cases h2 : p.2 with
  | nil => simp [h2] at hlen
  | cons τ tl =>
      cases tl with
      | nil => simp [h2, combinedMatrix_one]
      | cons _ _ => simp [h2] at hlen

/-- Example 5.2: `let x^{⊗2} = β_00 in x_2` reduces to `tr_1(β_00) = I / 2`. -/
theorem example_5_2 :
    Steps (.qlet 2 (.dens 2 bell00) (.var 1)) (.dens 1 (maximallyMixed 1)) := by
  have hvar : Term.lift (.var 0) = .var 1 := rfl
  have h1 : Steps (.qlet 2 (.dens 2 bell00) (.var 1))
      (.sum (rhsSummands bell00 (.var 0))) := by
    have hq := Step.qletDens 2 bell00 (.var 1)
    rw [← hvar, lhsSummands_eq_blocks] at hq
    exact Relation.ReflTransGen.head hq (steps_lhs_to_rhsSummands bell00 (.var 0))
  have hcollapse :
      Step (.sum (rhsSummands bell00 (.var 0)))
           (.dens 1 (weightedSum ((combinedDecomposition 1 (partialTrace1 bell00)).map fun p =>
              (p.1, p.2.getD 0 (maximallyMixed 1))))) := by
    rw [rhsSummands_var0]
    exact Step.sumDens _
  have hmat :
      weightedSum ((combinedDecomposition 1 (partialTrace1 bell00)).map fun p =>
          (p.1, p.2.getD 0 (maximallyMixed 1))) =
        maximallyMixed 1 := by
    rw [weightedSum_one_decomposition _ (isDensity_partialTrace1 isDensity_bell00).1,
      example_5_1]
  rw [hmat] at hcollapse
  exact h1.tail hcollapse

/-- Example 5.2 stated directly in terms of `tr_1(β_00)`. -/
theorem example_5_2_partialTrace1 :
    Steps (.qlet 2 (.dens 2 bell00) (.var 1)) (.dens 1 (partialTrace1 bell00)) := by
  rw [example_5_1]
  exact example_5_2

/-- Joinability instance of Proposition 5.1 for Example 5.2. -/
theorem example_5_2_join :
    Join (.qlet 2 (.dens 2 bell00) (.var 1))
         (.qlet 1 (.dens 1 (partialTrace1 bell00)) (.var 0)) :=
  discard_as_partial_trace_lift (n := 1) bell00 (.var 0)

end LambdaRhoCirc
