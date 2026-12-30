module

public import LambdaRhoCirc.Semantics.SubjectReduction

/-!
# Progress

Theorem 5.2 of arXiv:2608.29380, following Appendix C.3. The argument is
the open-term form: a well-typed term is a value, reduces, or contains a
free index and does not reduce.

Sums are lists. A nested sum is a different term from its flattening.
Table 2 has no flattening rule. The paper treats `∑` as associative, so a
nested sum and its flattening are the same term in that reading. The
proof below uses the list reading. A well-typed sum of type `n` is never
a value, and a nested sum reduces by congruence when an inner summand
reduces. The closed theorem does not need a flattening rule.
-/

@[expose] public section

open Classical

namespace LambdaRhoCirc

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

/-- The term contains a free index. -/
def HasFree (t : Term) : Prop :=
  ∃ i, Free i t

lemma hasFree_appL {fn arg : Term} (h : HasFree fn) : HasFree (.app fn arg) :=
  let ⟨i, hi⟩ := h; ⟨i, .appL hi⟩

lemma hasFree_unitary {m : Nat} {U : Op m} {t : Term} (h : HasFree t) :
    HasFree (.unitary m U t) :=
  let ⟨i, hi⟩ := h; ⟨i, .unitary hi⟩

lemma hasFree_meas {m : Nat} {t : Term} (h : HasFree t) : HasFree (.meas m t) :=
  let ⟨i, hi⟩ := h; ⟨i, .meas hi⟩

lemma hasFree_tensorL {t r : Term} (h : HasFree t) : HasFree (.tensor t r) :=
  let ⟨i, hi⟩ := h; ⟨i, .tensorL hi⟩

lemma hasFree_tensorR {t r : Term} (h : HasFree r) : HasFree (.tensor t r) :=
  let ⟨i, hi⟩ := h; ⟨i, .tensorR hi⟩

lemma hasFree_sum {xs : List (ℝ × Term)} {p : ℝ × Term} (hp : p ∈ xs)
    (h : HasFree p.2) : HasFree (.sum xs) :=
  let ⟨i, hi⟩ := h; ⟨i, .sum hp hi⟩

lemma hasFree_letcase {m : Nat} {scrut : Term} {branches : List Term}
    (h : HasFree scrut) : HasFree (.letcase m scrut branches) :=
  let ⟨i, hi⟩ := h; ⟨i, .letcaseScrut hi⟩

lemma hasFree_qlet {n : Nat} {src body : Term} (h : HasFree src) :
    HasFree (.qlet n src body) :=
  let ⟨i, hi⟩ := h; ⟨i, .qletSrc hi⟩

lemma size_le_of_lt {a b k : Nat} (hlt : a < b) (hle : b ≤ k + 1) : a ≤ k :=
  Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hle)

lemma typing_free_le : ∀ k : Nat, ∀ {Γ : Ctx} {t : Term} {A : Ty},
    Term.size t ≤ k → Typing Γ t A → ∀ i, Free i t → Γ i ≠ none := by
  intro k
  induction k with
  | zero =>
      intro Γ t A hsz _ i _
      have := Term.size_pos t
      omega
  | succ k ih =>
      intro Γ t A hsz ht i hi
      cases hi with
      | var =>
          cases ht with
          | ax h => simp [h]
      | @lam A B body i hfree =>
          cases ht with
          | lolliI hbody =>
              have hsz' : Term.size body ≤ k :=
                size_le_of_lt (Term.size_lt_lam A B body) hsz
              have := ih hsz' hbody (i + 1) hfree
              simpa [Ctx.cons_succ] using this
      | @appL fn arg i hfree =>
          obtain ⟨Γ1, Γ2, _, hs, hfn, _⟩ := typing_app_inv ht
          have hsz' : Term.size fn ≤ k :=
            size_le_of_lt (Term.size_lt_appL fn arg) hsz
          have hΓ1 := ih hsz' hfn i hfree
          intro hnone
          cases hs i with
          | inl h => exact hΓ1 (by simp [h.1, hnone])
          | inr h => exact hΓ1 (by simp [h.2])
      | @appR fn arg i hfree =>
          obtain ⟨Γ1, Γ2, _, hs, _, harg⟩ := typing_app_inv ht
          have hsz' : Term.size arg ≤ k :=
            size_le_of_lt (Term.size_lt_appR fn arg) hsz
          have hΓ2 := ih hsz' harg i hfree
          intro hnone
          cases hs i with
          | inl h => exact hΓ2 (by simp [h.2])
          | inr h => exact hΓ2 (by simp [h.1, hnone])
      | @unitary m U t i hfree =>
          obtain ⟨_, _, _, _, hsub⟩ := typing_unitary_inv ht
          have hsz' : Term.size t ≤ k :=
            size_le_of_lt (Term.size_lt_unitary m U t) hsz
          exact ih hsz' hsub i hfree
      | @meas m t i hfree =>
          obtain ⟨_, _, _, hsub⟩ := typing_meas_inv ht
          have hsz' : Term.size t ≤ k :=
            size_le_of_lt (Term.size_lt_meas m t) hsz
          exact ih hsz' hsub i hfree
      | @tensorL t r i hfree =>
          obtain ⟨Γ1, Γ2, _, _, _, hs, hleft, _⟩ := typing_tensor_inv ht
          have hsz' : Term.size t ≤ k :=
            size_le_of_lt (Term.size_lt_tensorL t r) hsz
          have hΓ1 := ih hsz' hleft i hfree
          intro hnone
          cases hs i with
          | inl h => exact hΓ1 (by simp [h.1, hnone])
          | inr h => exact hΓ1 (by simp [h.2])
      | @tensorR t r i hfree =>
          obtain ⟨Γ1, Γ2, _, _, _, hs, _, hright⟩ := typing_tensor_inv ht
          have hsz' : Term.size r ≤ k :=
            size_le_of_lt (Term.size_lt_tensorR t r) hsz
          have hΓ2 := ih hsz' hright i hfree
          intro hnone
          cases hs i with
          | inl h => exact hΓ2 (by simp [h.2])
          | inr h => exact hΓ2 (by simp [h.1, hnone])
      | @sum xs p i hp hfree =>
          obtain ⟨_, _, hall⟩ := typing_sum_inv ht
          have hsz' : Term.size p.2 ≤ k :=
            size_le_of_lt (Term.size_lt_sum hp) hsz
          exact ih hsz' (hall _ hp) i hfree
      | @letcaseScrut m scrut branches i hfree =>
          obtain ⟨_, _, _, hsub⟩ := typing_letcase_inv ht
          have hsz' : Term.size scrut ≤ k :=
            size_le_of_lt (Term.size_lt_letcase_scrut m scrut branches) hsz
          exact ih hsz' hsub i hfree
      | @letcaseBranch m scrut branches b i hb hfree =>
          obtain ⟨_, _, hbr, _⟩ := typing_letcase_inv ht
          have hsz' : Term.size b ≤ k :=
            size_le_of_lt (Term.size_lt_letcase_branch hb) hsz
          have hsingle := ih hsz' (hbr _ hb) (i + 1) hfree
          cases i with
          | zero =>
              simp [Ctx.single, Ctx.cons_succ, Ctx.empty] at hsingle
          | succ i =>
              simp [Ctx.single, Ctx.cons_succ, Ctx.empty] at hsingle
      | @qletSrc n src body i hfree =>
          obtain ⟨Γ1, Γ2, hs, hsrc, _⟩ := typing_qlet_inv ht
          have hsz' : Term.size src ≤ k :=
            size_le_of_lt (Term.size_lt_qlet_src n src body) hsz
          have hΓ1 := ih hsz' hsrc i hfree
          intro hnone
          cases hs i with
          | inl h => exact hΓ1 (by simp [h.1, hnone])
          | inr h => exact hΓ1 (by simp [h.2])
      | @qletBody n src body i hfree =>
          obtain ⟨Γ1, Γ2, hs, _, hbody⟩ := typing_qlet_inv ht
          have hsz' : Term.size body ≤ k :=
            size_le_of_lt (Term.size_lt_qlet_body n src body) hsz
          have hctx := ih hsz' hbody (i + n) hfree
          have hge : n ≤ i + n := Nat.le_add_left n i
          have hΓ2 : Γ2 i ≠ none := by
            simpa [Ctx.consN_of_ge hge, Nat.add_sub_cancel] using hctx
          intro hnone
          cases hs i with
          | inl h => exact hΓ2 (by simp [h.2])
          | inr h => exact hΓ2 (by simp [h.1, hnone])

lemma typing_free {Γ : Ctx} {t : Term} {A : Ty} (ht : Typing Γ t A) {i : Nat}
    (hi : Free i t) : Γ i ≠ none :=
  typing_free_le (Term.size t) (Nat.le_refl _) ht i hi

lemma typing_empty_no_free {t : Term} {A : Ty} (ht : Typing Ctx.empty t A) :
    ¬ HasFree t := by
  intro ⟨i, hi⟩
  exact typing_free ht hi (by simp [Ctx.empty])

lemma hatValue_cases {t : Term} (hv : HatValue t) :
    (∃ A B body, t = .lam A B body) ∨
      (∃ m n, ∃ ρ : Op n, t = .meas m (.dens n ρ)) ∨
      (∃ xs, t = .sum xs ∧ xs ≠ [] ∧ (∀ p ∈ xs, HatValue p.2) ∧
        (xs.map Prod.snd).Nodup) := by
  cases hv with
  | lam A B body => exact Or.inl ⟨A, B, body, rfl⟩
  | measDens m n ρ => exact Or.inr (Or.inl ⟨m, n, ρ, rfl⟩)
  | @sum xs hne hall hnodup =>
      exact Or.inr (Or.inr ⟨xs, rfl, hne, hall, hnodup⟩)

lemma value_cases {t : Term} (hv : Value t) :
    HatValue t ∨ ∃ n, ∃ ρ : Op n, t = .dens n ρ := by
  cases hv with
  | hat hh => exact Or.inl hh
  | dens n ρ => exact Or.inr ⟨n, ρ, rfl⟩

lemma hatValue_not_dens_le : ∀ k : Nat, ∀ {Γ : Ctx} {t : Term} {n : Nat},
    Term.size t ≤ k → HatValue t → Typing Γ t (.dens n) → False := by
  intro k
  induction k with
  | zero =>
      intro Γ t n hsz _ _
      have := Term.size_pos t
      omega
  | succ k ih =>
      intro Γ t n hsz hv ht
      cases hatValue_cases hv with
      | inl hlam =>
          obtain ⟨A, B, body, rfl⟩ := hlam
          cases ht
      | inr hrest =>
          cases hrest with
          | inl hmeas =>
              obtain ⟨m, n', ρ, rfl⟩ := hmeas
              cases ht
          | inr hsum =>
              obtain ⟨xs, rfl, hne, hall, _⟩ := hsum
              obtain ⟨_, _, hty⟩ := typing_sum_inv ht
              cases xs with
              | nil => exact hne rfl
              | cons p ps =>
                  have hsz' : Term.size p.2 ≤ k :=
                    size_le_of_lt (Term.size_lt_sum (by simp)) hsz
                  exact ih hsz' (hall p (by simp)) (hty p (by simp))

lemma hatValue_not_dens {Γ : Ctx} {t : Term} {n : Nat}
    (hv : HatValue t) (ht : Typing Γ t (.dens n)) : False :=
  hatValue_not_dens_le (Term.size t) (Nat.le_refl _) hv ht

lemma value_dens_inv {Γ : Ctx} {t : Term} {n : Nat}
    (hv : Value t) (ht : Typing Γ t (.dens n)) :
    ∃ ρ, t = .dens n ρ := by
  cases value_cases hv with
  | inl hh => exact (hatValue_not_dens hh ht).elim
  | inr hdens =>
      obtain ⟨n', ρ, rfl⟩ := hdens
      obtain ⟨hty, _⟩ := typing_dens_inv ht
      cases hty
      exact ⟨ρ, rfl⟩

lemma value_meas_hat {Γ : Ctx} {t : Term} {m n : Nat}
    (hv : Value t) (ht : Typing Γ t (.meas m n)) : HatValue t := by
  cases value_cases hv with
  | inl hh => exact hh
  | inr hdens =>
      obtain ⟨n', ρ, rfl⟩ := hdens
      obtain ⟨hty, _⟩ := typing_dens_inv ht
      cases hty

lemma value_lolli_hat {Γ : Ctx} {t : Term} {A B : Ty}
    (hv : Value t) (ht : Typing Γ t (.lolli A B)) : HatValue t := by
  cases value_cases hv with
  | inl hh => exact hh
  | inr hdens =>
      obtain ⟨n, ρ, rfl⟩ := hdens
      obtain ⟨hty, _⟩ := typing_dens_inv ht
      cases hty

lemma dup_of_not_nodup {α : Type*} (xs : List α) (h : ¬ xs.Nodup) :
    ∃ pref mid suff a, xs = pref ++ a :: mid ++ a :: suff := by
  induction xs with
  | nil => exact (h List.nodup_nil).elim
  | cons a as ih =>
      by_cases ha : a ∈ as
      · obtain ⟨pref, suff, has⟩ := List.mem_iff_append.mp ha
        exact ⟨[], pref, suff, a, by simp [has]⟩
      · have htail : ¬ as.Nodup := fun hn => h (List.nodup_cons.mpr ⟨ha, hn⟩)
        obtain ⟨pref, mid, suff, b, hb⟩ := ih htail
        exact ⟨a :: pref, mid, suff, b, by simp [hb]⟩

lemma lift_dup (xs : List (ℝ × Term)) (pref mid suff : List Term) (t : Term)
    (h : xs.map Prod.snd = pref ++ t :: (mid ++ t :: suff)) :
    ∃ pref' mid' suff' p q,
      xs = pref' ++ (p, t) :: mid' ++ (q, t) :: suff' := by
  induction xs generalizing pref with
  | nil =>
      cases pref <;> simp at h
  | cons p ps ih =>
      cases pref with
      | nil =>
          have hp : p.2 = t := (List.cons.inj h).1
          have hrest : ps.map Prod.snd = mid ++ t :: suff := (List.cons.inj h).2
          have hmem : t ∈ ps.map Prod.snd := by
            rw [hrest]
            simp
          obtain ⟨q, hq, hqt⟩ := List.mem_map.mp hmem
          obtain ⟨pref', suff', hps⟩ := List.mem_iff_append.mp hq
          refine ⟨[], pref', suff', p.1, q.1, ?_⟩
          have hp' : p = (p.1, t) := Prod.ext rfl hp
          have hq' : q = (q.1, t) := Prod.ext rfl hqt
          rw [hp', hps, hq']
          simp
      | cons a pref' =>
          have hrest : ps.map Prod.snd = pref' ++ t :: (mid ++ t :: suff) :=
            (List.cons.inj h).2
          obtain ⟨pref2, mid2, suff2, p2, q2, hps⟩ := ih pref' hrest
          exact ⟨p :: pref2, mid2, suff2, p2, q2, by simp [hps]⟩

lemma nodup_or_dup (xs : List (ℝ × Term)) :
    (xs.map Prod.snd).Nodup ∨
      ∃ pref mid suff p q t,
        xs = pref ++ (p, t) :: mid ++ (q, t) :: suff := by
  by_cases hnodup : (xs.map Prod.snd).Nodup
  · exact Or.inl hnodup
  · obtain ⟨pref, mid, suff, t, hsplit⟩ :=
      dup_of_not_nodup (xs.map Prod.snd) hnodup
    obtain ⟨pref', mid', suff', p, q, hxs⟩ :=
      lift_dup xs pref mid suff t (by
        simpa [List.append_assoc, List.cons_append] using hsplit)
    exact Or.inr ⟨pref', mid', suff', p, q, t, hxs⟩

lemma not_nodup_two {α : Type*} (pref mid suff : List α) (a : α) :
    ¬ (pref ++ a :: mid ++ a :: suff).Nodup := by
  induction pref with
  | nil =>
      intro h
      exact (List.nodup_cons.mp h).1 (by simp)
  | cons b pref ih =>
      intro h
      exact ih (List.nodup_cons.mp h).2

lemma step_sum_of_dup {xs : List (ℝ × Term)}
    (hdup : ∃ pref mid suff p q t,
      xs = pref ++ (p, t) :: mid ++ (q, t) :: suff) :
    ∃ r, Step (.sum xs) r := by
  obtain ⟨pref, mid, suff, p, q, t, rfl⟩ := hdup
  exact ⟨_, Step.sumMerge pref mid suff p q t⟩

lemma all_dens_or_exists_not {n : Nat} (xs : List (ℝ × Term)) :
    (∀ p ∈ xs, ∃ ρ, p.2 = Term.dens n ρ) ∨
      ∃ p ∈ xs, ∀ ρ, p.2 ≠ Term.dens n ρ := by
  induction xs with
  | nil => exact Or.inl (by simp)
  | cons p ps ih =>
      by_cases hp : ∃ ρ, p.2 = Term.dens n ρ
      · cases ih with
        | inl hall =>
            refine Or.inl ?_
            intro q hq
            simp at hq
            cases hq with
            | inl heq => subst heq; exact hp
            | inr hmem => exact hall q hmem
        | inr hnot =>
            obtain ⟨q, hq, hnq⟩ := hnot
            exact Or.inr ⟨q, by simp [hq], hnq⟩
      · exact Or.inr ⟨p, by simp, fun ρ hρ => hp ⟨ρ, hρ⟩⟩

lemma exists_dens_list {n : Nat} :
    ∀ xs : List (ℝ × Term),
      (∀ p ∈ xs, ∃ ρ, p.2 = Term.dens n ρ) →
        ∃ ys : List (ℝ × Op n),
          xs = ys.map fun p => (p.1, Term.dens n p.2)
  | [], _ => ⟨[], rfl⟩
  | p :: ps, hall => by
      obtain ⟨ρ, hρ⟩ := hall p (by simp)
      obtain ⟨ys, hys⟩ :=
        exists_dens_list ps (fun q hq => hall q (by simp [hq]))
      refine ⟨(p.1, ρ) :: ys, ?_⟩
      have hp : p = (p.1, Term.dens n ρ) := Prod.ext rfl hρ
      rw [hp, hys]
      rfl

lemma step_sumDens_of_all {n : Nat} {xs : List (ℝ × Term)}
    (hall : ∀ p ∈ xs, ∃ ρ, p.2 = Term.dens n ρ) :
    ∃ r, Step (.sum xs) r := by
  obtain ⟨ys, hxs⟩ := exists_dens_list xs hall
  refine ⟨.dens n (weightedSum ys), ?_⟩
  rw [hxs]
  exact Step.sumDens ys

lemma not_step_var (i : Nat) : ¬ ∃ r, Step (.var i) r := by
  intro ⟨_, h⟩; cases h

lemma step_app_inv {fn arg r : Term} (h : Step (.app fn arg) r) :
    (∃ fn', Step fn fn' ∧ r = .app fn' arg) ∨
      (∃ arg', Step arg arg' ∧ r = .app fn arg') ∨
      (∃ A B t, fn = .lam A B t) ∨
      (∃ xs, fn = .sum xs) := by
  cases h with
  | beta A B t _ => exact Or.inr (Or.inr (Or.inl ⟨A, B, t, rfl⟩))
  | sumApp xs _ => exact Or.inr (Or.inr (Or.inr ⟨xs, rfl⟩))
  | appL hstep => exact Or.inl ⟨_, hstep, rfl⟩
  | appR hstep => exact Or.inr (Or.inl ⟨_, hstep, rfl⟩)

lemma step_unitary_inv {m : Nat} {U : Op m} {t r : Term}
    (h : Step (.unitary m U t) r) :
    (∃ t', Step t t') ∨ ∃ n, ∃ ρ : Op n, t = .dens n ρ := by
  cases h with
  | unitaryDens _ _ ρ => exact Or.inr ⟨_, ρ, rfl⟩
  | unitary hstep => exact Or.inl ⟨_, hstep⟩

lemma step_meas_inv {m : Nat} {t r : Term} (h : Step (.meas m t) r) :
    ∃ t', Step t t' := by
  cases h with
  | meas hstep => exact ⟨_, hstep⟩

lemma step_tensor_inv {t r u : Term} (h : Step (.tensor t r) u) :
    (∃ t', Step t t') ∨ (∃ r', Step r r') ∨
      ((∃ n, ∃ ρ : Op n, t = .dens n ρ) ∧
        (∃ m, ∃ σ : Op m, r = .dens m σ)) := by
  cases h with
  | tensorDens ρ σ => exact Or.inr (Or.inr ⟨⟨_, ρ, rfl⟩, ⟨_, σ, rfl⟩⟩)
  | tensorL hstep => exact Or.inl ⟨_, hstep⟩
  | tensorR hstep => exact Or.inr (Or.inl ⟨_, hstep⟩)

lemma step_letcase_inv {m : Nat} {scrut : Term} {branches : List Term}
    {u : Term} (h : Step (.letcase m scrut branches) u) :
    (∃ scrut', Step scrut scrut') ∨
      (∃ n, ∃ ρ : Op n, scrut = .meas m (.dens n ρ)) ∨
      (∃ xs, scrut = .sum xs ∧ ∀ p ∈ xs, HatValue p.2) := by
  cases h with
  | letcaseMeas _ _ _ ρ _ _ => exact Or.inr (Or.inl ⟨_, ρ, rfl⟩)
  | letcaseSum _ xs _ hhat => exact Or.inr (Or.inr ⟨xs, rfl, hhat⟩)
  | letcaseScrut hstep => exact Or.inl ⟨_, hstep⟩

lemma step_qlet_inv {n : Nat} {src body u : Term}
    (h : Step (.qlet n src body) u) :
    (∃ src', Step src src') ∨ ∃ ρ, src = .dens n ρ := by
  cases h with
  | qletDens _ ρ _ => exact Or.inr ⟨ρ, rfl⟩
  | qletSrc hstep => exact Or.inl ⟨_, hstep⟩

lemma step_sum_inv {xs : List (ℝ × Term)} {u : Term} (h : Step (.sum xs) u) :
    (∃ p ∈ xs, ∃ t', Step p.2 t') ∨
      (∃ n, ∃ ys : List (ℝ × Op n),
        xs = ys.map fun p => (p.1, Term.dens n p.2)) ∨
      (∃ p t, ∃ ps : List ℝ, xs = (p, t) :: ps.map fun q => (q, t)) ∨
      (∃ pref mid suff p q t,
        xs = pref ++ (p, t) :: mid ++ (q, t) :: suff) := by
  cases h with
  | sumDens ys => exact Or.inr (Or.inl ⟨_, ys, rfl⟩)
  | sumSame p _ ps =>
      exact Or.inr (Or.inr (Or.inl ⟨p, u, ps, rfl⟩))
  | sumMerge pref mid suff p q t =>
      exact Or.inr (Or.inr (Or.inr ⟨pref, mid, suff, p, q, t, rfl⟩))
  | sumAt pref p suff hstep =>
      rename_i t t'
      refine Or.inl ⟨(p, t), ?_, t', hstep⟩
      simp

lemma hat_measDens_inv {Γ : Ctx} {m n m' n' : Nat} {ρ : Op n'}
    (ht : Typing Γ (.meas m' (.dens n' ρ)) (.meas m n)) :
    m' = m ∧ n' = n := by
  obtain ⟨n0, hty, _, hdens⟩ := typing_meas_inv ht
  obtain ⟨hden, _⟩ := typing_dens_inv hdens
  injection hty with hm hn
  injection hden with hn'
  exact ⟨hm.symm, hn'.symm.trans hn.symm⟩

lemma dens_size_eq {Γ : Ctx} {n n' : Nat} {ρ : Op n'}
    (ht : Typing Γ (.dens n' ρ) (.dens n)) : n' = n := by
  obtain ⟨hty, _⟩ := typing_dens_inv ht
  injection hty with h
  exact h.symm


/-- Open-term progress, Appendix C.3. -/
theorem progress_open {Γ : Ctx} {t : Term} {A : Ty} (ht : Typing Γ t A) :
    Value t ∨ (∃ r, Step t r) ∨ (HasFree t ∧ ¬ ∃ r, Step t r) := by
  induction ht with
  | ax _ =>
      exact Or.inr (Or.inr ⟨⟨_, .var _⟩, not_step_var _⟩)
  | lolliI _ =>
      exact Or.inl (.hat (.lam _ _ _))
  | @lolliE Γ Γ1 Γ2 fn arg A B _ hfn harg ihf iha =>
      by_cases hfnstep : ∃ r, Step fn r
      · obtain ⟨fn', hstep⟩ := hfnstep
        exact Or.inr (Or.inl ⟨_, Step.appL hstep⟩)
      · by_cases hargstep : ∃ r, Step arg r
        · obtain ⟨arg', hstep⟩ := hargstep
          exact Or.inr (Or.inl ⟨_, Step.appR hstep⟩)
        · cases fn with
          | lam A' B' body =>
              exact Or.inr (Or.inl ⟨_, Step.beta A' B' body arg⟩)
          | sum xs =>
              exact Or.inr (Or.inl ⟨_, Step.sumApp xs arg⟩)
          | var i =>
              refine Or.inr (Or.inr ⟨⟨i, .appL (.var i)⟩, ?_⟩)
              intro ⟨r, hstep⟩
              cases step_app_inv hstep with
              | inl h => obtain ⟨_, hs, _⟩ := h; exact hfnstep ⟨_, hs⟩
              | inr h =>
                  cases h with
                  | inl h => obtain ⟨_, hs, _⟩ := h; exact hargstep ⟨_, hs⟩
                  | inr h =>
                      cases h with
                      | inl hlam => obtain ⟨_, _, _, hlam⟩ := hlam; cases hlam
                      | inr hsum => obtain ⟨_, hsum⟩ := hsum; cases hsum
          | app fn' arg' =>
              cases ihf with
              | inl hv =>
                  have := value_lolli_hat hv hfn
                  cases hatValue_cases this with
                  | inl h => obtain ⟨_, _, _, h⟩ := h; cases h
                  | inr h =>
                      cases h with
                      | inl h => obtain ⟨_, _, _, h⟩ := h; cases h
                      | inr h => obtain ⟨_, h, _⟩ := h; cases h
              | inr hrest =>
                  cases hrest with
                  | inl hs => exact (hfnstep hs).elim
                  | inr hfree =>
                      refine Or.inr (Or.inr ⟨hasFree_appL hfree.1, ?_⟩)
                      intro ⟨r, hstep⟩
                      cases step_app_inv hstep with
                      | inl h => obtain ⟨_, hs, _⟩ := h; exact hfnstep ⟨_, hs⟩
                      | inr h =>
                          cases h with
                          | inl h => obtain ⟨_, hs, _⟩ := h; exact hargstep ⟨_, hs⟩
                          | inr h =>
                              cases h with
                              | inl hlam => obtain ⟨_, _, _, hlam⟩ := hlam; cases hlam
                              | inr hsum => obtain ⟨_, hsum⟩ := hsum; cases hsum
          | dens n ρ =>
              obtain ⟨hty, _⟩ := typing_dens_inv hfn
              cases hty
          | unitary m U t =>
              cases ihf with
              | inl hv =>
                  have := value_lolli_hat hv hfn
                  cases hatValue_cases this with
                  | inl h => obtain ⟨_, _, _, h⟩ := h; cases h
                  | inr h =>
                      cases h with
                      | inl h => obtain ⟨_, _, _, h⟩ := h; cases h
                      | inr h => obtain ⟨_, h, _⟩ := h; cases h
              | inr hrest =>
                  cases hrest with
                  | inl hs => exact (hfnstep hs).elim
                  | inr hfree =>
                      refine Or.inr (Or.inr ⟨hasFree_appL hfree.1, ?_⟩)
                      intro ⟨r, hstep⟩
                      cases step_app_inv hstep with
                      | inl h => obtain ⟨_, hs, _⟩ := h; exact hfnstep ⟨_, hs⟩
                      | inr h =>
                          cases h with
                          | inl h => obtain ⟨_, hs, _⟩ := h; exact hargstep ⟨_, hs⟩
                          | inr h =>
                              cases h with
                              | inl hlam => obtain ⟨_, _, _, hlam⟩ := hlam; cases hlam
                              | inr hsum => obtain ⟨_, hsum⟩ := hsum; cases hsum
          | meas m t =>
              obtain ⟨_, hty, _, _⟩ := typing_meas_inv hfn
              cases hty
          | tensor t r =>
              obtain ⟨_, _, _, _, hty, _, _, _⟩ := typing_tensor_inv hfn
              cases hty
          | letcase m scrut branches =>
              cases ihf with
              | inl hv =>
                  have := value_lolli_hat hv hfn
                  cases hatValue_cases this with
                  | inl h => obtain ⟨_, _, _, h⟩ := h; cases h
                  | inr h =>
                      cases h with
                      | inl h => obtain ⟨_, _, _, h⟩ := h; cases h
                      | inr h => obtain ⟨_, h, _⟩ := h; cases h
              | inr hrest =>
                  cases hrest with
                  | inl hs => exact (hfnstep hs).elim
                  | inr hfree =>
                      refine Or.inr (Or.inr ⟨hasFree_appL hfree.1, ?_⟩)
                      intro ⟨r, hstep⟩
                      cases step_app_inv hstep with
                      | inl h => obtain ⟨_, hs, _⟩ := h; exact hfnstep ⟨_, hs⟩
                      | inr h =>
                          cases h with
                          | inl h => obtain ⟨_, hs, _⟩ := h; exact hargstep ⟨_, hs⟩
                          | inr h =>
                              cases h with
                              | inl hlam => obtain ⟨_, _, _, hlam⟩ := hlam; cases hlam
                              | inr hsum => obtain ⟨_, hsum⟩ := hsum; cases hsum
          | qlet n src body =>
              cases ihf with
              | inl hv =>
                  have := value_lolli_hat hv hfn
                  cases hatValue_cases this with
                  | inl h => obtain ⟨_, _, _, h⟩ := h; cases h
                  | inr h =>
                      cases h with
                      | inl h => obtain ⟨_, _, _, h⟩ := h; cases h
                      | inr h => obtain ⟨_, h, _⟩ := h; cases h
              | inr hrest =>
                  cases hrest with
                  | inl hs => exact (hfnstep hs).elim
                  | inr hfree =>
                      refine Or.inr (Or.inr ⟨hasFree_appL hfree.1, ?_⟩)
                      intro ⟨r, hstep⟩
                      cases step_app_inv hstep with
                      | inl h => obtain ⟨_, hs, _⟩ := h; exact hfnstep ⟨_, hs⟩
                      | inr h =>
                          cases h with
                          | inl h => obtain ⟨_, hs, _⟩ := h; exact hargstep ⟨_, hs⟩
                          | inr h =>
                              cases h with
                              | inl hlam => obtain ⟨_, _, _, hlam⟩ := hlam; cases hlam
                              | inr hsum => obtain ⟨_, hsum⟩ := hsum; cases hsum
  | densAx _ =>
      exact Or.inl (.dens _ _)
  | unitary hle _ ht ih =>
      rename_i Γu mu nu Uu tu _
      by_cases hstep : ∃ r, Step tu r
      · obtain ⟨t', hs⟩ := hstep
        exact Or.inr (Or.inl ⟨_, Step.unitary hs⟩)
      · by_cases hv : Value tu
        · obtain ⟨ρ, hρ⟩ := value_dens_inv hv ht
          have hred : Step (.unitary mu Uu tu)
              (.dens nu (evolve (padRight hle Uu) ρ)) := by
            rw [hρ]
            exact Step.unitaryDens hle Uu ρ
          exact Or.inr (Or.inl ⟨_, hred⟩)
        · cases ih with
          | inl hv' => exact (hv hv').elim
          | inr hrest =>
              cases hrest with
              | inl hs => exact (hstep hs).elim
              | inr hfree =>
                  refine Or.inr (Or.inr ⟨hasFree_unitary hfree.1, ?_⟩)
                  intro ⟨r, hs⟩
                  cases step_unitary_inv hs with
                  | inl h => obtain ⟨_, ht'⟩ := h; exact hstep ⟨_, ht'⟩
                  | inr hdens =>
                      obtain ⟨n', ρ, hρ⟩ := hdens
                      exact hv (by rw [hρ]; exact .dens n' ρ)
  | @meas Γ m n t hle ht ih =>
      by_cases hstep : ∃ r, Step t r
      · obtain ⟨t', hs⟩ := hstep
        exact Or.inr (Or.inl ⟨_, Step.meas hs⟩)
      · cases ih with
        | inl hv =>
            obtain ⟨ρ, hρ⟩ := value_dens_inv hv ht
            subst hρ
            exact Or.inl (.hat (.measDens _ _ _))
        | inr hrest =>
            cases hrest with
            | inl hs => exact (hstep hs).elim
            | inr hfree =>
                refine Or.inr (Or.inr ⟨hasFree_meas hfree.1, ?_⟩)
                intro ⟨r, hs⟩
                obtain ⟨_, ht'⟩ := step_meas_inv hs
                exact hstep ⟨_, ht'⟩
  | @tensor Γ Γ1 Γ2 t r n m _ ht hr ih1 ih2 =>
      by_cases hleft : ∃ u, Step t u
      · obtain ⟨t', hs⟩ := hleft
        exact Or.inr (Or.inl ⟨_, Step.tensorL hs⟩)
      · by_cases hright : ∃ u, Step r u
        · obtain ⟨r', hs⟩ := hright
          exact Or.inr (Or.inl ⟨_, Step.tensorR hs⟩)
        · by_cases hv1 : Value t
          · by_cases hv2 : Value r
            · obtain ⟨ρ, hρ⟩ := value_dens_inv hv1 ht
              obtain ⟨σ, hσ⟩ := value_dens_inv hv2 hr
              have hred : Step (.tensor t r) (.dens (n + m) (kronOp ρ σ)) := by
                rw [hρ, hσ]
                exact Step.tensorDens ρ σ
              exact Or.inr (Or.inl ⟨_, hred⟩)
            · cases ih2 with
              | inl hv => exact (hv2 hv).elim
              | inr hrest =>
                  cases hrest with
                  | inl hs => exact (hright hs).elim
                  | inr hfree =>
                      refine Or.inr (Or.inr ⟨hasFree_tensorR hfree.1, ?_⟩)
                      intro ⟨u, hs⟩
                      cases step_tensor_inv hs with
                      | inl h => obtain ⟨_, ht'⟩ := h; exact hleft ⟨_, ht'⟩
                      | inr h =>
                          cases h with
                          | inl h => obtain ⟨_, hr'⟩ := h; exact hright ⟨_, hr'⟩
                          | inr hdens =>
                              obtain ⟨_, ⟨m', σ, hr'⟩⟩ := hdens
                              exact hv2 (by rw [hr']; exact .dens m' σ)
          · cases ih1 with
            | inl hv => exact (hv1 hv).elim
            | inr hrest =>
                cases hrest with
                | inl hs => exact (hleft hs).elim
                | inr hfree =>
                    refine Or.inr (Or.inr ⟨hasFree_tensorL hfree.1, ?_⟩)
                    intro ⟨u, hs⟩
                    cases step_tensor_inv hs with
                    | inl h => obtain ⟨_, ht'⟩ := h; exact hleft ⟨_, ht'⟩
                    | inr h =>
                        cases h with
                        | inl h => obtain ⟨_, hr'⟩ := h; exact hright ⟨_, hr'⟩
                        | inr hdens =>
                            obtain ⟨⟨n', ρ, ht'⟩, _⟩ := hdens
                            exact hv1 (by rw [ht']; exact .dens n' ρ)
  | letcase hlen _ hscr _ ih =>
      rename_i Γl ml nl scrut branches Al _ _
      by_cases hstep : ∃ r, Step scrut r
      · obtain ⟨scrut', hs⟩ := hstep
        exact Or.inr (Or.inl ⟨_, Step.letcaseScrut hs⟩)
      · by_cases hv : Value scrut
        · have hhat := value_meas_hat hv hscr
          cases hatValue_cases hhat with
          | inl hlam =>
              obtain ⟨A, B, body, hscrut⟩ := hlam
              have hscr' : Typing Γl (.lam A B body) (.meas ml nl) := by
                simpa [hscrut] using hscr
              cases hscr'
          | inr hrest =>
              cases hrest with
              | inl hmeas =>
                  obtain ⟨m', n', ρ, hscrut⟩ := hmeas
                  have hscr' : Typing Γl (.meas m' (.dens n' ρ)) (.meas ml nl) := by
                    simpa [hscrut] using hscr
                  obtain ⟨hm, hn⟩ := hat_measDens_inv hscr'
                  obtain ⟨n0, hty, hle, _⟩ := typing_meas_inv hscr'
                  have hred : ∃ r, Step (.letcase ml scrut branches) r := by
                    rw [hscrut]
                    cases hm; cases hn
                    injection hty with _ hn0
                    cases hn0
                    exact ⟨_, Step.letcaseMeas ml nl hle ρ branches hlen⟩
                  exact Or.inr (Or.inl hred)
              | inr hsum =>
                  obtain ⟨xs, hscrut, _, hall, _⟩ := hsum
                  have hred : ∃ r, Step (.letcase ml scrut branches) r := by
                    rw [hscrut]
                    exact ⟨_, Step.letcaseSum ml xs branches hall⟩
                  exact Or.inr (Or.inl hred)
        · cases ih with
          | inl hv' => exact (hv hv').elim
          | inr hrest =>
              cases hrest with
              | inl hs => exact (hstep hs).elim
              | inr hfree =>
                  refine Or.inr (Or.inr ⟨hasFree_letcase hfree.1, ?_⟩)
                  intro ⟨u, hs⟩
                  cases step_letcase_inv hs with
                  | inl h => obtain ⟨_, hs'⟩ := h; exact hstep ⟨_, hs'⟩
                  | inr h =>
                      cases h with
                      | inl hmeas =>
                          obtain ⟨n', ρ, hscrut⟩ := hmeas
                          exact hv (by
                            rw [hscrut]
                            exact .hat (.measDens ml n' ρ))
                      | inr hsum =>
                          obtain ⟨xs, hscrut, hall⟩ := hsum
                          -- a sum of hat-values need not be a hat-value if it
                          -- repeats a summand, but letcaseSum only needs the
                          -- hat-value premise, and that premise makes the
                          -- scrutinee reduce. The no-step hypothesis rules
                          -- this out only if the scrutinee itself steps.
                          -- letcaseSum is a step of the letcase, not of the
                          -- scrutinee. If the scrutinee is a sum of hat-values
                          -- and does not step, it is a value when the summands
                          -- are pairwise distinct. If they are not distinct,
                          -- sumMerge applies, so the scrutinee steps.
                          cases nodup_or_dup xs with
                          | inr hdup =>
                              have hstepSum : ∃ r, Step (.sum xs) r :=
                                step_sum_of_dup hdup
                              exact hstep (by simpa [hscrut] using hstepSum)
                          | inl hnodup =>
                              have hne : xs ≠ [] := by
                                intro hnil
                                have hscrSum : Typing Γl (.sum xs) (.meas ml nl) := by
                                  simpa [hscrut] using hscr
                                obtain ⟨hne', _, _⟩ := typing_sum_inv hscrSum
                                exact hne' hnil
                              exact hv (by
                                rw [hscrut]
                                exact .hat (.sum hne hall hnodup))
  | @sum Γ xs A hne _ hall ih =>
      by_cases hval : Value (.sum xs)
      · exact Or.inl hval
      · cases nodup_or_dup xs with
        | inr hdup => exact Or.inr (Or.inl (step_sum_of_dup hdup))
        | inl hnodup =>
            cases xs with
            | nil => exact (hne rfl).elim
            | cons p ps =>
                cases ps with
                | nil =>
                    exact Or.inr (Or.inl ⟨p.2, Step.sumSame p.1 p.2 []⟩)
                | cons q qs =>
                    by_cases hsome : ∃ r ∈ (p :: q :: qs), ∃ t', Step r.2 t'
                    · obtain ⟨r, hr, t', hs⟩ := hsome
                      obtain ⟨pref, suff, hxs⟩ := List.mem_iff_append.mp hr
                      have hred : ∃ u, Step (.sum (p :: q :: qs)) u := by
                        rw [hxs]
                        exact ⟨_, Step.sumAt pref r.1 suff hs⟩
                      exact Or.inr (Or.inl hred)
                    · have hnostep : ∀ r ∈ (p :: q :: qs), ¬ ∃ t', Step r.2 t' :=
                        fun r hr hs => hsome ⟨r, hr, hs⟩
                      by_cases hnv : ∃ r ∈ (p :: q :: qs), ¬ Value r.2
                      · obtain ⟨r, hr, hnr⟩ := hnv
                        cases ih r hr with
                        | inl hv => exact (hnr hv).elim
                        | inr hrest =>
                            cases hrest with
                            | inl hs => exact (hnostep r hr hs).elim
                            | inr hfree =>
                                refine Or.inr (Or.inr ⟨hasFree_sum hr hfree.1, ?_⟩)
                                intro ⟨u, hs⟩
                                cases step_sum_inv hs with
                                | inl hred =>
                                    obtain ⟨s, hsmem, t', hst⟩ := hred
                                    exact hnostep s hsmem ⟨t', hst⟩
                                | inr hrest2 =>
                                    cases hrest2 with
                                    | inl hdens =>
                                        obtain ⟨n, ys, hys⟩ := hdens
                                        have hr' : r ∈ ys.map fun s =>
                                            (s.1, Term.dens n s.2) := by
                                          simpa [hys] using hr
                                        obtain ⟨s, _, hsnd⟩ := List.mem_map.mp hr'
                                        exact hnr (by rw [← hsnd]; exact .dens n s.2)
                                    | inr hrest3 =>
                                        cases hrest3 with
                                        | inl hsame =>
                                            obtain ⟨c, t, cs, hsame⟩ := hsame
                                            have hallEq : ∀ s ∈ (p :: q :: qs), s.2 = t := by
                                              intro s hs
                                              rw [hsame] at hs
                                              cases hs with
                                              | head => rfl
                                              | tail _ hs =>
                                                  obtain ⟨c', _, hc⟩ := List.mem_map.mp hs
                                                  exact (congrArg Prod.snd hc).symm
                                            have hpq : p.2 = q.2 :=
                                              (hallEq p (by simp)).trans
                                                (hallEq q (by simp)).symm
                                            have hmem : q.2 ∈ (q :: qs).map Prod.snd := by
                                              simp
                                            have hmem' : p.2 ∈ (q :: qs).map Prod.snd := by
                                              rw [hpq]
                                              simp
                                            exact (List.nodup_cons.mp hnodup).1 hmem'
                                        | inr hmerge =>
                                            obtain ⟨pref, mid, suff, c, d, t, hxs⟩ := hmerge
                                            have : ¬ ((p :: q :: qs).map Prod.snd).Nodup := by
                                              rw [hxs]
                                              simpa [List.map_append] using
                                                not_nodup_two (pref.map Prod.snd)
                                                  (mid.map Prod.snd) (suff.map Prod.snd) t
                                            exact this hnodup
                      · have hallv : ∀ r ∈ (p :: q :: qs), Value r.2 := by
                          intro r hr
                          by_contra hnr
                          exact hnv ⟨r, hr, hnr⟩
                        cases A with
                        | dens n =>
                            cases all_dens_or_exists_not (n := n) (p :: q :: qs) with
                            | inl halld =>
                                exact Or.inr (Or.inl (step_sumDens_of_all halld))
                            | inr hnot =>
                                obtain ⟨r, hr, hnd⟩ := hnot
                                obtain ⟨ρ, hρ⟩ :=
                                  value_dens_inv (hallv r hr) (hall r hr)
                                exact (hnd ρ hρ).elim
                        | meas m n =>
                            have hhat : ∀ r ∈ (p :: q :: qs), HatValue r.2 :=
                              fun r hr => value_meas_hat (hallv r hr) (hall r hr)
                            exact (hval (.hat (.sum (by simp) hhat hnodup))).elim
                        | lolli B C =>
                            have hhat : ∀ r ∈ (p :: q :: qs), HatValue r.2 :=
                              fun r hr => value_lolli_hat (hallv r hr) (hall r hr)
                            exact (hval (.hat (.sum (by simp) hhat hnodup))).elim
  | @qlet Γ Γ1 Γ2 n src body A _ hsrc _ ih _ =>
      by_cases hstep : ∃ r, Step src r
      · obtain ⟨src', hs⟩ := hstep
        exact Or.inr (Or.inl ⟨_, Step.qletSrc hs⟩)
      · by_cases hv : Value src
        · obtain ⟨ρ, hρ⟩ := value_dens_inv hv hsrc
          have hred : ∃ r, Step (.qlet n src body) r := by
            rw [hρ]
            exact ⟨_, Step.qletDens n ρ body⟩
          exact Or.inr (Or.inl hred)
        · cases ih with
          | inl hv' => exact (hv hv').elim
          | inr hrest =>
              cases hrest with
              | inl hs => exact (hstep hs).elim
              | inr hfree =>
                  refine Or.inr (Or.inr ⟨hasFree_qlet hfree.1, ?_⟩)
                  intro ⟨u, hs⟩
                  cases step_qlet_inv hs with
                  | inl h => obtain ⟨_, hs'⟩ := h; exact hstep ⟨_, hs'⟩
                  | inr hdens =>
                      obtain ⟨ρ, hρ⟩ := hdens
                      exact hv (by rw [hρ]; exact .dens n ρ)

/-- Theorem 5.2. A closed well-typed term is a value or reduces. -/
theorem progress {t : Term} {A : Ty} (ht : Typing Ctx.empty t A) :
    Value t ∨ ∃ r, Step t r := by
  cases progress_open ht with
  | inl hv => exact Or.inl hv
  | inr h =>
      cases h with
      | inl hstep => exact Or.inr hstep
      | inr hfree => exact (typing_empty_no_free ht hfree.1).elim

end LambdaRhoCirc
