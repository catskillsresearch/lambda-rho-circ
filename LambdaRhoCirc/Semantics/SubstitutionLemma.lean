module

public import LambdaRhoCirc.Semantics.Typing

/-!
# Renaming and substitution lemmas

Appendix C.1 of arXiv:2608.29380 is proved here for the de Bruijn
presentation. Renaming is injective on used indices. Substitution assigns
each used source variable a resource context contained in the target
context; distinct used variables receive disjoint resources. Both
invariants are stable under binders and under context splits, so the
proofs induct on the typing derivation in the same way as weakening.

The concrete instances needed by Subject Reduction are beta substitution
and the simultaneous substitution of `n` closed terms for the `n` binders
of `let`. A closed substitution into a `letcase^∘` branch is the beta
instance with an empty left context.
-/

@[expose] public section

open Classical

namespace LambdaRhoCirc

/-- Two contexts never use the same slot. -/
def Disjoint (Γ Δ : Ctx) : Prop :=
  ∀ i, Γ i = none ∨ Δ i = none

lemma Split.left_used {Γ Γ1 Γ2 : Ctx} (hs : Split Γ Γ1 Γ2) {i : Nat}
    (hi : Γ1 i ≠ none) : Γ1 i = Γ i ∧ Γ2 i = none := by
  cases hs i with
  | inl h => exact h
  | inr h => exact (hi h.2).elim

lemma Split.right_used {Γ Γ1 Γ2 : Ctx} (hs : Split Γ Γ1 Γ2) {i : Nat}
    (hi : Γ2 i ≠ none) : Γ2 i = Γ i ∧ Γ1 i = none := by
  cases hs i with
  | inl h => exact (hi h.2).elim
  | inr h => exact h

lemma Split.left_used_src {Γ Γ1 Γ2 : Ctx} (hs : Split Γ Γ1 Γ2) {i : Nat}
    (hi : Γ1 i ≠ none) : Γ i ≠ none := by
  have := (hs.left_used hi).1
  simpa [this] using hi

lemma Split.right_used_src {Γ Γ1 Γ2 : Ctx} (hs : Split Γ Γ1 Γ2) {i : Nat}
    (hi : Γ2 i ≠ none) : Γ i ≠ none := by
  have := (hs.right_used hi).1
  simpa [this] using hi

lemma Split.empty_right (Γ : Ctx) : Split Γ Γ Ctx.empty := by
  intro i
  exact Or.inl ⟨rfl, rfl⟩

lemma Split.empty_left (Γ : Ctx) : Split Γ Ctx.empty Γ :=
  (Split.empty_right Γ).comm

lemma Weakens.empty (Δ : Ctx) : Weakens Δ Ctx.empty := by
  intro i A hA
  simp [Ctx.empty] at hA

lemma Weakens.lift_res {Δ Γ : Ctx} (h : Weakens Δ Γ) (a : Option Ty) :
    Weakens (Ctx.cons a Δ) (Ctx.cons none Γ) := by
  intro i A hA
  cases i with
  | zero => simp [Ctx.cons_zero] at hA
  | succ i =>
      simp [Ctx.cons_succ] at hA ⊢
      exact h i A hA

lemma Disjoint.symm {Γ Δ : Ctx} (h : Disjoint Γ Δ) : Disjoint Δ Γ :=
  fun i => (h i).symm

lemma Disjoint.cons_none {Γ Δ : Ctx} (h : Disjoint Γ Δ) :
    Disjoint (Ctx.cons none Γ) (Ctx.cons none Δ) := by
  intro i
  cases i with
  | zero => exact Or.inl rfl
  | succ i => simpa [Ctx.cons_succ] using h i

lemma Disjoint.single_cons_none {A : Ty} {Γ : Ctx} :
    Disjoint (Ctx.single A) (Ctx.cons none Γ) := by
  intro i
  cases i with
  | zero => exact Or.inr rfl
  | succ i => exact Or.inl (by simp [Ctx.single, Ctx.cons_succ, Ctx.empty])

lemma Disjoint.empty_left (Γ : Ctx) : Disjoint Ctx.empty Γ :=
  fun _ => Or.inl rfl

lemma Disjoint.empty_right (Γ : Ctx) : Disjoint Γ Ctx.empty :=
  fun _ => Or.inr rfl

/-- A context with a single optional slot. -/
def Ctx.slot (k : Nat) (a : Option Ty) : Ctx :=
  fun i => if i = k then a else none

lemma Ctx.slot_self (k : Nat) (a : Option Ty) : Ctx.slot k a k = a := by
  simp [Ctx.slot]

lemma Ctx.slot_other {k i : Nat} (a : Option Ty) (h : i ≠ k) :
    Ctx.slot k a i = none := by
  simp [Ctx.slot, h]

lemma Weakens.slot {Δ : Ctx} {k : Nat} {A : Ty} (h : Δ k = some A) :
    Weakens Δ (Ctx.slot k (some A)) := by
  intro i B hB
  by_cases hik : i = k
  · subst hik
    have hBA : A = B := by
      simpa [Ctx.slot_self] using hB
    simpa [hBA] using h
  · simp [Ctx.slot_other (some A) hik] at hB

lemma Disjoint.slot {k l : Nat} {a b : Option Ty} (h : k ≠ l) :
    Disjoint (Ctx.slot k a) (Ctx.slot l b) := by
  intro i
  by_cases hik : i = k
  · subst hik
    exact Or.inr (Ctx.slot_other b h)
  · exact Or.inl (Ctx.slot_other a hik)

/-- `ρ` is injective on the used slots of `Γ`. -/
def InjOnUsed (ρ : Nat → Nat) (Γ : Ctx) : Prop :=
  ∀ ⦃i j⦄, Γ i ≠ none → Γ j ≠ none → ρ i = ρ j → i = j

lemma InjOnUsed.weaken_left {ρ : Nat → Nat} {Γ Γ' : Ctx}
    (h : InjOnUsed ρ Γ) (hw : ∀ i, Γ' i ≠ none → Γ i ≠ none) :
    InjOnUsed ρ Γ' :=
  fun {_ _} hi hj heq => h (hw _ hi) (hw _ hj) heq

lemma RenOk.succ {Γ : Ctx} {a : Option Ty} :
    RenOk Nat.succ Γ (Ctx.cons a Γ) := by
  intro i A hA
  simpa [Ctx.cons_succ] using hA

lemma InjOnUsed.succ {Γ : Ctx} : InjOnUsed Nat.succ Γ :=
  fun {_ _} _ _ h => Nat.succ.inj h

lemma InjOnUsed.lift {ρ : Nat → Nat} {Γ : Ctx} {a : Option Ty}
    (h : InjOnUsed ρ Γ) : InjOnUsed (Term.liftRen ρ) (Ctx.cons a Γ) := by
  intro i j hi hj heq
  cases i with
  | zero =>
      cases j with
      | zero => rfl
      | succ j =>
          simp [Term.liftRen] at heq
  | succ i =>
      cases j with
      | zero =>
          simp [Term.liftRen] at heq
      | succ j =>
          simp [Term.liftRen] at heq
          have hi' : Γ i ≠ none := by simpa [Ctx.cons_succ] using hi
          have hj' : Γ j ≠ none := by simpa [Ctx.cons_succ] using hj
          exact congrArg Nat.succ (h hi' hj' heq)

lemma InjOnUsed.liftN {n : Nat} {ρ : Nat → Nat} {Γ : Ctx} {a : Option Ty}
    (h : InjOnUsed ρ Γ) :
    InjOnUsed (Term.liftRenN n ρ) (Ctx.consN n a Γ) := by
  induction n generalizing ρ Γ a with
  | zero => exact h
  | succ n ih => exact (ih h).lift

lemma InjOnUsed.single {ρ : Nat → Nat} {A : Ty} :
    InjOnUsed (Term.liftRen ρ) (Ctx.single A) := by
  intro i j hi hj _heq
  cases i with
  | zero =>
      cases j with
      | zero => rfl
      | succ j =>
          simp [Ctx.single, Ctx.cons_succ, Ctx.empty] at hj
  | succ i =>
      simp [Ctx.single, Ctx.cons_succ, Ctx.empty] at hi

/-- Slot `k` of the target is the image of a used variable of `Γ`. -/
def RenOwns (ρ : Nat → Nat) (Γ : Ctx) (k : Nat) : Prop :=
  ∃ i, Γ i ≠ none ∧ ρ i = k

lemma not_renOwns_both {ρ : Nat → Nat} {Γ Γ1 Γ2 : Ctx} {k : Nat}
    (hs : Split Γ Γ1 Γ2) (hinj : InjOnUsed ρ Γ) :
    ¬ (RenOwns ρ Γ1 k ∧ RenOwns ρ Γ2 k) := by
  intro ⟨⟨i, hi, hρi⟩, ⟨j, hj, hρj⟩⟩
  have hij : i = j :=
    hinj (hs.left_used_src hi) (hs.right_used_src hj) (hρi.trans hρj.symm)
  subst hij
  exact hj (hs.left_used hi).2

/-- Left half of a renaming split. Unclaimed slots stay on the left. -/
noncomputable def renSplitLeft (ρ : Nat → Nat) (Γ1 Γ2 Δ : Ctx) : Ctx :=
  fun k => if RenOwns ρ Γ2 k ∧ ¬ RenOwns ρ Γ1 k then none else Δ k

/-- Right half of a renaming split. -/
noncomputable def renSplitRight (ρ : Nat → Nat) (Γ1 Γ2 Δ : Ctx) : Ctx :=
  fun k => if RenOwns ρ Γ2 k ∧ ¬ RenOwns ρ Γ1 k then Δ k else none

lemma renSplitLeft_of_left {ρ : Nat → Nat} {Γ1 Γ2 Δ : Ctx} {k : Nat}
    (h : RenOwns ρ Γ1 k) : renSplitLeft ρ Γ1 Γ2 Δ k = Δ k := by
  simp [renSplitLeft, h]

lemma renSplitRight_of_right {ρ : Nat → Nat} {Γ Γ1 Γ2 Δ : Ctx} {k : Nat}
    (hs : Split Γ Γ1 Γ2) (hinj : InjOnUsed ρ Γ) (h : RenOwns ρ Γ2 k) :
    renSplitRight ρ Γ1 Γ2 Δ k = Δ k ∧ renSplitLeft ρ Γ1 Γ2 Δ k = none := by
  have hn : ¬ RenOwns ρ Γ1 k := fun h1 => not_renOwns_both hs hinj ⟨h1, h⟩
  simp [renSplitLeft, renSplitRight, h, hn]

lemma split_ren {ρ : Nat → Nat} {Γ1 Γ2 Δ : Ctx} :
    Split Δ (renSplitLeft ρ Γ1 Γ2 Δ) (renSplitRight ρ Γ1 Γ2 Δ) := by
  intro k
  by_cases h2 : RenOwns ρ Γ2 k ∧ ¬ RenOwns ρ Γ1 k
  · exact Or.inr ⟨by simp [renSplitRight, h2], by simp [renSplitLeft, h2]⟩
  · exact Or.inl ⟨by simp [renSplitLeft, h2], by simp [renSplitRight, h2]⟩

lemma RenOk.split_left {ρ : Nat → Nat} {Γ Γ1 Γ2 Δ : Ctx}
    (hs : Split Γ Γ1 Γ2) (hρ : RenOk ρ Γ Δ) :
    RenOk ρ Γ1 (renSplitLeft ρ Γ1 Γ2 Δ) := by
  intro i A hA
  have hi : Γ1 i ≠ none := by simp [hA]
  have hΓ : Γ i = some A := by
    simpa [(hs.left_used hi).1] using hA
  have hΔ : Δ (ρ i) = some A := hρ i A hΓ
  have hown : RenOwns ρ Γ1 (ρ i) := ⟨i, hi, rfl⟩
  simpa [renSplitLeft_of_left hown] using hΔ

lemma RenOk.split_right {ρ : Nat → Nat} {Γ Γ1 Γ2 Δ : Ctx}
    (hs : Split Γ Γ1 Γ2) (hinj : InjOnUsed ρ Γ) (hρ : RenOk ρ Γ Δ) :
    RenOk ρ Γ2 (renSplitRight ρ Γ1 Γ2 Δ) := by
  intro i A hA
  have hi : Γ2 i ≠ none := by simp [hA]
  have hΓ : Γ i = some A := by
    simpa [(hs.right_used hi).1] using hA
  have hΔ : Δ (ρ i) = some A := hρ i A hΓ
  have hown : RenOwns ρ Γ2 (ρ i) := ⟨i, hi, rfl⟩
  simpa [(renSplitRight_of_right hs hinj hown).1] using hΔ

lemma rename_split {ρ : Nat → Nat} {Γ Γ1 Γ2 Δ : Ctx}
    (hs : Split Γ Γ1 Γ2) (hρ : RenOk ρ Γ Δ) (hinj : InjOnUsed ρ Γ) :
    Split Δ (renSplitLeft ρ Γ1 Γ2 Δ) (renSplitRight ρ Γ1 Γ2 Δ) ∧
      RenOk ρ Γ1 (renSplitLeft ρ Γ1 Γ2 Δ) ∧
      RenOk ρ Γ2 (renSplitRight ρ Γ1 Γ2 Δ) ∧
      InjOnUsed ρ Γ1 ∧ InjOnUsed ρ Γ2 :=
  ⟨split_ren, RenOk.split_left hs hρ, RenOk.split_right hs hinj hρ,
    hinj.weaken_left fun _ hi => hs.left_used_src hi,
    hinj.weaken_left fun _ hi => hs.right_used_src hi⟩

lemma renameSum_map_fst (ρ : Nat → Nat) (xs : List (ℝ × Term)) :
    (Term.renameSum ρ xs).map Prod.fst = xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons p ps ih => simp [Term.renameSum, ih]

lemma renameSum_ne_nil {ρ : Nat → Nat} {xs : List (ℝ × Term)}
    (h : xs ≠ []) : Term.renameSum ρ xs ≠ [] := by
  cases xs with
  | nil => exact (h rfl).elim
  | cons _ _ => simp [Term.renameSum]

lemma renameSum_mem {ρ : Nat → Nat} {xs : List (ℝ × Term)} {p : ℝ × Term}
    (hp : p ∈ Term.renameSum ρ xs) :
    ∃ q ∈ xs, p = (q.1, Term.rename ρ q.2) := by
  induction xs with
  | nil => simp [Term.renameSum] at hp
  | cons q qs ih =>
      simp [Term.renameSum] at hp
      cases hp with
      | inl h => exact ⟨q, by simp, h⟩
      | inr h =>
          obtain ⟨r, hr, hrEq⟩ := ih h
          exact ⟨r, by simp [hr], hrEq⟩

lemma renameList_length (ρ : Nat → Nat) (ts : List Term) :
    (Term.renameList ρ ts).length = ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [Term.renameList, ih]

lemma renameList_mem {ρ : Nat → Nat} {ts : List Term} {t : Term}
    (ht : t ∈ Term.renameList ρ ts) :
    ∃ u ∈ ts, t = Term.rename ρ u := by
  induction ts with
  | nil => simp [Term.renameList] at ht
  | cons u us ih =>
      simp [Term.renameList] at ht
      cases ht with
      | inl h => exact ⟨u, by simp, h⟩
      | inr h =>
          obtain ⟨v, hv, hvEq⟩ := ih h
          exact ⟨v, by simp [hv], hvEq⟩

/-- Renaming preserves typing when it is injective on used variables. -/
lemma typing_rename {Γ Δ : Ctx} {t : Term} {A : Ty} {ρ : Nat → Nat}
    (hρ : RenOk ρ Γ Δ) (hinj : InjOnUsed ρ Γ) (ht : Typing Γ t A) :
    Typing Δ (Term.rename ρ t) A := by
  induction ht generalizing Δ ρ with
  | ax h => exact Typing.ax (hρ _ _ h)
  | @lolliI Γ t A B _ ih => exact Typing.lolliI (ih hρ.lift hinj.lift)
  | lolliE hs _ _ ih1 ih2 =>
      obtain ⟨hsΔ, hρ1, hρ2, hinj1, hinj2⟩ := rename_split hs hρ hinj
      exact Typing.lolliE hsΔ (ih1 hρ1 hinj1) (ih2 hρ2 hinj2)
  | densAx hρm => exact Typing.densAx hρm
  | unitary hle hU _ ih => exact Typing.unitary hle hU (ih hρ hinj)
  | meas hle _ ih => exact Typing.meas hle (ih hρ hinj)
  | tensor hs _ _ ih1 ih2 =>
      obtain ⟨hsΔ, hρ1, hρ2, hinj1, hinj2⟩ := rename_split hs hρ hinj
      exact Typing.tensor hsΔ (ih1 hρ1 hinj1) (ih2 hρ2 hinj2)
  | letcase hlen _ _ ihbr ih =>
      refine Typing.letcase (by simpa [renameList_length] using hlen) ?_ (ih hρ hinj)
      intro u hu
      obtain ⟨v, hv, rfl⟩ := renameList_mem hu
      exact ihbr v hv RenOk.single InjOnUsed.single
  | sum hne hsum _ ih =>
      refine Typing.sum (renameSum_ne_nil hne)
        (by simpa [renameSum_map_fst] using hsum) ?_
      intro p hp
      obtain ⟨q, hq, rfl⟩ := renameSum_mem hp
      exact ih q hq hρ hinj
  | qlet hs _ _ ih1 ih2 =>
      obtain ⟨hsΔ, hρ1, hρ2, hinj1, hinj2⟩ := rename_split hs hρ hinj
      exact Typing.qlet hsΔ (ih1 hρ1 hinj1) (ih2 hρ2.liftN hinj2.liftN)

/-- Lifting a term under a binder preserves typing. -/
lemma typing_lift {Γ : Ctx} {a : Option Ty} {t : Term} {A : Ty}
    (ht : Typing Γ t A) : Typing (Ctx.cons a Γ) (Term.lift t) A :=
  typing_rename RenOk.succ InjOnUsed.succ ht

/-- Resource contexts for a substitution. Each used source variable is typed
in its own slice of the target context, and those slices are disjoint. -/
structure SubstInv (σ : Nat → Term) (Γ Δ : Ctx) (C : Nat → Ctx) : Prop where
  typed : ∀ ⦃i A⦄, Γ i = some A → Typing (C i) (σ i) A
  subset : ∀ ⦃i⦄, Γ i ≠ none → Weakens Δ (C i)
  sep : ∀ ⦃i j⦄, i ≠ j → Γ i ≠ none → Γ j ≠ none → Disjoint (C i) (C j)

/-- Slot `k` of the target is claimed by a used variable of `Γ`. -/
def SubstOwns (C : Nat → Ctx) (Γ : Ctx) (k : Nat) : Prop :=
  ∃ i, Γ i ≠ none ∧ C i k ≠ none

lemma not_substOwns_both {σ : Nat → Term} {Γ Γ1 Γ2 Δ : Ctx} {C : Nat → Ctx}
    {k : Nat} (hs : Split Γ Γ1 Γ2) (h : SubstInv σ Γ Δ C) :
    ¬ (SubstOwns C Γ1 k ∧ SubstOwns C Γ2 k) := by
  intro ⟨⟨i, hi, hCi⟩, ⟨j, hj, hCj⟩⟩
  have hiΓ := hs.left_used_src hi
  have hjΓ := hs.right_used_src hj
  by_cases hij : i = j
  · subst hij
    exact hj (hs.left_used hi).2
  · cases h.sep hij hiΓ hjΓ k with
    | inl hnone => exact hCi hnone
    | inr hnone => exact hCj hnone

/-- Left half of a substitution split. Unclaimed slots stay on the left. -/
noncomputable def substSplitLeft (C : Nat → Ctx) (Γ1 Γ2 Δ : Ctx) : Ctx :=
  fun k => if SubstOwns C Γ2 k ∧ ¬ SubstOwns C Γ1 k then none else Δ k

/-- Right half of a substitution split. -/
noncomputable def substSplitRight (C : Nat → Ctx) (Γ1 Γ2 Δ : Ctx) : Ctx :=
  fun k => if SubstOwns C Γ2 k ∧ ¬ SubstOwns C Γ1 k then Δ k else none

lemma substSplitLeft_of_left {C : Nat → Ctx} {Γ1 Γ2 Δ : Ctx} {k : Nat}
    (h : SubstOwns C Γ1 k) : substSplitLeft C Γ1 Γ2 Δ k = Δ k := by
  simp [substSplitLeft, h]

lemma substSplitRight_of_right {σ : Nat → Term} {Γ Γ1 Γ2 Δ : Ctx}
    {C : Nat → Ctx} {k : Nat} (hs : Split Γ Γ1 Γ2) (hinv : SubstInv σ Γ Δ C)
    (h : SubstOwns C Γ2 k) :
    substSplitRight C Γ1 Γ2 Δ k = Δ k ∧ substSplitLeft C Γ1 Γ2 Δ k = none := by
  have hn : ¬ SubstOwns C Γ1 k := fun h1 => not_substOwns_both hs hinv ⟨h1, h⟩
  simp [substSplitLeft, substSplitRight, h, hn]

lemma split_subst {C : Nat → Ctx} {Γ1 Γ2 Δ : Ctx} :
    Split Δ (substSplitLeft C Γ1 Γ2 Δ) (substSplitRight C Γ1 Γ2 Δ) := by
  intro k
  by_cases h2 : SubstOwns C Γ2 k ∧ ¬ SubstOwns C Γ1 k
  · exact Or.inr ⟨by simp [substSplitRight, h2], by simp [substSplitLeft, h2]⟩
  · exact Or.inl ⟨by simp [substSplitLeft, h2], by simp [substSplitRight, h2]⟩

lemma SubstInv.split_left {σ : Nat → Term} {Γ Γ1 Γ2 Δ : Ctx} {C : Nat → Ctx}
    (hs : Split Γ Γ1 Γ2) (hinv : SubstInv σ Γ Δ C) :
    SubstInv σ Γ1 (substSplitLeft C Γ1 Γ2 Δ) C := by
  refine ⟨?_, ?_, ?_⟩
  · intro i A hA
    exact hinv.typed (by
      have hi : Γ1 i ≠ none := by simp [hA]
      simpa [(hs.left_used hi).1] using hA)
  · intro i hi k A hC
    have hΓ := hs.left_used_src hi
    have hΔ : Δ k = some A := hinv.subset hΓ k A hC
    have hown : SubstOwns C Γ1 k := ⟨i, hi, by simp [hC]⟩
    simpa [substSplitLeft_of_left hown] using hΔ
  · intro i j hij hi hj
    exact hinv.sep hij (hs.left_used_src hi) (hs.left_used_src hj)

lemma SubstInv.split_right {σ : Nat → Term} {Γ Γ1 Γ2 Δ : Ctx} {C : Nat → Ctx}
    (hs : Split Γ Γ1 Γ2) (hinv : SubstInv σ Γ Δ C) :
    SubstInv σ Γ2 (substSplitRight C Γ1 Γ2 Δ) C := by
  refine ⟨?_, ?_, ?_⟩
  · intro i A hA
    exact hinv.typed (by
      have hi : Γ2 i ≠ none := by simp [hA]
      simpa [(hs.right_used hi).1] using hA)
  · intro i hi k A hC
    have hΓ := hs.right_used_src hi
    have hΔ : Δ k = some A := hinv.subset hΓ k A hC
    have hown : SubstOwns C Γ2 k := ⟨i, hi, by simp [hC]⟩
    simpa [(substSplitRight_of_right hs hinv hown).1] using hΔ
  · intro i j hij hi hj
    exact hinv.sep hij (hs.right_used_src hi) (hs.right_used_src hj)

/-- Extend a resource assignment under one binder. -/
def liftRes (a : Option Ty) (C : Nat → Ctx) : Nat → Ctx
  | 0 =>
      match a with
      | some A => Ctx.single A
      | none => Ctx.empty
  | i + 1 => Ctx.cons none (C i)

/-- Extend a resource assignment under `n` binders. -/
def liftResN : Nat → Option Ty → (Nat → Ctx) → Nat → Ctx
  | 0, _, C => C
  | n + 1, a, C => liftRes a (liftResN n a C)

lemma SubstInv.lift {σ : Nat → Term} {Γ Δ : Ctx} {C : Nat → Ctx} {a : Option Ty}
    (h : SubstInv σ Γ Δ C) :
    SubstInv (Term.liftSubst σ) (Ctx.cons a Γ) (Ctx.cons a Δ) (liftRes a C) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i A hA
    cases i with
    | zero =>
        cases a with
        | none => simp [Ctx.cons_zero] at hA
        | some B =>
            simp [Ctx.cons_zero] at hA
            cases hA
            simp [Term.liftSubst, liftRes]
            exact Typing.ax (by simp [Ctx.single])
    | succ i =>
        simp [Ctx.cons_succ] at hA
        simp [Term.liftSubst, liftRes]
        exact typing_lift (h.typed hA)
  · intro i hi
    cases i with
    | zero =>
        cases a with
        | none => simp [Ctx.cons_zero] at hi
        | some B =>
            intro k D hD
            cases k with
            | zero =>
                simp [liftRes, Ctx.single] at hD
                simpa [Ctx.cons_zero] using hD
            | succ k =>
                simp [liftRes, Ctx.single, Ctx.cons_succ, Ctx.empty] at hD
    | succ i =>
        have hi' : Γ i ≠ none := by simpa [Ctx.cons_succ] using hi
        simpa [liftRes] using (h.subset hi').lift_res a
  · intro i j hij hi hj
    cases i with
    | zero =>
        cases j with
        | zero => exact (hij rfl).elim
        | succ j =>
            cases a with
            | none => simp [Ctx.cons_zero] at hi
            | some B =>
                simpa [liftRes] using (Disjoint.single_cons_none (A := B) (Γ := C j))
    | succ i =>
        cases j with
        | zero =>
            cases a with
            | none => simp [Ctx.cons_zero] at hj
            | some B =>
                simpa [liftRes] using
                  (Disjoint.single_cons_none (A := B) (Γ := C i)).symm
        | succ j =>
            have hij' : i ≠ j := fun hEq => hij (congrArg Nat.succ hEq)
            have hi' : Γ i ≠ none := by simpa [Ctx.cons_succ] using hi
            have hj' : Γ j ≠ none := by simpa [Ctx.cons_succ] using hj
            simpa [liftRes] using (h.sep hij' hi' hj').cons_none

lemma SubstInv.liftN {n : Nat} {σ : Nat → Term} {Γ Δ : Ctx} {C : Nat → Ctx}
    {a : Option Ty} (h : SubstInv σ Γ Δ C) :
    SubstInv (Term.liftSubstN n σ) (Ctx.consN n a Γ) (Ctx.consN n a Δ)
      (liftResN n a C) := by
  induction n generalizing σ Γ Δ C a with
  | zero => exact h
  | succ n ih => exact (ih h).lift

/-- The lifted identity substitution on a singleton context. -/
def singleRes (A : Ty) : Nat → Ctx
  | 0 => Ctx.single A
  | _ + 1 => Ctx.empty

lemma SubstInv.lift_single {σ : Nat → Term} {A : Ty} :
    SubstInv (Term.liftSubst σ) (Ctx.single A) (Ctx.single A) (singleRes A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i B hB
    cases i with
    | zero =>
        simp [Ctx.single] at hB
        cases hB
        simp [Term.liftSubst, singleRes]
        exact Typing.ax (by simp [Ctx.single])
    | succ i =>
        simp [Ctx.single, Ctx.cons_succ, Ctx.empty] at hB
  · intro i hi
    cases i with
    | zero => exact Weakens.refl _
    | succ i =>
        simp [Ctx.single, Ctx.cons_succ, Ctx.empty] at hi
  · intro i j hij hi hj
    cases i with
    | zero =>
        cases j with
        | zero => exact (hij rfl).elim
        | succ j =>
            simp [Ctx.single, Ctx.cons_succ, Ctx.empty] at hj
    | succ i =>
        simp [Ctx.single, Ctx.cons_succ, Ctx.empty] at hi

lemma substSum_map_fst (σ : Nat → Term) (xs : List (ℝ × Term)) :
    (Term.substSum σ xs).map Prod.fst = xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons p ps ih => simp [Term.substSum, ih]

lemma substSum_ne_nil {σ : Nat → Term} {xs : List (ℝ × Term)}
    (h : xs ≠ []) : Term.substSum σ xs ≠ [] := by
  cases xs with
  | nil => exact (h rfl).elim
  | cons _ _ => simp [Term.substSum]

lemma substSum_mem {σ : Nat → Term} {xs : List (ℝ × Term)} {p : ℝ × Term}
    (hp : p ∈ Term.substSum σ xs) :
    ∃ q ∈ xs, p = (q.1, Term.subst σ q.2) := by
  induction xs with
  | nil => simp [Term.substSum] at hp
  | cons q qs ih =>
      simp [Term.substSum] at hp
      cases hp with
      | inl h => exact ⟨q, by simp, h⟩
      | inr h =>
          obtain ⟨r, hr, hrEq⟩ := ih h
          exact ⟨r, by simp [hr], hrEq⟩

lemma substList_length (σ : Nat → Term) (ts : List Term) :
    (Term.substList σ ts).length = ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [Term.substList, ih]

lemma substList_mem {σ : Nat → Term} {ts : List Term} {t : Term}
    (ht : t ∈ Term.substList σ ts) :
    ∃ u ∈ ts, t = Term.subst σ u := by
  induction ts with
  | nil => simp [Term.substList] at ht
  | cons u us ih =>
      simp [Term.substList] at ht
      cases ht with
      | inl h => exact ⟨u, by simp, h⟩
      | inr h =>
          obtain ⟨v, hv, hvEq⟩ := ih h
          exact ⟨v, by simp [hv], hvEq⟩

/-- Parallel substitution preserves typing. -/
lemma typing_subst {Γ Δ : Ctx} {t : Term} {A : Ty} {σ : Nat → Term}
    {C : Nat → Ctx} (hinv : SubstInv σ Γ Δ C) (ht : Typing Γ t A) :
    Typing Δ (Term.subst σ t) A := by
  induction ht generalizing Δ σ C with
  | ax h =>
      exact typing_weaken (hinv.subset (by simp [h])) (hinv.typed h)
  | @lolliI Γ t A B _ ih => exact Typing.lolliI (ih hinv.lift)
  | lolliE hs _ _ ih1 ih2 =>
      exact Typing.lolliE split_subst
        (ih1 (hinv.split_left hs)) (ih2 (hinv.split_right hs))
  | densAx hρ => exact Typing.densAx hρ
  | unitary hle hU _ ih => exact Typing.unitary hle hU (ih hinv)
  | meas hle _ ih => exact Typing.meas hle (ih hinv)
  | tensor hs _ _ ih1 ih2 =>
      exact Typing.tensor split_subst
        (ih1 (hinv.split_left hs)) (ih2 (hinv.split_right hs))
  | letcase hlen _ _ ihbr ih =>
      refine Typing.letcase (by simpa [substList_length] using hlen) ?_ (ih hinv)
      intro u hu
      obtain ⟨v, hv, rfl⟩ := substList_mem hu
      exact ihbr v hv SubstInv.lift_single
  | sum hne hsum _ ih =>
      refine Typing.sum (substSum_ne_nil hne)
        (by simpa [substSum_map_fst] using hsum) ?_
      intro p hp
      obtain ⟨q, hq, rfl⟩ := substSum_mem hp
      exact ih q hq hinv
  | qlet hs _ _ ih1 ih2 =>
      exact Typing.qlet split_subst
        (ih1 (hinv.split_left hs)) (ih2 (hinv.split_right hs).liftN)

/-- Resource assignment for `subst0`. Index `0` uses `Γ2`; every later index
uses the corresponding slot of `Γ1`. -/
def subst0Res (Γ1 Γ2 : Ctx) : Nat → Ctx
  | 0 => Γ2
  | i + 1 => Ctx.slot i (Γ1 i)

lemma SubstInv.subst0 {Γ Γ1 Γ2 : Ctx} {r : Term} {A : Ty}
    (hs : Split Γ Γ1 Γ2) (hr : Typing Γ2 r A) :
    SubstInv (Term.subst0 r) (Ctx.cons (some A) Γ1) Γ (subst0Res Γ1 Γ2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i B hB
    cases i with
    | zero =>
        simp [Ctx.cons_zero] at hB
        cases hB
        simpa [Term.subst0, subst0Res] using hr
    | succ i =>
        simp [Ctx.cons_succ] at hB
        simp [Term.subst0, subst0Res]
        exact Typing.ax (by simp [Ctx.slot_self, hB])
  · intro i hi
    cases i with
    | zero =>
        simpa [subst0Res] using hs.right_weakens
    | succ i =>
        have hi' : Γ1 i ≠ none := by simpa [Ctx.cons_succ] using hi
        cases hΓ1 : Γ1 i with
        | none => exact (hi' hΓ1).elim
        | some B =>
            have hΓ : Γ i = some B := hs.left_weakens i B hΓ1
            simpa [subst0Res, hΓ1] using Weakens.slot hΓ
  · intro i j hij hi hj
    cases i with
    | zero =>
        cases j with
        | zero => exact (hij rfl).elim
        | succ j =>
            intro k
            cases hΓ1 : Γ1 j with
            | none =>
                simp [Ctx.cons_succ, hΓ1] at hj
            | some B =>
                by_cases hk : k = j
                · subst hk
                  have hΓ2 : Γ2 k = none :=
                    (hs.left_used (i := k) (by simp [hΓ1])).2
                  exact Or.inl (by simpa [subst0Res] using hΓ2)
                · exact Or.inr (by
                    simp [subst0Res, Ctx.slot, hk])
    | succ i =>
        cases j with
        | zero =>
            intro k
            cases hΓ1 : Γ1 i with
            | none =>
                simp [Ctx.cons_succ, hΓ1] at hi
            | some B =>
                by_cases hk : k = i
                · subst hk
                  have hΓ2 : Γ2 k = none :=
                    (hs.left_used (i := k) (by simp [hΓ1])).2
                  exact Or.inr (by simpa [subst0Res] using hΓ2)
                · exact Or.inl (by
                    simp [subst0Res, Ctx.slot, hk])
        | succ j =>
            have hij' : i ≠ j := fun hEq => hij (congrArg Nat.succ hEq)
            simpa [subst0Res] using Disjoint.slot (a := Γ1 i) (b := Γ1 j) hij'

/-- Lemma 1 of Appendix C.1, specialised to beta reduction. -/
lemma typing_subst_beta {Γ Γ1 Γ2 : Ctx} {t r : Term} {A B : Ty}
    (hs : Split Γ Γ1 Γ2)
    (ht : Typing (Ctx.cons (some A) Γ1) t B)
    (hr : Typing Γ2 r A) :
    Typing Γ (Term.subst (Term.subst0 r) t) B :=
  typing_subst (SubstInv.subst0 hs hr) ht

/-- Closed substitution into a term typed in a singleton context. This is
the instance used by `letcase^∘`. -/
lemma typing_subst_closed {Γ : Ctx} {t r : Term} {A B : Ty}
    (ht : Typing (Ctx.single A) t B) (hr : Typing Γ r A) :
    Typing Γ (Term.subst (Term.subst0 r) t) B :=
  typing_subst_beta (Γ1 := Ctx.empty) (Split.empty_left Γ)
    (by simpa [Ctx.single] using ht) hr

/-- Resource assignment for simultaneous substitution of `n` closed terms. -/
def substManyRes (n : Nat) (Δ : Ctx) : Nat → Ctx :=
  fun i =>
    if i < n then Ctx.empty
    else Ctx.slot (i - n) (Δ (i - n))

lemma Term.substMany_lt {rs : List Term} {i : Nat} (h : i < rs.length) :
    Term.substMany rs i = rs[i] := by
  simp [Term.substMany, h]

lemma Term.substMany_ge {rs : List Term} {i : Nat} (h : rs.length ≤ i) :
    Term.substMany rs i = .var (i - rs.length) := by
  simp [Term.substMany, Nat.not_lt.mpr h]

lemma SubstInv.substMany {Δ : Ctx} {n : Nat} {rs : List Term}
    (hlen : rs.length = n)
    (hrs : ∀ i, (hi : i < n) → Typing Ctx.empty (rs[i]'(hlen ▸ hi)) (.dens 1)) :
    SubstInv (Term.substMany rs) (Ctx.consN n (some (.dens 1)) Δ) Δ
      (substManyRes n Δ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i A hA
    by_cases hin : i < n
    · have hty : A = .dens 1 := by
        have := Ctx.consN_of_lt (Γ := Δ) (a := some (.dens 1)) hin
        simp [this] at hA
        exact hA.symm
      subst hty
      have hi' : i < rs.length := hlen ▸ hin
      simp [substManyRes, hin, Term.substMany_lt hi']
      exact hrs i hin
    · have hge : n ≤ i := Nat.le_of_not_lt hin
      have hΔ : Δ (i - n) = some A := by
        simpa [Ctx.consN_of_ge hge] using hA
      have hi' : rs.length ≤ i := hlen ▸ hge
      simp [substManyRes, hin, Term.substMany_ge hi', hlen]
      exact Typing.ax (by simp [Ctx.slot_self, hΔ])
  · intro i hi
    by_cases hin : i < n
    · simpa [substManyRes, hin] using Weakens.empty Δ
    · have hge : n ≤ i := Nat.le_of_not_lt hin
      cases hΔ : Δ (i - n) with
      | none =>
          have : Ctx.consN n (some (.dens 1)) Δ i = none := by
            simpa [Ctx.consN_of_ge hge] using hΔ
          exact (hi this).elim
      | some B =>
          simpa [substManyRes, hin, hΔ] using Weakens.slot hΔ
  · intro i j hij hi hj
    by_cases hin : i < n
    · by_cases hjn : j < n
      · simp [substManyRes, hin, hjn]
        exact Disjoint.empty_left _
      · simp [substManyRes, hin, hjn]
        exact Disjoint.empty_left _
    · by_cases hjn : j < n
      · simp [substManyRes, hin, hjn]
        exact Disjoint.empty_right _
      · have hige : n ≤ i := Nat.le_of_not_lt hin
        have hjge : n ≤ j := Nat.le_of_not_lt hjn
        have hne : i - n ≠ j - n := by
          intro hEq
          apply hij
          calc
            i = i - n + n := (Nat.sub_add_cancel hige).symm
            _ = j - n + n := by rw [hEq]
            _ = j := Nat.sub_add_cancel hjge
        simpa [substManyRes, hin, hjn] using
          Disjoint.slot (a := Δ (i - n)) (b := Δ (j - n)) hne

/-- Simultaneous substitution of `n` closed terms of type `1` for the `n`
binders of `let`. This is the instance used by the main `let` reduction. -/
lemma typing_subst_many {Δ : Ctx} {n : Nat} {s : Term} {A : Ty} {rs : List Term}
    (hlen : rs.length = n)
    (hs : Typing (Ctx.consN n (some (.dens 1)) Δ) s A)
    (hrs : ∀ i, (hi : i < n) → Typing Ctx.empty (rs[i]'(hlen ▸ hi)) (.dens 1)) :
    Typing Δ (Term.subst (Term.substMany rs) s) A :=
  typing_subst (SubstInv.substMany hlen hrs) hs

end LambdaRhoCirc
