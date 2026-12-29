module

public import LambdaRhoCirc.Semantics.Typing

/-!
# Renaming and substitution lemmas

Appendix C.1 of arXiv:2608.29380 is proved here for the de Bruijn
presentation. Renaming and substitution are parallel maps. The typing
proofs carry a split-stability hypothesis, so that an application can split
the target context in the same way as the source context.
-/

@[expose] public section

namespace LambdaRhoCirc

def Ctx.tail (Γ : Ctx) : Ctx := fun i => Γ (i + 1)

lemma Ctx.eta (Γ : Ctx) : Γ = Ctx.cons (Γ 0) (Ctx.tail Γ) := by
  funext i
  cases i <;> rfl

lemma Split.tail {a : Option Ty} {Γ Γ1 Γ2 : Ctx}
    (h : Split (Ctx.cons a Γ) Γ1 Γ2) :
    Split Γ (Ctx.tail Γ1) (Ctx.tail Γ2) := by
  intro i
  simpa [Ctx.tail, Ctx.cons_succ] using h (i + 1)

/-- Fuel-bounded split stability for renamings. -/
def RenSplitN : Nat → (Nat → Nat) → Ctx → Ctx → Prop
  | 0, ρ, Γ, Δ => RenOk ρ Γ Δ
  | n + 1, ρ, Γ, Δ =>
      RenOk ρ Γ Δ ∧
        ∀ Γ1 Γ2, Split Γ Γ1 Γ2 →
          ∃ Δ1 Δ2, Split Δ Δ1 Δ2 ∧ RenSplitN n ρ Γ1 Δ1 ∧ RenSplitN n ρ Γ2 Δ2

lemma RenSplitN.ok {n : Nat} {ρ : Nat → Nat} {Γ Δ : Ctx}
    (h : RenSplitN n ρ Γ Δ) : RenOk ρ Γ Δ := by
  cases n with
  | zero => exact h
  | succ _ => exact h.1

lemma RenSplitN.mono {n m : Nat} {ρ : Nat → Nat} {Γ Δ : Ctx}
    (h : RenSplitN n ρ Γ Δ) (hm : m ≤ n) : RenSplitN m ρ Γ Δ := by
  induction n generalizing m Γ Δ with
  | zero =>
      cases m with
      | zero => exact h
      | succ _ => cases hm
  | succ n ih =>
      cases m with
      | zero => exact h.1
      | succ m =>
          refine ⟨h.1, ?_⟩
          intro Γ1 Γ2 hs
          obtain ⟨Δ1, Δ2, hsΔ, h1, h2⟩ := h.2 Γ1 Γ2 hs
          exact ⟨Δ1, Δ2, hsΔ, ih h1 (Nat.le_of_succ_le_succ hm),
            ih h2 (Nat.le_of_succ_le_succ hm)⟩

mutual
  /-- Constructor size of a term. -/
  def termSize : Term → Nat
    | .var _ => 1
    | .lam t => termSize t + 1
    | .app t r => termSize t + termSize r + 1
    | .dens _ _ => 1
    | .unitary _ _ t => termSize t + 1
    | .meas _ t => termSize t + 1
    | .tensor t r => termSize t + termSize r + 1
    | .sum xs => termSizeSum xs + 1
    | .letcase _ r branches => termSize r + termSizeList branches + 1
    | .qlet _ t s => termSize t + termSize s + 1

  /-- Constructor size of a list of terms. -/
  def termSizeList : List Term → Nat
    | [] => 0
    | t :: ts => termSize t + termSizeList ts

  /-- Constructor size of a linear combination. -/
  def termSizeSum : List (ℝ × Term) → Nat
    | [] => 0
    | p :: ps => termSize p.2 + termSizeSum ps
end

lemma termSize_pos (t : Term) : 0 < termSize t := by
  cases t <;> simp [termSize]

lemma termSize_mem_branches {branches : List Term} {t : Term}
    (ht : t ∈ branches) :
    termSize t ≤ termSizeList branches := by
  induction branches with
  | nil => cases ht
  | cons b bs ih =>
      simp [termSizeList] at ht ⊢
      cases ht with
      | inl h => simp [h]
      | inr h =>
          have := ih h
          omega

lemma termSize_mem_sum {xs : List (ℝ × Term)} {p : ℝ × Term}
    (hp : p ∈ xs) : termSize p.2 ≤ termSizeSum xs := by
  induction xs with
  | nil => cases hp
  | cons q qs ih =>
      simp [termSizeSum] at hp ⊢
      cases hp with
      | inl h => simp [h]
      | inr h =>
          have := ih h
          omega

/-- Inversion for variables. -/
lemma typing_var_inv {Γ : Ctx} {i : Nat} {A : Ty}
    (h : Typing Γ (.var i) A) : Γ i = some A := by
  cases h with
  | ax h => exact h

/-- Inversion for abstractions. -/
lemma typing_lam_inv {Γ : Ctx} {t : Term} {A B : Ty}
    (h : Typing Γ (.lam t) (.lolli A B)) :
    Typing (Ctx.cons (some A) Γ) t B := by
  cases h with
  | lolliI h => exact h

lemma typing_app_inv {Γ : Ctx} {t r : Term} {B : Ty}
    (h : Typing Γ (.app t r) B) :
    ∃ Γ1 Γ2 A, Split Γ Γ1 Γ2 ∧ Typing Γ1 t (.lolli A B) ∧ Typing Γ2 r A := by
  cases h with
  | lolliE hs ht hr => exact ⟨_, _, _, hs, ht, hr⟩

lemma typing_dens_inv {Γ : Ctx} {n : Nat} {ρ : Op n} {A : Ty}
    (h : Typing Γ (.dens n ρ) A) : A = .dens n ∧ IsDensity ρ := by
  cases h with
  | densAx hρ => exact ⟨rfl, hρ⟩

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

lemma typing_sum_inv {Γ : Ctx} {xs : List (ℝ × Term)} {A : Ty}
    (h : Typing Γ (.sum xs) A) :
    xs ≠ [] ∧ (xs.map Prod.fst).sum = 1 ∧ ∀ p ∈ xs, Typing Γ p.2 A := by
  cases h with
  | sum hne hsum hall => exact ⟨hne, hsum, hall⟩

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

lemma typing_qlet_inv {Γ : Ctx} {n : Nat} {t s : Term} {A : Ty}
    (h : Typing Γ (.qlet n t s) A) :
    ∃ Γ1 Γ2, Split Γ Γ1 Γ2 ∧ Typing Γ1 t (.dens n) ∧
      Typing (Ctx.consN n (some (.dens 1)) Γ2) s A := by
  cases h with
  | qlet hs ht hsbody => exact ⟨_, _, hs, ht, hsbody⟩

lemma RenSplitN.lift {n : Nat} {ρ : Nat → Nat} {Γ Δ : Ctx} {a : Option Ty}
    (h : RenSplitN n ρ Γ Δ) :
    RenSplitN n (Term.liftRen ρ) (Ctx.cons a Γ) (Ctx.cons a Δ) := by
  induction n generalizing ρ Γ Δ a with
  | zero => exact RenOk.lift h
  | succ n ih =>
      refine ⟨h.1.lift, ?_⟩
      intro Γ1 Γ2 hs
      obtain ⟨Δ1, Δ2, hsΔ, h1, h2⟩ := h.2 _ _ hs.tail
      have h1' : RenSplitN n ρ (Ctx.tail Γ1) Δ1 := RenSplitN.mono h1 (Nat.le_refl _)
      have h2' : RenSplitN n ρ (Ctx.tail Γ2) Δ2 := RenSplitN.mono h2 (Nat.le_refl _)
      cases h0 : Γ1 0 with
      | none =>
          refine ⟨Ctx.cons none Δ1, Ctx.cons a Δ2, hsΔ.cons_right, ?_, ?_⟩
          · have hΓ1 : Γ1 = Ctx.cons none (Ctx.tail Γ1) := by
              simpa [h0] using Ctx.eta Γ1
            rw [hΓ1]
            exact ih h1'
          · have hΓ2head : Γ2 0 = a := by
              cases hs 0 with
              | inl hl =>
                  have : a = none := by
                    simpa [Ctx.cons_zero, h0] using hl.1.symm
                  simp [this, hl.2]
              | inr hr => exact hr.1
            have hΓ2 : Γ2 = Ctx.cons a (Ctx.tail Γ2) := by
              simpa [hΓ2head] using Ctx.eta Γ2
            rw [hΓ2]
            exact ih h2'
      | some B =>
          have ha : a = some B := by
            cases hs 0 with
            | inl hl => simpa [h0] using hl.1.symm
            | inr hr => simp [h0] at hr
          subst ha
          refine ⟨Ctx.cons (some B) Δ1, Ctx.cons none Δ2, hsΔ.cons_left, ?_, ?_⟩
          · have hΓ1 : Γ1 = Ctx.cons (some B) (Ctx.tail Γ1) := by
              simpa [h0] using Ctx.eta Γ1
            rw [hΓ1]
            exact ih h1'
          · have hΓ2head : Γ2 0 = none := by
              cases hs 0 with
              | inl hl => exact hl.2
              | inr hr => simp [h0] at hr
            have hΓ2 : Γ2 = Ctx.cons none (Ctx.tail Γ2) := by
              simpa [hΓ2head] using Ctx.eta Γ2
            rw [hΓ2]
            exact ih h2'

lemma RenSplitN.liftN {k n : Nat} {ρ : Nat → Nat} {Γ Δ : Ctx} {a : Option Ty}
    (h : RenSplitN n ρ Γ Δ) :
    RenSplitN n (Term.liftRenN k ρ) (Ctx.consN k a Γ) (Ctx.consN k a Δ) := by
  induction k generalizing ρ Γ Δ a with
  | zero => simpa [Term.liftRenN, Ctx.consN] using h
  | succ k ih =>
      exact (ih h).lift

lemma split_single_slot {A : Ty} {Γ1 Γ2 : Ctx}
    (hs : Split (Ctx.single A) Γ1 Γ2) (i : Nat) (hi : i ≠ 0) :
    Γ1 i = none ∧ Γ2 i = none := by
  have hnone : Ctx.single A i = none := by
    cases i with
    | zero => cases hi rfl
    | succ i => simp [Ctx.single, Ctx.cons_succ, Ctx.empty]
  cases hs i with
  | inl hl =>
      constructor
      · simpa [hnone] using hl.1
      · exact hl.2
  | inr hr =>
      constructor
      · exact hr.2
      · simpa [hnone] using hr.1

lemma RenOk.single_piece {ρ : Nat → Nat} {A : Ty} {Γ1 Γ2 : Ctx}
    (hs : Split (Ctx.single A) Γ1 Γ2) :
    RenOk (Term.liftRen ρ) Γ1 Γ1 := by
  intro i B hB
  cases i with
  | zero => simpa [Term.liftRen] using hB
  | succ i =>
      have := (split_single_slot hs (i + 1) (by omega)).1
      simp [this] at hB

lemma support_zero {Γ : Ctx} (h : ∀ i, i ≠ 0 → Γ i = none) {Γ1 Γ2 : Ctx}
    (hs : Split Γ Γ1 Γ2) : ∀ i, i ≠ 0 → Γ1 i = none := by
  intro i hi
  cases hs i with
  | inl hl => simpa [h i hi] using hl.1
  | inr hr => exact hr.2

lemma RenOk.of_support_zero {ρ : Nat → Nat} {Γ : Ctx}
    (h : ∀ i, i ≠ 0 → Γ i = none) :
    RenOk (Term.liftRen ρ) Γ Γ := by
  intro i B hB
  cases i with
  | zero => simpa [Term.liftRen] using hB
  | succ i => simp [h (i + 1) (by omega)] at hB

lemma RenSplitN.of_support_zero {n : Nat} {ρ : Nat → Nat} {Γ : Ctx}
    (h : ∀ i, i ≠ 0 → Γ i = none) :
    RenSplitN n (Term.liftRen ρ) Γ Γ := by
  induction n generalizing Γ with
  | zero => exact RenOk.of_support_zero h
  | succ n ih =>
      refine ⟨RenOk.of_support_zero h, ?_⟩
      intro Γ1 Γ2 hs
      exact ⟨Γ1, Γ2, hs, ih (support_zero h hs),
        ih (support_zero h hs.comm)⟩

lemma RenSplitN.single_piece {n : Nat} {ρ : Nat → Nat} {A : Ty} {Γ1 Γ2 : Ctx}
    (hs : Split (Ctx.single A) Γ1 Γ2) :
    RenSplitN n (Term.liftRen ρ) Γ1 Γ1 :=
  RenSplitN.of_support_zero fun i hi => (split_single_slot hs i hi).1

lemma RenSplitN.single {n : Nat} {ρ : Nat → Nat} {A : Ty} :
    RenSplitN n (Term.liftRen ρ) (Ctx.single A) (Ctx.single A) := by
  induction n with
  | zero => exact RenOk.single
  | succ n ih =>
      refine ⟨RenOk.single, ?_⟩
      intro Γ1 Γ2 hs
      refine ⟨Γ1, Γ2, hs, RenSplitN.single_piece hs, ?_⟩
      exact RenSplitN.single_piece (Γ1 := Γ2) (Γ2 := Γ1) hs.comm

lemma typing_rename {Γ : Ctx} {t : Term} {A : Ty} {Δ : Ctx} {ρ : Nat → Nat} {n : Nat}
    (ht : Typing Γ t A) (hn : termSize t ≤ n) (hρ : RenSplitN n ρ Γ Δ) :
    Typing Δ (Term.rename ρ t) A := by
  cases t with
  | var i =>
      exact Typing.ax (hρ.ok i A (typing_var_inv ht))
  | lam body =>
      cases ht with
      | lolliI hbody =>
          refine Typing.lolliI ?_
          cases n with
          | zero => simp [termSize] at hn
          | succ n =>
              exact typing_rename hbody (by simp [termSize] at hn; omega)
                (RenSplitN.mono hρ.lift (Nat.le_succ _))
  | app fn arg =>
      obtain ⟨Γ1, Γ2, A0, hs, ht1, hr1⟩ := typing_app_inv ht
      cases n with
      | zero => simp [termSize] at hn
      | succ n =>
          obtain ⟨Δ1, Δ2, hsΔ, h1, h2⟩ := hρ.2 Γ1 Γ2 hs
          refine Typing.lolliE (A := A0) hsΔ ?_ ?_
          · exact typing_rename ht1 (by simp [termSize] at hn; omega) h1
          · exact typing_rename hr1 (by simp [termSize] at hn; omega) h2
  | dens n ρm =>
      obtain ⟨rfl, hρm⟩ := typing_dens_inv ht
      exact Typing.densAx hρm
  | unitary m U body =>
      obtain ⟨n0, rfl, hle, hU, ht0⟩ := typing_unitary_inv ht
      refine Typing.unitary hle hU ?_
      cases n with
      | zero => simp [termSize] at hn
      | succ n =>
          exact typing_rename ht0 (by simp [termSize] at hn; omega) hρ
  | meas m body =>
      obtain ⟨n0, rfl, hle, ht0⟩ := typing_meas_inv ht
      refine Typing.meas hle ?_
      cases n with
      | zero => simp [termSize] at hn
      | succ n =>
          exact typing_rename ht0 (by simp [termSize] at hn; omega) hρ
  | tensor left right =>
      obtain ⟨Γ1, Γ2, n0, m0, rfl, hs, ht1, hr1⟩ := typing_tensor_inv ht
      cases n with
      | zero => simp [termSize] at hn
      | succ n =>
          obtain ⟨Δ1, Δ2, hsΔ, h1, h2⟩ := hρ.2 Γ1 Γ2 hs
          exact Typing.tensor hsΔ
            (typing_rename ht1 (by simp [termSize] at hn; omega) h1)
            (typing_rename hr1 (by simp [termSize] at hn; omega) h2)
  | sum xs =>
      obtain ⟨hne, hsum, hall⟩ := typing_sum_inv ht
      refine Typing.sum (renameSum_ne_nil hne)
        (by simpa [renameSum_map_fst] using hsum) ?_
      intro p hp
      obtain ⟨q, hq, rfl⟩ := renameSum_mem hp
      cases n with
      | zero => simp [termSize] at hn
      | succ n =>
          have hmem : termSize q.2 ≤ termSizeSum xs := termSize_mem_sum hq
          have hsz : termSize q.2 ≤ n := by
            simp [termSize] at hn
            omega
          exact typing_rename (hall q hq) hsz (RenSplitN.mono hρ (Nat.le_succ _))
  | letcase m scrut branches =>
      obtain ⟨n0, hlen, hbr, hr⟩ := typing_letcase_inv ht
      have hlen' : (Term.renameList (Term.liftRen ρ) branches).length = 2 ^ m := by
        simpa [renameList_length] using hlen
      refine Typing.letcase (n := n0) hlen' ?_ ?_
      · intro u hu
        obtain ⟨v, hv, rfl⟩ := renameList_mem hu
        cases n with
        | zero => simp [termSize] at hn
        | succ n =>
            have hmem : termSize v ≤ termSizeList branches := termSize_mem_branches hv
            have hsz : termSize v ≤ n := by
              simp [termSize] at hn
              omega
            exact typing_rename (hbr v hv) hsz (RenSplitN.single (n := n))
      · cases n with
        | zero => simp [termSize] at hn
        | succ n =>
            exact typing_rename hr (by simp [termSize] at hn; omega) hρ
  | qlet nq src body =>
      obtain ⟨Γ1, Γ2, hs, ht1, hsbody⟩ := typing_qlet_inv ht
      cases n with
      | zero => simp [termSize] at hn
      | succ n =>
          obtain ⟨Δ1, Δ2, hsΔ, h1, h2⟩ := hρ.2 Γ1 Γ2 hs
          refine Typing.qlet hsΔ
            (typing_rename ht1 (by simp [termSize] at hn; omega) h1) ?_
          exact typing_rename hsbody (by simp [termSize] at hn; omega)
            (RenSplitN.liftN (k := nq) h2)
termination_by termSize t
decreasing_by
  all_goals (subst_vars; simp [termSize]; first | done | omega)

lemma RenOk.succ {Δ : Ctx} {a : Option Ty} :
    RenOk Nat.succ Δ (Ctx.cons a Δ) := by
  intro i A hA
  simpa [Ctx.cons_succ] using hA

lemma RenSplitN.succ {n : Nat} {Δ : Ctx} {a : Option Ty} :
    RenSplitN n Nat.succ Δ (Ctx.cons a Δ) := by
  induction n generalizing Δ a with
  | zero => exact RenOk.succ
  | succ n ih =>
      refine ⟨RenOk.succ, ?_⟩
      intro Γ1 Γ2 hs
      refine ⟨Ctx.cons a Γ1, Ctx.cons none Γ2, hs.cons_left, ih, ih⟩

/-- Fuel-bounded split stability for substitutions. -/
def SubstSplitN : Nat → (Nat → Term) → Ctx → Ctx → Prop
  | 0, σ, Γ, Δ => SubstOk σ Γ Δ
  | n + 1, σ, Γ, Δ =>
      SubstOk σ Γ Δ ∧
        ∀ Γ1 Γ2, Split Γ Γ1 Γ2 →
          ∃ Δ1 Δ2, Split Δ Δ1 Δ2 ∧ SubstSplitN n σ Γ1 Δ1 ∧ SubstSplitN n σ Γ2 Δ2

lemma SubstSplitN.ok {n : Nat} {σ : Nat → Term} {Γ Δ : Ctx}
    (h : SubstSplitN n σ Γ Δ) : SubstOk σ Γ Δ := by
  cases n with
  | zero => exact h
  | succ _ => exact h.1

lemma SubstSplitN.mono {n m : Nat} {σ : Nat → Term} {Γ Δ : Ctx}
    (h : SubstSplitN n σ Γ Δ) (hm : m ≤ n) : SubstSplitN m σ Γ Δ := by
  induction n generalizing m Γ Δ with
  | zero =>
      cases m with
      | zero => exact h
      | succ _ => cases hm
  | succ n ih =>
      cases m with
      | zero => exact h.1
      | succ m =>
          refine ⟨h.1, ?_⟩
          intro Γ1 Γ2 hs
          obtain ⟨Δ1, Δ2, hsΔ, h1, h2⟩ := h.2 Γ1 Γ2 hs
          exact ⟨Δ1, Δ2, hsΔ, ih h1 (Nat.le_of_succ_le_succ hm),
            ih h2 (Nat.le_of_succ_le_succ hm)⟩

lemma SubstOk.lift {σ : Nat → Term} {Γ Δ : Ctx} {a : Option Ty}
    (h : SubstOk σ Γ Δ) :
    SubstOk (Term.liftSubst σ) (Ctx.cons a Γ) (Ctx.cons a Δ) := by
  intro i A hA
  cases i with
  | zero =>
      simp [Term.liftSubst] at hA ⊢
      exact Typing.ax (by simpa using hA)
  | succ i =>
      simp [Term.liftSubst, Ctx.cons_succ] at hA ⊢
      exact typing_rename (h i A hA) (n := termSize (σ i)) (Nat.le_refl _)
        (RenSplitN.succ (n := termSize (σ i)))

lemma SubstSplitN.lift {n : Nat} {σ : Nat → Term} {Γ Δ : Ctx} {a : Option Ty}
    (h : SubstSplitN n σ Γ Δ) :
    SubstSplitN n (Term.liftSubst σ) (Ctx.cons a Γ) (Ctx.cons a Δ) := by
  induction n generalizing σ Γ Δ a with
  | zero => exact SubstOk.lift h
  | succ n ih =>
      refine ⟨SubstOk.lift h.1, ?_⟩
      intro Γ1 Γ2 hs
      obtain ⟨Δ1, Δ2, hsΔ, h1, h2⟩ := h.2 _ _ hs.tail
      cases h0 : Γ1 0 with
      | none =>
          refine ⟨Ctx.cons none Δ1, Ctx.cons a Δ2, hsΔ.cons_right, ?_, ?_⟩
          · have hΓ1 : Γ1 = Ctx.cons none (Ctx.tail Γ1) := by
              simpa [h0] using Ctx.eta Γ1
            rw [hΓ1]
            exact ih h1
          · have hΓ2head : Γ2 0 = a := by
              cases hs 0 with
              | inl hl =>
                  have : a = none := by
                    simpa [Ctx.cons_zero, h0] using hl.1.symm
                  simp [this, hl.2]
              | inr hr => exact hr.1
            have hΓ2 : Γ2 = Ctx.cons a (Ctx.tail Γ2) := by
              simpa [hΓ2head] using Ctx.eta Γ2
            rw [hΓ2]
            exact ih h2
      | some B =>
          have ha : a = some B := by
            cases hs 0 with
            | inl hl => simpa [h0] using hl.1.symm
            | inr hr => simp [h0] at hr
          subst ha
          refine ⟨Ctx.cons (some B) Δ1, Ctx.cons none Δ2, hsΔ.cons_left, ?_, ?_⟩
          · have hΓ1 : Γ1 = Ctx.cons (some B) (Ctx.tail Γ1) := by
              simpa [h0] using Ctx.eta Γ1
            rw [hΓ1]
            exact ih h1
          · have hΓ2head : Γ2 0 = none := by
              cases hs 0 with
              | inl hl => exact hl.2
              | inr hr => simp [h0] at hr
            have hΓ2 : Γ2 = Ctx.cons none (Ctx.tail Γ2) := by
              simpa [hΓ2head] using Ctx.eta Γ2
            rw [hΓ2]
            exact ih h2

lemma substSum_map_fst (σ : Nat → Term) (xs : List (ℝ × Term)) :
    (Term.substSum σ xs).map Prod.fst = xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons p ps ih => simp [Term.substSum, ih]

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

lemma SubstOk.single_piece {σ : Nat → Term} {A : Ty} {Γ1 Γ2 : Ctx}
    (hs : Split (Ctx.single A) Γ1 Γ2) :
    SubstOk (Term.liftSubst σ) Γ1 Γ1 := by
  intro i B hB
  cases i with
  | zero =>
      simp [Term.liftSubst] at hB ⊢
      exact Typing.ax hB
  | succ i =>
      have := (split_single_slot hs (i + 1) (by omega)).1
      simp [this] at hB

lemma SubstOk.of_support_zero {σ : Nat → Term} {Γ : Ctx}
    (h : ∀ i, i ≠ 0 → Γ i = none) :
    SubstOk (Term.liftSubst σ) Γ Γ := by
  intro i B hB
  cases i with
  | zero =>
      simp [Term.liftSubst] at hB ⊢
      exact Typing.ax hB
  | succ i => simp [h (i + 1) (by omega)] at hB

lemma SubstSplitN.of_support_zero {n : Nat} {σ : Nat → Term} {Γ : Ctx}
    (h : ∀ i, i ≠ 0 → Γ i = none) :
    SubstSplitN n (Term.liftSubst σ) Γ Γ := by
  induction n generalizing Γ with
  | zero => exact SubstOk.of_support_zero h
  | succ n ih =>
      refine ⟨SubstOk.of_support_zero h, ?_⟩
      intro Γ1 Γ2 hs
      exact ⟨Γ1, Γ2, hs, ih (support_zero h hs), ih (support_zero h hs.comm)⟩

lemma SubstSplitN.single_piece {n : Nat} {σ : Nat → Term} {A : Ty} {Γ1 Γ2 : Ctx}
    (hs : Split (Ctx.single A) Γ1 Γ2) :
    SubstSplitN n (Term.liftSubst σ) Γ1 Γ1 :=
  SubstSplitN.of_support_zero fun i hi => (split_single_slot hs i hi).1

lemma SubstSplitN.single {n : Nat} {σ : Nat → Term} {A : Ty} :
    SubstSplitN n (Term.liftSubst σ) (Ctx.single A) (Ctx.single A) := by
  induction n with
  | zero =>
      intro i B hB
      cases i with
      | zero =>
          simp [Term.liftSubst] at hB ⊢
          exact Typing.ax hB
      | succ i =>
          simp [Ctx.single, Ctx.cons_succ, Ctx.empty] at hB
  | succ n ih =>
      refine ⟨?_, ?_⟩
      · intro i B hB
        cases i with
        | zero =>
            simp [Term.liftSubst] at hB ⊢
            exact Typing.ax hB
        | succ i =>
            simp [Ctx.single, Ctx.cons_succ, Ctx.empty] at hB
      · intro Γ1 Γ2 hs
        refine ⟨Γ1, Γ2, hs, ?_, ?_⟩
        · exact SubstSplitN.single_piece hs
        · exact SubstSplitN.single_piece (Γ1 := Γ2) (Γ2 := Γ1) hs.comm

lemma SubstSplitN.liftN {k n : Nat} {σ : Nat → Term} {Γ Δ : Ctx} {a : Option Ty}
    (h : SubstSplitN n σ Γ Δ) :
    SubstSplitN n (Term.liftSubstN k σ) (Ctx.consN k a Γ) (Ctx.consN k a Δ) := by
  induction k generalizing σ Γ Δ a with
  | zero => simpa [Term.liftSubstN, Ctx.consN] using h
  | succ k ih => exact (ih h).lift

/-- Parallel substitution preserves typing. -/
lemma typing_subst {Γ : Ctx} {t : Term} {A : Ty} {Δ : Ctx} {σ : Nat → Term} {n : Nat}
    (ht : Typing Γ t A) (hn : termSize t ≤ n) (hσ : SubstSplitN n σ Γ Δ) :
    Typing Δ (Term.subst σ t) A := by
  cases t with
  | var i =>
      exact hσ.ok i A (typing_var_inv ht)
  | lam body =>
      cases ht with
      | lolliI hbody =>
          refine Typing.lolliI ?_
          cases n with
          | zero => simp [termSize] at hn
          | succ n =>
              exact typing_subst hbody (by simp [termSize] at hn; omega)
                (SubstSplitN.mono hσ.lift (Nat.le_succ _))
  | app fn arg =>
      obtain ⟨Γ1, Γ2, A0, hs, ht1, hr1⟩ := typing_app_inv ht
      cases n with
      | zero => simp [termSize] at hn
      | succ n =>
          obtain ⟨Δ1, Δ2, hsΔ, h1, h2⟩ := hσ.2 Γ1 Γ2 hs
          refine Typing.lolliE (A := A0) hsΔ ?_ ?_
          · exact typing_subst ht1 (by simp [termSize] at hn; omega) h1
          · exact typing_subst hr1 (by simp [termSize] at hn; omega) h2
  | dens n ρm =>
      obtain ⟨rfl, hρm⟩ := typing_dens_inv ht
      exact Typing.densAx hρm
  | unitary m U body =>
      obtain ⟨n0, rfl, hle, hU, ht0⟩ := typing_unitary_inv ht
      refine Typing.unitary hle hU ?_
      cases n with
      | zero => simp [termSize] at hn
      | succ n => exact typing_subst ht0 (by simp [termSize] at hn; omega) hσ
  | meas m body =>
      obtain ⟨n0, rfl, hle, ht0⟩ := typing_meas_inv ht
      refine Typing.meas hle ?_
      cases n with
      | zero => simp [termSize] at hn
      | succ n => exact typing_subst ht0 (by simp [termSize] at hn; omega) hσ
  | tensor left right =>
      obtain ⟨Γ1, Γ2, n0, m0, rfl, hs, ht1, hr1⟩ := typing_tensor_inv ht
      cases n with
      | zero => simp [termSize] at hn
      | succ n =>
          obtain ⟨Δ1, Δ2, hsΔ, h1, h2⟩ := hσ.2 Γ1 Γ2 hs
          exact Typing.tensor hsΔ
            (typing_subst ht1 (by simp [termSize] at hn; omega) h1)
            (typing_subst hr1 (by simp [termSize] at hn; omega) h2)
  | sum xs =>
      obtain ⟨hne, hsum, hall⟩ := typing_sum_inv ht
      refine Typing.sum ?_ ?_ ?_
      · cases xs with
        | nil => exact (hne rfl).elim
        | cons _ _ => simp [Term.substSum]
      · simpa [substSum_map_fst] using hsum
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := substSum_mem hp
        cases n with
        | zero => simp [termSize] at hn
        | succ n =>
            have hmemsz : termSize q.2 ≤ termSizeSum xs := termSize_mem_sum hq
            have hsz : termSize q.2 ≤ n := by
              simp [termSize] at hn
              omega
            exact typing_subst (hall q hq) hsz (SubstSplitN.mono hσ (Nat.le_succ _))
  | letcase m scrut branches =>
      obtain ⟨n0, hlen, hbr, hr⟩ := typing_letcase_inv ht
      refine Typing.letcase (n := n0) (by simpa [substList_length] using hlen) ?_ ?_
      · intro u hu
        obtain ⟨v, hv, rfl⟩ := substList_mem hu
        cases n with
        | zero => simp [termSize] at hn
        | succ n =>
            have hmemsz : termSize v ≤ termSizeList branches := termSize_mem_branches hv
            have hsz : termSize v ≤ n := by
              simp [termSize] at hn
              omega
            exact typing_subst (hbr v hv) hsz (SubstSplitN.single (n := n))
      · cases n with
        | zero => simp [termSize] at hn
        | succ n => exact typing_subst hr (by simp [termSize] at hn; omega) hσ
  | qlet nq src body =>
      obtain ⟨Γ1, Γ2, hs, ht1, hsbody⟩ := typing_qlet_inv ht
      cases n with
      | zero => simp [termSize] at hn
      | succ n =>
          obtain ⟨Δ1, Δ2, hsΔ, h1, h2⟩ := hσ.2 Γ1 Γ2 hs
          refine Typing.qlet hsΔ
            (typing_subst ht1 (by simp [termSize] at hn; omega) h1) ?_
          exact typing_subst hsbody (by simp [termSize] at hn; omega)
            (SubstSplitN.liftN (k := nq) h2)
termination_by termSize t
decreasing_by
  all_goals (subst_vars; simp [termSize]; first | done | omega)

lemma SubstOk.subst0 {Γ Γ1 Γ2 : Ctx} {r : Term} {A : Ty}
    (hs : Split Γ Γ1 Γ2) (hr : Typing Γ2 r A) :
    SubstOk (Term.subst0 r) (Ctx.cons (some A) Γ1) Γ := by
  intro i B hB
  cases i with
  | zero =>
      simp [Term.subst0] at hB ⊢
      cases hB
      exact typing_weaken hs.right_weakens hr
  | succ i =>
      simp [Term.subst0, Ctx.cons_succ] at hB ⊢
      exact Typing.ax (hs.left_weakens i B hB)

end LambdaRhoCirc
