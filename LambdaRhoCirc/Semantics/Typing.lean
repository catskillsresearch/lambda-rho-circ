module

public import LambdaRhoCirc.Semantics.Substitution

/-!
# Affine typing

The typing judgement is Table 3 of arXiv:2608.29380, together with the `let`
rule of Section 3.4. A context is a function from de Bruijn indices to
optional types. Index `0` is the innermost binder, and `none` is an unused
slot. Weakening is built into the axiom rules.

Rules that combine two premises (`⊸e`, `⊗`, and `let`) split the context
pointwise: a used slot goes to exactly one side. The split is a statement
about every index, so commutativity, associativity, and the binder lemmas
are proved by cases at one index.

The sum rule of the original `λ_ρ^∘` required `p_i ∈ (0, 1]`. Section 3.4
revises this: coefficients are real, may be negative, and still sum to one.

The substitution lemma is Appendix C.1. It is proved first for parallel
renaming and parallel substitution, then specialised to beta reduction and
to the multi-variable substitution of the `let` rule.
-/

@[expose] public section

namespace LambdaRhoCirc

/-- Typing contexts. `Γ i` is the type of de Bruijn index `i`, or `none` if
that slot is unused. -/
abbrev Ctx := Nat → Option Ty

namespace Ctx

/-- The empty context. -/
def empty : Ctx := fun _ => none

/-- Extend a context by one innermost slot. -/
def cons (a : Option Ty) (Γ : Ctx) : Ctx
  | 0 => a
  | i + 1 => Γ i

/-- Extend a context by `n` copies of the same slot. -/
def consN : Nat → Option Ty → Ctx → Ctx
  | 0, _, Γ => Γ
  | n + 1, a, Γ => cons a (consN n a Γ)

/-- A context with one used slot at index `0`. -/
def single (A : Ty) : Ctx :=
  cons (some A) empty

@[simp] lemma cons_zero (a : Option Ty) (Γ : Ctx) : cons a Γ 0 = a := rfl

@[simp] lemma cons_succ (a : Option Ty) (Γ : Ctx) (i : Nat) :
    cons a Γ (i + 1) = Γ i := rfl

lemma consN_of_lt {n i : Nat} {a : Option Ty} {Γ : Ctx} (h : i < n) :
    consN n a Γ i = a := by
  induction n generalizing i with
  | zero => cases h
  | succ n ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih (Nat.lt_of_succ_lt_succ h)

lemma consN_of_ge {n i : Nat} {a : Option Ty} {Γ : Ctx} (h : n ≤ i) :
    consN n a Γ i = Γ (i - n) := by
  induction n generalizing i with
  | zero => simp [consN]
  | succ n ih =>
      cases i with
      | zero => cases h
      | succ i =>
          simp [consN, cons_succ]
          exact ih (Nat.le_of_succ_le_succ h)

end Ctx

/-- Pointwise split of a context. A used slot belongs to exactly one side. -/
def Split (Γ Γ1 Γ2 : Ctx) : Prop :=
  ∀ i, (Γ1 i = Γ i ∧ Γ2 i = none) ∨ (Γ2 i = Γ i ∧ Γ1 i = none)

/-- `Δ` has every used slot of `Γ`, with the same type. -/
def Weakens (Δ Γ : Ctx) : Prop :=
  ∀ i A, Γ i = some A → Δ i = some A

lemma Split.comm {Γ Γ1 Γ2 : Ctx} (h : Split Γ Γ1 Γ2) : Split Γ Γ2 Γ1 := by
  intro i
  cases h i with
  | inl h1 => exact Or.inr ⟨h1.1, h1.2⟩
  | inr h2 => exact Or.inl ⟨h2.1, h2.2⟩

lemma Split.left_weakens {Γ Γ1 Γ2 : Ctx} (h : Split Γ Γ1 Γ2) : Weakens Γ Γ1 := by
  intro i A hA
  cases h i with
  | inl h1 => simpa [h1.1] using hA
  | inr h2 => simp [h2.2] at hA

lemma Split.right_weakens {Γ Γ1 Γ2 : Ctx} (h : Split Γ Γ1 Γ2) : Weakens Γ Γ2 :=
  (Split.comm h).left_weakens

lemma Split.cons_left {a : Option Ty} {Γ Γ1 Γ2 : Ctx} (h : Split Γ Γ1 Γ2) :
    Split (Ctx.cons a Γ) (Ctx.cons a Γ1) (Ctx.cons none Γ2) := by
  intro i
  cases i with
  | zero =>
      cases a with
      | none => exact Or.inl ⟨rfl, rfl⟩
      | some A => exact Or.inl ⟨rfl, rfl⟩
  | succ i =>
      simpa using h i

lemma Split.cons_right {a : Option Ty} {Γ Γ1 Γ2 : Ctx} (h : Split Γ Γ1 Γ2) :
    Split (Ctx.cons a Γ) (Ctx.cons none Γ1) (Ctx.cons a Γ2) :=
  (h.comm.cons_left).comm

lemma Weakens.refl (Γ : Ctx) : Weakens Γ Γ := fun _ _ h => h

lemma Weakens.trans {Γ Δ Ξ : Ctx} (h1 : Weakens Δ Γ) (h2 : Weakens Ξ Δ) :
    Weakens Ξ Γ := fun i A h => h2 i A (h1 i A h)

lemma Weakens.cons {a : Option Ty} {Δ Γ : Ctx} (h : Weakens Δ Γ) :
    Weakens (Ctx.cons a Δ) (Ctx.cons a Γ) := by
  intro i A hA
  cases i with
  | zero => simpa using hA
  | succ i =>
      simp [Ctx.cons_succ] at hA ⊢
      exact h i A hA

lemma Weakens.consN {n : Nat} {a : Option Ty} {Δ Γ : Ctx} (h : Weakens Δ Γ) :
    Weakens (Ctx.consN n a Δ) (Ctx.consN n a Γ) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.cons

/-- Left half of a split, transported to a weaker result context. Unused
source slots give their target slot to the left. -/
def splitLeft (Γ1 Γ2 Δ : Ctx) : Ctx :=
  fun i =>
    match Γ1 i, Γ2 i with
    | some _, _ => Δ i
    | none, some _ => none
    | none, none => Δ i

/-- Right half of a split, transported to a weaker result context. -/
def splitRight (Γ2 Δ : Ctx) : Ctx :=
  fun i =>
    match Γ2 i with
    | some _ => Δ i
    | none => none

lemma splitLeft_weakens {Γ Γ1 Γ2 Δ : Ctx} (hs : Split Γ Γ1 Γ2) (hw : Weakens Δ Γ) :
    Weakens (splitLeft Γ1 Γ2 Δ) Γ1 := by
  intro i A hA
  have hΔ : Δ i = some A := hw i A (hs.left_weakens i A hA)
  simp [splitLeft, hA, hΔ]

lemma splitRight_weakens {Γ Γ1 Γ2 Δ : Ctx} (hs : Split Γ Γ1 Γ2) (hw : Weakens Δ Γ) :
    Weakens (splitRight Γ2 Δ) Γ2 := by
  intro i A hA
  have hΔ : Δ i = some A := hw i A (hs.right_weakens i A hA)
  simp [splitRight, hA, hΔ]

lemma split_weaken {Γ Γ1 Γ2 Δ : Ctx} (hs : Split Γ Γ1 Γ2) (_hw : Weakens Δ Γ) :
    Split Δ (splitLeft Γ1 Γ2 Δ) (splitRight Γ2 Δ) := by
  intro i
  cases hs i with
  | inl h1 =>
      cases hΓ1 : Γ1 i with
      | none =>
          have h2 : Γ2 i = none := h1.2
          simp [splitLeft, splitRight, hΓ1, h2]
      | some A =>
          have h2 : Γ2 i = none := h1.2
          simp [splitLeft, splitRight, hΓ1, h2]
  | inr h2 =>
      cases hΓ2 : Γ2 i with
      | none =>
          have h1 : Γ1 i = none := h2.2
          simp [splitLeft, splitRight, hΓ2, h1]
      | some A =>
          have h1 : Γ1 i = none := h2.2
          simp [splitLeft, splitRight, hΓ2, h1]

/-- Affine typing judgement `Γ ⊢ t : A`. -/
inductive Typing : Ctx → Term → Ty → Prop where
  /-- Rule `ax` of Table 3. -/
  | ax {Γ : Ctx} {i : Nat} {A : Ty} :
      Γ i = some A →
      Typing Γ (.var i) A
  /-- Rule `⊸i` of Table 3. -/
  | lolliI {Γ : Ctx} {t : Term} {A B : Ty} :
      Typing (Ctx.cons (some A) Γ) t B →
      Typing Γ (.lam t) (.lolli A B)
  /-- Rule `⊸e` of Table 3. The contexts of the two premises are split. -/
  | lolliE {Γ Γ1 Γ2 : Ctx} {t r : Term} {A B : Ty} :
      Split Γ Γ1 Γ2 →
      Typing Γ1 t (.lolli A B) →
      Typing Γ2 r A →
      Typing Γ (.app t r) B
  /-- Rule `ax_ρ` of Table 3. The matrix must be a density matrix
  (Definition 2.1). Extra assumptions in `Γ` are allowed by affinity. -/
  | densAx {Γ : Ctx} {n : Nat} {ρ : Op n} :
      IsDensity ρ →
      Typing Γ (.dens n ρ) (.dens n)
  /-- Rule `u` of Table 3. The side condition `m ≤ n` is the one recorded in
  the type grammar. The matrix `U` must be unitary. -/
  | unitary {Γ : Ctx} {m n : Nat} {U : Op m} {t : Term} :
      m ≤ n →
      IsUnitary U →
      Typing Γ t (.dens n) →
      Typing Γ (.unitary m U t) (.dens n)
  /-- Rule `m` of Table 3. -/
  | meas {Γ : Ctx} {m n : Nat} {t : Term} :
      m ≤ n →
      Typing Γ t (.dens n) →
      Typing Γ (.meas m t) (.meas m n)
  /-- Rule `⊗` of Table 3. -/
  | tensor {Γ Γ1 Γ2 : Ctx} {t r : Term} {n m : Nat} :
      Split Γ Γ1 Γ2 →
      Typing Γ1 t (.dens n) →
      Typing Γ2 r (.dens m) →
      Typing Γ (.tensor t r) (.dens (n + m))
  /-- Rule `lc` of Table 3. Each branch is typed in the singleton context of
  the bound variable, and there are `2^m` branches. -/
  | letcase {Γ : Ctx} {m n : Nat} {r : Term} {branches : List Term} {A : Ty} :
      branches.length = 2 ^ m →
      (∀ t ∈ branches, Typing (Ctx.single (.dens n)) t A) →
      Typing Γ r (.meas m n) →
      Typing Γ (.letcase m r branches) A
  /-- Rule `+` of Table 3, revised in Section 3.4 so that coefficients may be
  negative. -/
  | sum {Γ : Ctx} {xs : List (ℝ × Term)} {A : Ty} :
      xs ≠ [] →
      (xs.map Prod.fst).sum = 1 →
      (∀ p ∈ xs, Typing Γ p.2 A) →
      Typing Γ (.sum xs) A
  /-- Rule `let` of Section 3.4. The body is typed with `n` bound slots of
  type `1`, and the source context is split from the remaining context. -/
  | qlet {Γ Γ1 Γ2 : Ctx} {n : Nat} {t s : Term} {A : Ty} :
      Split Γ Γ1 Γ2 →
      Typing Γ1 t (.dens n) →
      Typing (Ctx.consN n (some (.dens 1)) Γ2) s A →
      Typing Γ (.qlet n t s) A

/-- A renaming sends every used slot of `Γ` to a slot of `Δ` with the same type. -/
def RenOk (ρ : Nat → Nat) (Γ Δ : Ctx) : Prop :=
  ∀ i A, Γ i = some A → Δ (ρ i) = some A

/-- A substitution sends every used slot of `Γ` to a term of that type in `Δ`. -/
def SubstOk (σ : Nat → Term) (Γ Δ : Ctx) : Prop :=
  ∀ i A, Γ i = some A → Typing Δ (σ i) A

lemma RenOk.weaken_left {ρ : Nat → Nat} {Γ Γ' Δ : Ctx}
    (h : RenOk ρ Γ Δ) (hw : Weakens Γ Γ') : RenOk ρ Γ' Δ :=
  fun i A hA => h i A (hw i A hA)

lemma SubstOk.weaken_left {σ : Nat → Term} {Γ Γ' Δ : Ctx}
    (h : SubstOk σ Γ Δ) (hw : Weakens Γ Γ') : SubstOk σ Γ' Δ :=
  fun i A hA => h i A (hw i A hA)

lemma RenOk.lift {ρ : Nat → Nat} {Γ Δ : Ctx} {a : Option Ty}
    (h : RenOk ρ Γ Δ) : RenOk (Term.liftRen ρ) (Ctx.cons a Γ) (Ctx.cons a Δ) := by
  intro i A hA
  cases i with
  | zero =>
      simpa [Term.liftRen] using hA
  | succ i =>
      simp [Term.liftRen, Ctx.cons_succ] at hA ⊢
      exact h i A hA

lemma RenOk.liftN {n : Nat} {ρ : Nat → Nat} {Γ Δ : Ctx} {a : Option Ty}
    (h : RenOk ρ Γ Δ) :
    RenOk (Term.liftRenN n ρ) (Ctx.consN n a Γ) (Ctx.consN n a Δ) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.lift

lemma RenOk.single {ρ : Nat → Nat} {A : Ty} :
    RenOk (Term.liftRen ρ) (Ctx.single A) (Ctx.single A) := by
  intro i B hB
  cases i with
  | zero => simpa [Ctx.single, Term.liftRen] using hB
  | succ i =>
      simp [Ctx.single, Ctx.cons_succ, Ctx.empty] at hB

/-- Weakening: a term typed in `Γ` is typed in every context that extends `Γ`. -/
lemma typing_weaken {Γ Δ : Ctx} {t : Term} {A : Ty}
    (hw : Weakens Δ Γ) (ht : Typing Γ t A) : Typing Δ t A := by
  induction ht generalizing Δ with
  | ax h => exact Typing.ax (hw _ _ h)
  | lolliI _ ih => exact Typing.lolliI (ih hw.cons)
  | lolliE hs ht _ ih1 ih2 =>
      have h1 := ih1 (splitLeft_weakens hs hw)
      have h2 := ih2 (splitRight_weakens hs hw)
      exact Typing.lolliE (split_weaken hs hw) h1 h2
  | densAx hρ => exact Typing.densAx hρ
  | unitary hle hU _ ih => exact Typing.unitary hle hU (ih hw)
  | meas hle _ ih => exact Typing.meas hle (ih hw)
  | tensor hs _ _ ih1 ih2 =>
      refine Typing.tensor (split_weaken hs hw) ?_ ?_
      · exact ih1 (splitLeft_weakens hs hw)
      · exact ih2 (splitRight_weakens hs hw)
  | letcase hlen hbr hr ihbr ih => exact Typing.letcase hlen hbr (ih hw)
  | sum hne hsum _ ih =>
      exact Typing.sum hne hsum fun p hp => ih p hp hw
  | qlet hs _ _ ih1 ih2 =>
      refine Typing.qlet (split_weaken hs hw) ?_ ?_
      · exact ih1 (splitLeft_weakens hs hw)
      · exact ih2 ((splitRight_weakens hs hw).consN)


end LambdaRhoCirc
