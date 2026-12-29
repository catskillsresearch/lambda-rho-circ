module

public import LambdaRhoCirc.Semantics.Substitution

/-!
# Affine typing

The typing judgement is Table 3 of arXiv:2608.29380, together with the `let`
rule of Section 3.4. Contexts are lists of optional types, indexed in the
same order as de Bruijn indices: position `0` is the innermost binder.
`none` is an unused slot. Weakening is built into the axiom rules, and
unused slots stay in place so that later Subject Reduction and Progress
proofs do not need exchange.

Rules that combine two premises (`⊸e`, `⊗`, and `let`) split the context
pointwise: a used slot goes to exactly one side. Both premise contexts have
the same length as the result context, which keeps inversion local.

The sum rule of the original `λ_ρ^∘` required `p_i ∈ (0, 1]`. Section 3.4
revises this: coefficients are real, may be negative, and still sum to one.

The substitution lemma is Appendix C.1. The paper states it for named
contexts `Γ, x : A`. The de Bruijn form inserts the substituted slot at the
index being replaced.
-/

@[expose] public section

namespace LambdaRhoCirc

/-- Typing contexts. Position `i` is the type of de Bruijn index `i`, or
`none` if that slot is unused. -/
abbrev Ctx := List (Option Ty)

namespace Ctx

/-- Look up a de Bruijn index. -/
def lookup (Γ : Ctx) (i : Nat) : Option Ty :=
  match Γ[i]? with
  | some (some A) => some A
  | _ => none

/-- Insert a slot at index `k`. -/
def insertAt (k : Nat) (a : Option Ty) (Γ : Ctx) : Ctx :=
  Γ.take k ++ a :: Γ.drop k

end Ctx

/-- Pointwise split of a context. A used slot belongs to exactly one side. -/
inductive Split : Ctx → Ctx → Ctx → Prop where
  | nil : Split [] [] []
  | left {A : Ty} {Γ Γ1 Γ2 : Ctx} :
      Split Γ Γ1 Γ2 →
      Split (some A :: Γ) (some A :: Γ1) (none :: Γ2)
  | right {A : Ty} {Γ Γ1 Γ2 : Ctx} :
      Split Γ Γ1 Γ2 →
      Split (some A :: Γ) (none :: Γ1) (some A :: Γ2)
  | neither {Γ Γ1 Γ2 : Ctx} :
      Split Γ Γ1 Γ2 →
      Split (none :: Γ) (none :: Γ1) (none :: Γ2)

/-- Split after `k` shared binder slots. The right context belongs to the
term being substituted and is not extended by those binders. -/
inductive SplitAt : Nat → Ctx → Ctx → Ctx → Prop where
  | zero {Γ ΓL Γ2 : Ctx} : Split Γ ΓL Γ2 → SplitAt 0 Γ ΓL Γ2
  | succ {k : Nat} {a : Option Ty} {Γ ΓL Γ2 : Ctx} :
      SplitAt k Γ ΓL Γ2 →
      SplitAt (k + 1) (a :: Γ) (a :: ΓL) Γ2

/-- Affine typing judgement `Γ ⊢ t : A`. -/
inductive Typing : Ctx → Term → Ty → Prop where
  /-- Rule `ax` of Table 3. -/
  | ax {Γ : Ctx} {i : Nat} {A : Ty} :
      Ctx.lookup Γ i = some A →
      Typing Γ (.var i) A
  /-- Rule `⊸i` of Table 3. -/
  | lolliI {Γ : Ctx} {t : Term} {A B : Ty} :
      Typing (some A :: Γ) t B →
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
      (∀ t ∈ branches, Typing [some (.dens n)] t A) →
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
      Typing (List.replicate n (some (.dens 1)) ++ Γ2) s A →
      Typing Γ (.qlet n t s) A

/-- `Γ'` has every used slot of `Γ`, with the same type. -/
def Ctx.Extends (Γ' Γ : Ctx) : Prop :=
  Γ.length = Γ'.length ∧
    ∀ i A, Ctx.lookup Γ i = some A → Ctx.lookup Γ' i = some A

lemma lookup_lt {Γ : Ctx} {i : Nat} {A : Ty}
    (h : Ctx.lookup Γ i = some A) : i < Γ.length := by
  cases hget : Γ[i]? with
  | none =>
      simp [Ctx.lookup, hget] at h
  | some slot =>
      exact (List.getElem?_eq_some_iff.mp hget).1

lemma lookup_cons_zero (a : Option Ty) (Γ : Ctx) :
    Ctx.lookup (a :: Γ) 0 = a := by
  cases a <;> simp [Ctx.lookup]

lemma lookup_cons_succ (a : Option Ty) (Γ : Ctx) (i : Nat) :
    Ctx.lookup (a :: Γ) (i + 1) = Ctx.lookup Γ i := by
  simp [Ctx.lookup]

lemma lookup_insertAt_zero (a : Option Ty) (Γ : Ctx) (i : Nat) :
    Ctx.lookup (Ctx.insertAt 0 a Γ) (i + 1) = Ctx.lookup Γ i := by
  simp [Ctx.insertAt, lookup_cons_succ]

lemma lookup_insertAt_lt {k i : Nat} {a : Option Ty} {Γ : Ctx}
    (hi : i < k) (hk : k ≤ Γ.length) :
    Ctx.lookup (Ctx.insertAt k a Γ) i = Ctx.lookup Γ i := by
  induction k generalizing Γ i with
  | zero => cases hi
  | succ k ih =>
      cases Γ with
      | nil => simp at hk
      | cons b Γ =>
          cases i with
          | zero => simp [Ctx.insertAt, Ctx.lookup]
          | succ i =>
              simp [Ctx.insertAt, lookup_cons_succ]
              exact ih (Nat.lt_of_succ_lt_succ hi) (Nat.le_of_succ_le_succ hk)

lemma lookup_insertAt_eq {k : Nat} {a : Option Ty} {Γ : Ctx}
    (hk : k ≤ Γ.length) :
    Ctx.lookup (Ctx.insertAt k a Γ) k = a := by
  induction k generalizing Γ with
  | zero =>
      cases a <;> simp [Ctx.insertAt, Ctx.lookup]
  | succ k ih =>
      cases Γ with
      | nil => simp at hk
      | cons b Γ =>
          simp [Ctx.insertAt, lookup_cons_succ]
          exact ih (Nat.le_of_succ_le_succ hk)

lemma lookup_insertAt_gt {k i : Nat} {a : Option Ty} {Γ : Ctx}
    (hi : k < i) (hk : k ≤ Γ.length) :
    Ctx.lookup (Ctx.insertAt k a Γ) i = Ctx.lookup Γ (i - 1) := by
  induction k generalizing Γ i with
  | zero =>
      cases i with
      | zero => cases hi
      | succ i => simp [Ctx.insertAt, lookup_cons_succ]
  | succ k ih =>
      cases Γ with
      | nil => simp at hk
      | cons b Γ =>
          cases i with
          | zero => cases hi
          | succ i =>
              have hi' : k < i := Nat.lt_of_succ_lt_succ hi
              have hk' : k ≤ Γ.length := Nat.le_of_succ_le_succ hk
              cases i with
              | zero => exact (Nat.not_lt_zero _ hi').elim
              | succ i =>
                  simp [Ctx.insertAt, lookup_cons_succ]
                  exact ih hi' hk'

lemma insertAt_length (k : Nat) (a : Option Ty) (Γ : Ctx) :
    (Ctx.insertAt k a Γ).length = Γ.length + 1 := by
  simp [Ctx.insertAt, List.length_take, List.length_drop]
  omega

lemma split_length {Γ Γ1 Γ2 : Ctx} (h : Split Γ Γ1 Γ2) :
    Γ1.length = Γ.length ∧ Γ2.length = Γ.length := by
  induction h <;> simp_all

lemma splitAt_length {k : Nat} {Γ ΓL Γ2 : Ctx} (h : SplitAt k Γ ΓL Γ2) :
    ΓL.length = Γ.length ∧ Γ2.length + k = Γ.length := by
  induction h with
  | zero hs =>
      have hlen := split_length hs
      simp [hlen]
  | succ _ ih =>
      constructor
      · simp [ih.1]
      · have hlen := ih.2
        simp [List.length_cons] at hlen ⊢
        omega

lemma split_lookup {Γ Γ1 Γ2 : Ctx} (h : Split Γ Γ1 Γ2) {i : Nat} {A : Ty}
    (hlook : Ctx.lookup Γ1 i = some A ∨ Ctx.lookup Γ2 i = some A) :
    Ctx.lookup Γ i = some A := by
  induction h generalizing i with
  | nil =>
      cases hlook with
      | inl h1 => cases i <;> simp [Ctx.lookup] at h1
      | inr h2 => cases i <;> simp [Ctx.lookup] at h2
  | left _ ih =>
      cases i with
      | zero =>
          cases hlook with
          | inl h1 => simpa [lookup_cons_zero] using h1
          | inr h2 => simp [lookup_cons_zero] at h2
      | succ i =>
          simp [lookup_cons_succ] at hlook ⊢
          exact ih hlook
  | right _ ih =>
      cases i with
      | zero =>
          cases hlook with
          | inl h1 => simp [lookup_cons_zero] at h1
          | inr h2 => simpa [lookup_cons_zero] using h2
      | succ i =>
          simp [lookup_cons_succ] at hlook ⊢
          exact ih hlook
  | neither _ ih =>
      cases i with
      | zero =>
          cases hlook with
          | inl h1 => simp [lookup_cons_zero] at h1
          | inr h2 => simp [lookup_cons_zero] at h2
      | succ i =>
          simp [lookup_cons_succ] at hlook ⊢
          exact ih hlook

lemma split_extends_left {Γ Γ1 Γ2 : Ctx} (h : Split Γ Γ1 Γ2) :
    Ctx.Extends Γ Γ1 :=
  ⟨(split_length h).1, fun _ _ hA => split_lookup h (Or.inl hA)⟩

lemma split_extends_right {Γ Γ1 Γ2 : Ctx} (h : Split Γ Γ1 Γ2) :
    Ctx.Extends Γ Γ2 :=
  ⟨(split_length h).2, fun _ _ hA => split_lookup h (Or.inr hA)⟩

lemma extends_cons {Γ' Γ : Ctx} {a : Option Ty} (h : Ctx.Extends Γ' Γ) :
    Ctx.Extends (a :: Γ') (a :: Γ) := by
  refine ⟨by simp [h.1], ?_⟩
  intro i A hA
  cases i with
  | zero => simpa [lookup_cons_zero] using hA
  | succ i =>
      simp [lookup_cons_succ] at hA ⊢
      exact h.2 i A hA

lemma extends_none_to {Γ' Γ : Ctx} {a : Option Ty} (h : Ctx.Extends Γ' Γ) :
    Ctx.Extends (a :: Γ') (none :: Γ) := by
  refine ⟨by simp [h.1], ?_⟩
  intro i A hA
  cases i with
  | zero => simp [lookup_cons_zero] at hA
  | succ i =>
      simp [lookup_cons_succ] at hA ⊢
      exact h.2 i A hA

lemma extends_append_left (pre : Ctx) {Γ' Γ : Ctx} (h : Ctx.Extends Γ' Γ) :
    Ctx.Extends (pre ++ Γ') (pre ++ Γ) := by
  induction pre with
  | nil => exact h
  | cons a pre ih => exact extends_cons ih

end LambdaRhoCirc
