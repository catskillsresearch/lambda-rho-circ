module

public import LambdaRhoCirc.Semantics.Substitution

/-!
# Affine typing

The typing judgement is Table 3 of arXiv:2608.29380, together with the `let`
rule of Section 3.4. Contexts are lists of name-type pairs. Rules that
combine two premises (`⊸e`, `⊗`, and `let`) require the contexts to be
disjoint, which enforces affinity. Weakening is built into the axiom rules:
unused assumptions may remain in `Γ`.

The sum rule of the original `λ_ρ^∘` required `p_i ∈ (0, 1]`. Section 3.4
revises this: coefficients are real, may be negative, and still sum to one.
-/

@[expose] public section

namespace LambdaRhoCirc

/-- Typing contexts. -/
abbrev Ctx := List (Name × Ty)

namespace Ctx

/-- Look up a name in a context. Later bindings shadow earlier ones, though
well-formed contexts have unique names. -/
def lookup : Ctx → Name → Option Ty
  | [], _ => none
  | (y, A) :: Γ, x => if y = x then some A else lookup Γ x

/-- Names occurring in a context. -/
def names (Γ : Ctx) : List Name :=
  Γ.map Prod.fst

/-- Two contexts are disjoint when they share no names. -/
def Disjoint (Γ Δ : Ctx) : Prop :=
  ∀ x, x ∈ names Γ → x ∉ names Δ

/-- Concatenation of contexts. -/
def append (Γ Δ : Ctx) : Ctx :=
  Γ ++ Δ

end Ctx

/-- Affine typing judgement `Γ ⊢ t : A`. -/
inductive Typing : Ctx → Term → Ty → Prop where
  /-- Rule `ax` of Table 3. -/
  | ax {Γ : Ctx} {x : Name} {A : Ty} :
      Ctx.lookup Γ x = some A →
      Typing Γ (.var x) A
  /-- Rule `⊸i` of Table 3. -/
  | lolliI {Γ : Ctx} {x : Name} {t : Term} {A B : Ty} :
      Typing ((x, A) :: Γ) t B →
      Typing Γ (.lam x t) (.lolli A B)
  /-- Rule `⊸e` of Table 3. The contexts of the two premises are disjoint. -/
  | lolliE {Γ Δ : Ctx} {t r : Term} {A B : Ty} :
      Ctx.Disjoint Γ Δ →
      Typing Γ t (.lolli A B) →
      Typing Δ r A →
      Typing (Ctx.append Γ Δ) (.app t r) B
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
  | tensor {Γ Δ : Ctx} {t r : Term} {n m : Nat} :
      Ctx.Disjoint Γ Δ →
      Typing Γ t (.dens n) →
      Typing Δ r (.dens m) →
      Typing (Ctx.append Γ Δ) (.tensor t r) (.dens (n + m))
  /-- Rule `lc` of Table 3. Each branch is typed in the singleton context
  `x : n`, and there are `2^m` branches. -/
  | letcase {Γ : Ctx} {x : Name} {m n : Nat} {r : Term} {branches : List Term}
      {A : Ty} :
      branches.length = 2 ^ m →
      (∀ t ∈ branches, Typing [(x, .dens n)] t A) →
      Typing Γ r (.meas m n) →
      Typing Γ (.letcase x m r branches) A
  /-- Rule `+` of Table 3, revised in Section 3.4 so that coefficients may be
  negative. -/
  | sum {Γ : Ctx} {xs : List (ℝ × Term)} {A : Ty} :
      xs ≠ [] →
      (xs.map Prod.fst).sum = 1 →
      (∀ p ∈ xs, Typing Γ p.2 A) →
      Typing Γ (.sum xs) A
  /-- Rule `let` of Section 3.4. The body is typed with `n` fresh assumptions
  of type `1`, and the two contexts are disjoint. -/
  | qlet {Γ Δ : Ctx} {xs : List Name} {t s : Term} {n : Nat} {A : Ty} :
      xs.length = n →
      xs.Nodup →
      (∀ x ∈ xs, x ∉ Ctx.names Δ) →
      Ctx.Disjoint Γ Δ →
      Typing Γ t (.dens n) →
      Typing (xs.map (fun x => (x, Ty.dens 1)) ++ Δ) s A →
      Typing (Ctx.append Γ Δ) (.qlet xs t s) A

end LambdaRhoCirc
