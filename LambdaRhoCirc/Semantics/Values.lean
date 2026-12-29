module

public import LambdaRhoCirc.Syntax.Terms

/-!
# Values

Definition 2.2 of arXiv:2608.29380. A measurement `π^m ρ^n` is a value,
because measurement reduces only under `letcase^∘`. Linear combinations of
pairwise distinct hat-values are themselves hat-values.
-/

@[expose] public section

namespace LambdaRhoCirc

mutual
  /-- Hat-values `ŵ := λx.t | π^m ρ^n | ∑ p_i ŵ_i` of Definition 2.2. -/
  inductive HatValue : Term → Prop where
    | lam (x : Name) (t : Term) : HatValue (.lam x t)
    | measDens (m n : Nat) (ρ : Op n) : HatValue (.meas m (.dens n ρ))
    | sum {xs : List (ℝ × Term)} :
        xs ≠ [] →
        (∀ p ∈ xs, HatValue p.2) →
        (∀ p ∈ xs, ∀ q ∈ xs, p.2 = q.2 → p = q) →
        HatValue (.sum xs)

  /-- Values `v := ŵ | ρ^n` of Definition 2.2. -/
  inductive Value : Term → Prop where
    | hat {t : Term} : HatValue t → Value t
    | dens (n : Nat) (ρ : Op n) : Value (.dens n ρ)
end

end LambdaRhoCirc
