module

public import LambdaRhoCirc.Syntax.Terms

/-!
# De Bruijn renaming and substitution

The paper writes `t[r/x]` for capture-avoiding substitution
(arXiv:2608.29380, Section 2.2). With de Bruijn indices, renaming and
substitution are parallel maps on indices, lifted under binders. A `qlet`
with `n` bound variables lifts the map under those `n` binders at once.

The `let` and `letcase^∘` rules substitute closed density-matrix constants.
Those terms have no free indices, so lifting leaves them unchanged.
-/

@[expose] public section

namespace LambdaRhoCirc
namespace Term

/-- Lift a renaming under one binder. Index `0` stays `0`. -/
def liftRen (ρ : Nat → Nat) (i : Nat) : Nat :=
  Nat.casesOn i 0 fun j => ρ j + 1

/-- Lift a renaming under `n` binders. -/
def liftRenN : Nat → (Nat → Nat) → Nat → Nat
  | 0, ρ => ρ
  | n + 1, ρ => liftRen (liftRenN n ρ)

mutual
  /-- Apply a parallel renaming. -/
  def rename (ρ : Nat → Nat) : Term → Term
    | lam A B body => lam A B (rename (liftRen ρ) body)
    | var i => var (ρ i)
    | app fn arg => app (rename ρ fn) (rename ρ arg)
    | dens n ρm => dens n ρm
    | unitary m U t => unitary m U (rename ρ t)
    | meas m t => meas m (rename ρ t)
    | tensor t r => tensor (rename ρ t) (rename ρ r)
    | sum xs => sum (renameSum ρ xs)
    | letcase m scrut branches =>
        letcase m (rename ρ scrut) (renameList (liftRen ρ) branches)
    | qlet n src body =>
        qlet n (rename ρ src) (rename (liftRenN n ρ) body)

  /-- Rename every term in a list. -/
  def renameList (ρ : Nat → Nat) : List Term → List Term
    | t :: ts => rename ρ t :: renameList ρ ts
    | [] => []

  /-- Rename every term in a linear combination. -/
  def renameSum (ρ : Nat → Nat) : List (ℝ × Term) → List (ℝ × Term)
    | p :: ps => (p.1, rename ρ p.2) :: renameSum ρ ps
    | [] => []
end

/-- Lift a term under one binder. -/
def lift (t : Term) : Term :=
  rename Nat.succ t

/-- Lift a parallel substitution under one binder. Index `0` becomes the
new bound variable, and every other image is lifted. -/
def liftSubst (σ : Nat → Term) (i : Nat) : Term :=
  Nat.casesOn i (var 0) fun j => lift (σ j)

/-- Lift a parallel substitution under `n` binders. -/
def liftSubstN : Nat → (Nat → Term) → Nat → Term
  | 0, σ => σ
  | n + 1, σ => liftSubst (liftSubstN n σ)

mutual
  /-- Apply a parallel substitution. -/
  def subst (σ : Nat → Term) : Term → Term
    | lam A B body => lam A B (subst (liftSubst σ) body)
    | var i => σ i
    | app fn arg => app (subst σ fn) (subst σ arg)
    | dens n ρ => dens n ρ
    | unitary m U t => unitary m U (subst σ t)
    | meas m t => meas m (subst σ t)
    | tensor t r => tensor (subst σ t) (subst σ r)
    | sum xs => sum (substSum σ xs)
    | letcase m scrut branches =>
        letcase m (subst σ scrut) (substList (liftSubst σ) branches)
    | qlet n src body =>
        qlet n (subst σ src) (subst (liftSubstN n σ) body)

  /-- Substitute in every term of a list. -/
  def substList (σ : Nat → Term) : List Term → List Term
    | t :: ts => subst σ t :: substList σ ts
    | [] => []

  /-- Substitute in every term of a linear combination. -/
  def substSum (σ : Nat → Term) : List (ℝ × Term) → List (ℝ × Term)
    | p :: ps => (p.1, subst σ p.2) :: substSum σ ps
    | [] => []
end

/-- Substitute `r` for index `0` and decrease every higher index by one. -/
def subst0 (r : Term) (i : Nat) : Term :=
  Nat.casesOn i r fun j => var j

/-- Substitute the terms of `rs` for indices `0, …, rs.length - 1`, and
decrease every higher index by `rs.length`. -/
def substMany (rs : List Term) (i : Nat) : Term :=
  if h : i < rs.length then rs[i] else var (i - rs.length)

end Term
end LambdaRhoCirc
