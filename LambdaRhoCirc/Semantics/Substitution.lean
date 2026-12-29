module

public import LambdaRhoCirc.Syntax.Terms

/-!
# De Bruijn substitution

The paper writes `t[r/x]` for capture-avoiding substitution
(arXiv:2608.29380, Section 2.2). With de Bruijn indices the same operation
is index substitution: free indices at or above the substitution point are
shifted, and the substituted term is lifted under binders.

The `let` and `letcase^∘` rules substitute closed density-matrix constants.
Those terms have no free indices, so lifting leaves them unchanged.
-/

@[expose] public section

namespace LambdaRhoCirc
namespace Term

mutual
  /-- Raise free indices that are at least `cutoff` by `d`. -/
  def shift (d cutoff : Nat) : Term → Term
    | var i => if i < cutoff then var i else var (i + d)
    | lam body => lam (shift d (cutoff + 1) body)
    | app fn arg => app (shift d cutoff fn) (shift d cutoff arg)
    | dens n ρ => dens n ρ
    | unitary m U t => unitary m U (shift d cutoff t)
    | meas m t => meas m (shift d cutoff t)
    | tensor t r => tensor (shift d cutoff t) (shift d cutoff r)
    | sum xs => sum (shiftSum d cutoff xs)
    | letcase m scrut branches =>
        letcase m (shift d cutoff scrut) (shiftList d (cutoff + 1) branches)
    | qlet n src body =>
        qlet n (shift d cutoff src) (shift d (cutoff + n) body)

  /-- Shift every term in a list. -/
  def shiftList (d cutoff : Nat) : List Term → List Term
    | [] => []
    | t :: ts => shift d cutoff t :: shiftList d cutoff ts

  /-- Shift every term in a linear combination. -/
  def shiftSum (d cutoff : Nat) : List (ℝ × Term) → List (ℝ × Term)
    | [] => []
    | p :: ps => (p.1, shift d cutoff p.2) :: shiftSum d cutoff ps
end

/-- Lift a term under one binder. -/
def lift (t : Term) : Term :=
  shift 1 0 t

mutual
  /-- Substitute `s` for the variable of index `k`. Indices above `k` are
  decreased by one, and `s` is lifted by `k` so that its own free indices
  remain free. -/
  def subst (k : Nat) (s : Term) : Term → Term
    | var i =>
        if i < k then var i
        else if i = k then shift k 0 s
        else var (i - 1)
    | lam body => lam (subst (k + 1) s body)
    | app fn arg => app (subst k s fn) (subst k s arg)
    | dens n ρ => dens n ρ
    | unitary m U t => unitary m U (subst k s t)
    | meas m t => meas m (subst k s t)
    | tensor t r => tensor (subst k s t) (subst k s r)
    | sum xs => sum (substSum k s xs)
    | letcase m scrut branches =>
        letcase m (subst k s scrut) (substList (k + 1) s branches)
    | qlet n src body =>
        qlet n (subst k s src) (subst (k + n) s body)

  /-- Substitute in every term of a list. -/
  def substList (k : Nat) (s : Term) : List Term → List Term
    | [] => []
    | t :: ts => subst k s t :: substList k s ts

  /-- Substitute in every term of a linear combination. -/
  def substSum (k : Nat) (s : Term) : List (ℝ × Term) → List (ℝ × Term)
    | [] => []
    | p :: ps => (p.1, subst k s p.2) :: substSum k s ps
end

/-- Substitute `s` for index `0`, then drop that binder. -/
def subst0 (s t : Term) : Term :=
  subst 0 s t

/-- Substitute closed terms for indices `0, …, rs.length - 1`. After each
substitution the next bound index becomes `0`. This is the simultaneous
substitution used by the `let` rule when every substituted term is a closed
density matrix. -/
def substMany : List Term → Term → Term
  | [], t => t
  | r :: rs, t => substMany rs (subst0 r t)

end Term
end LambdaRhoCirc
