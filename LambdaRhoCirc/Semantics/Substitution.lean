module

public import LambdaRhoCirc.Syntax.Terms

/-!
# Capture-avoiding substitution

The paper writes `t[r/x]` for capture-avoiding substitution and uses
Barendregt's convention (arXiv:2608.29380, Section 2.2). We implement the
same operation on named terms by renaming binders that would capture free
names of the substituted term.

The implementation is structurally recursive on a fuel parameter equal to
the size of the term, which is enough for every subterm substitution and
for the intermediate renaming of binders.

Simultaneous substitution of closed density-matrix constants, as in the
`let` and `letcase^∘` rules, is the fold of single substitutions.
-/

@[expose] public section

namespace LambdaRhoCirc
namespace Term

mutual
  /-- Constructor size of a term, used as substitution fuel. -/
  def size : Term → Nat
    | var _ => 1
    | lam _ body => size body + 1
    | app fn arg => size fn + size arg + 1
    | dens _ _ => 1
    | unitary _ _ t => size t + 1
    | meas _ t => size t + 1
    | tensor t r => size t + size r + 1
    | sum xs => sizeSum xs + 1
    | letcase _ _ scrut branches => size scrut + sizeList branches + 1
    | qlet _ src body => size src + size body + 1

  /-- Constructor size of a list of terms. -/
  def sizeList : List Term → Nat
    | [] => 0
    | t :: ts => size t + sizeList ts

  /-- Constructor size of a linear combination. -/
  def sizeSum : List (ℝ × Term) → Nat
    | [] => 0
    | p :: ps => size p.2 + sizeSum ps
end

/-- Fresh names for a list of binders, avoiding names in `body` and `r`. -/
def renameBinders (xs : List Name) (body r : Term) : List Name :=
  xs.foldl (fun acc _ =>
    let used := acc ++ occurringNames body ++ freeNames r
    acc ++ [used.foldr max 0 + 1]) []

/-- Fuel-driven capture-avoiding substitution. -/
def substFuel : Nat → Term → Name → Term → Term
  | 0, t, _, _ => t
  | fuel + 1, t, x, r =>
    match t with
    | var y => if y = x then r else var y
    | lam y body =>
        if y = x then
          lam y body
        else if y ∈ freeNames r then
          let y' := freshName [body, r]
          lam y' (substFuel fuel (substFuel fuel body y (var y')) x r)
        else
          lam y (substFuel fuel body x r)
    | app fn arg => app (substFuel fuel fn x r) (substFuel fuel arg x r)
    | dens n ρ => dens n ρ
    | unitary m U t => unitary m U (substFuel fuel t x r)
    | meas m t => meas m (substFuel fuel t x r)
    | tensor t u => tensor (substFuel fuel t x r) (substFuel fuel u x r)
    | sum xs => sum (xs.map fun p => (p.1, substFuel fuel p.2 x r))
    | letcase y m scrut branches =>
        let scrut' := substFuel fuel scrut x r
        if y = x then
          letcase y m scrut' branches
        else if y ∈ freeNames r then
          let y' := freshName (scrut :: r :: branches)
          let branches' := branches.map fun b => substFuel fuel b y (var y')
          letcase y' m scrut' (branches'.map fun b => substFuel fuel b x r)
        else
          letcase y m scrut' (branches.map fun b => substFuel fuel b x r)
    | qlet xs src body =>
        let src' := substFuel fuel src x r
        if x ∈ xs then
          qlet xs src' body
        else if xs.any (fun y => y ∈ freeNames r) then
          let ys := renameBinders xs body r
          let bodyRen :=
            (xs.zip ys).foldl (fun acc p => substFuel fuel acc p.1 (var p.2)) body
          qlet ys src' (substFuel fuel bodyRen x r)
        else
          qlet xs src' (substFuel fuel body x r)

/-- Capture-avoiding substitution `t[r/x]`. -/
def subst (t : Term) (x : Name) (r : Term) : Term :=
  substFuel (size t + 1) t x r

/-- Substitute a list of terms for a list of names. Extra names or terms are
ignored. The substituted terms in the `let` rule are closed density
matrices, so capture does not arise from those terms. -/
def substList (t : Term) (xs : List Name) (rs : List Term) : Term :=
  (xs.zip rs).foldl (fun acc p => subst acc p.1 p.2) t

end Term
end LambdaRhoCirc
