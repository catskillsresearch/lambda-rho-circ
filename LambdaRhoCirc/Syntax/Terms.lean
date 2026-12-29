module

public import LambdaRhoCirc.Quantum.Matrices

/-!
# Terms of the extended calculus

The grammar is Table 1 of arXiv:2608.29380, extended in Section 3.4 by the
construct `let x^{⊗n} = t in s` and by real linear combinations whose
coefficients sum to one but need not be positive.

Sums are stored as lists of coefficient-term pairs. The paper treats `∑` as
associative and commutative; list order is an implementation detail of that
quotient.

Lambda abstractions are untyped, matching the paper. The blueprint sketch
annotated binders with types and added bits, conditionals, a zero term, and
scalar multiplication as a separate former. Those constructors are not in
Table 1.
-/

@[expose] public section

namespace LambdaRhoCirc

/-- Terms of the extended calculus. -/
inductive Term where
  /-- Variable `x`. -/
  | var (x : Name) : Term
  /-- Abstraction `λx.t`. -/
  | lam (x : Name) (body : Term) : Term
  /-- Application `t r`. -/
  | app (fn arg : Term) : Term
  /-- Density-matrix constant `ρ^n`. -/
  | dens (n : Nat) (ρ : Op n) : Term
  /-- Unitary application `U^m t`. -/
  | unitary (m : Nat) (U : Op m) (t : Term) : Term
  /-- Measurement `π^m t`. -/
  | meas (m : Nat) (t : Term) : Term
  /-- Tensor `t ⊗ r`. -/
  | tensor (t r : Term) : Term
  /-- Linear combination `∑ p_i t_i`. -/
  | sum (summands : List (ℝ × Term)) : Term
  /-- `letcase^∘ x = r in {t_0, …, t_{2^m - 1}}`. The index `m` records the
  number of measured qubits, so the branch list is expected to have length
  `2^m`. -/
  | letcase (x : Name) (m : Nat) (scrut : Term) (branches : List Term) : Term
  /-- `let x^{⊗n} = t in s`. The list `xs` has length `n` and binds
  `x_1, …, x_n` in `body`. -/
  | qlet (xs : List Name) (src body : Term) : Term

namespace Term

/-- Density-matrix terms, used by several rewrite rules of Table 2. -/
def isDens : Term → Bool
  | dens _ _ => true
  | _ => false

mutual
  /-- Free names of a term. -/
  def freeNames : Term → List Name
    | var x => [x]
    | lam x body => (freeNames body).erase x
    | app fn arg => freeNames fn ++ freeNames arg
    | dens _ _ => []
    | unitary _ _ t => freeNames t
    | meas _ t => freeNames t
    | tensor t r => freeNames t ++ freeNames r
    | sum xs => freeNamesSum xs
    | letcase x _ scrut branches =>
        freeNames scrut ++ (freeNamesList branches).erase x
    | qlet xs src body =>
        freeNames src ++ xs.foldl (fun acc x => acc.erase x) (freeNames body)

  /-- Free names of a list of terms. -/
  def freeNamesList : List Term → List Name
    | [] => []
    | t :: ts => freeNames t ++ freeNamesList ts

  /-- Free names of the terms in a linear combination. -/
  def freeNamesSum : List (ℝ × Term) → List Name
    | [] => []
    | p :: ps => freeNames p.2 ++ freeNamesSum ps
end

mutual
  /-- All names occurring in a term, free or bound. -/
  def occurringNames : Term → List Name
    | var x => [x]
    | lam x body => x :: occurringNames body
    | app fn arg => occurringNames fn ++ occurringNames arg
    | dens _ _ => []
    | unitary _ _ t => occurringNames t
    | meas _ t => occurringNames t
    | tensor t r => occurringNames t ++ occurringNames r
    | sum xs => occurringNamesSum xs
    | letcase x _ scrut branches =>
        x :: occurringNames scrut ++ occurringNamesList branches
    | qlet xs src body => xs ++ occurringNames src ++ occurringNames body

  /-- All names occurring in a list of terms. -/
  def occurringNamesList : List Term → List Name
    | [] => []
    | t :: ts => occurringNames t ++ occurringNamesList ts

  /-- All names occurring in a linear combination. -/
  def occurringNamesSum : List (ℝ × Term) → List Name
    | [] => []
    | p :: ps => occurringNames p.2 ++ occurringNamesSum ps
end

/-- A name that does not occur in any of the given terms. -/
def freshName (ts : List Term) : Name :=
  (occurringNamesList ts).foldr max 0 + 1

end Term

end LambdaRhoCirc
