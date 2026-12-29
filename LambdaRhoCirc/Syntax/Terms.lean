module

public import LambdaRhoCirc.Quantum.Matrices

/-!
# Terms of the extended calculus

The grammar is Table 1 of arXiv:2608.29380, extended in Section 3.4 by the
construct `let x^{⊗n} = t in s` and by real linear combinations whose
coefficients sum to one but need not be positive.

Variables are de Bruijn indices. Index `0` is the innermost binder. This is
a change of representation from the paper's named syntax: the typing rules,
values, and reduction steps are unchanged, and capture-avoiding substitution
no longer needs renaming.

Sums are stored as lists of coefficient-term pairs. The paper treats `∑` as
associative and commutative; list order is an implementation detail of that
quotient.

Lambda abstractions are untyped, matching the paper. The blueprint sketch
annotated binders with types. Those annotations are not in Table 1.
-/

@[expose] public section

namespace LambdaRhoCirc

/-- Terms of the extended calculus, with de Bruijn indices. -/
inductive Term where
  /-- Variable, as a de Bruijn index. -/
  | var (i : Nat) : Term
  /-- Abstraction `λ.t`. The bound variable is index `0` in `body`. -/
  | lam (body : Term) : Term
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
  /-- `letcase^∘ x = r in {t_0, …, t_{2^m - 1}}`. The branch variable is
  index `0` in each branch. The index `m` records the number of measured
  qubits, so the branch list is expected to have length `2^m`. -/
  | letcase (m : Nat) (scrut : Term) (branches : List Term) : Term
  /-- `let x^{⊗n} = t in s`. The `n` bound variables are indices
  `0, …, n-1` in `body`, with index `0` standing for the first factor. -/
  | qlet (n : Nat) (src body : Term) : Term

namespace Term

/-- Density-matrix terms, used by several rewrite rules of Table 2. -/
def isDens : Term → Bool
  | dens _ _ => true
  | _ => false

end Term

end LambdaRhoCirc
