module

public import LambdaRhoCirc.Quantum.Matrices

/-!
# Terms of the extended calculus

The grammar is Table 1 of arXiv:2608.29380, extended in Section 3.4 by the
construct `let x^{⊗n} = t in s` and by real linear combinations whose
coefficients sum to one but need not be positive.

Variables are de Bruijn indices. Index `0` is the innermost binder. This is
a change of representation from the paper's named syntax: capture-avoiding
substitution no longer needs renaming.

Sums are stored as lists of coefficient-term pairs. The paper treats `∑` as
associative and commutative; list order is an implementation detail of that
quotient.

The paper writes untyped abstractions `λx.t`. The denotation of an
application needs the argument type, and an untyped binder does not record
that type. Each abstraction therefore carries its domain and codomain,
`λ^{A ⊸ B}.t`. The typing rule `⊸i` checks those annotations. This is a
representational choice: the calculus, the rewrite rules, and the typing
judgement are otherwise the paper's.
-/

@[expose] public section

namespace LambdaRhoCirc

/-- Terms of the extended calculus, with de Bruijn indices. -/
inductive Term where
  /-- Variable, as a de Bruijn index. -/
  | var (i : Nat) : Term
  /-- Abstraction `λ^{A ⊸ B}.t`. The bound variable is index `0` in `body`.
  The annotations record the domain `A` and the codomain `B`. -/
  | lam (A B : Ty) (body : Term) : Term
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
