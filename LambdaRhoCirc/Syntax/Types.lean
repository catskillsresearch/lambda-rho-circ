module

public import Mathlib.Data.Nat.Basic

/-!
# Types of the extended calculus

The type grammar is the one of Díaz-Caro and Miguez, arXiv:2608.29380,
Section 2.2 and Table 3, inherited from `λ_ρ^∘` (Díaz-Caro, arXiv:1705.00097,
Table 8). A type is an `n`-qubit density-matrix type `n`, a measurement type
`(m, n)` with the intended side condition `m ≤ n`, or a linear function type
`A ⊸ B`.

The blueprint sketch used classical bits, tensor types, and a `!` modality.
Those formers are absent from the paper, so they are not part of this syntax.
-/

@[expose] public section

namespace LambdaRhoCirc

/-- Types `A := n | (m, n) | A ⊸ A` of arXiv:2608.29380, Table 3. -/
inductive Ty where
  /-- The type `n` of an `n`-qubit density matrix. -/
  | dens (n : Nat) : Ty
  /-- The type `(m, n)` of a measurement of `m` qubits of an `n`-qubit state. -/
  | meas (m n : Nat) : Ty
  /-- The linear function type `A ⊸ B`. -/
  | lolli (A B : Ty) : Ty
  deriving DecidableEq, Repr

namespace Ty

/-- Intended well-formedness side condition `m ≤ n` on measurement types,
recorded in the type grammar of Table 3. -/
def WellFormed : Ty → Prop
  | dens _ => True
  | meas m n => m ≤ n
  | lolli A B => WellFormed A ∧ WellFormed B

end Ty

/-- Variable names. The paper uses names with Barendregt's convention; we use
natural numbers and capture-avoiding substitution. -/
abbrev Name := Nat

end LambdaRhoCirc
