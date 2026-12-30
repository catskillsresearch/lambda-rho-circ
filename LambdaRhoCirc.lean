module

public import LambdaRhoCirc.Syntax.Types
public import LambdaRhoCirc.Syntax.Terms
public import LambdaRhoCirc.Quantum.Matrices
public import LambdaRhoCirc.Quantum.Pauli
public import LambdaRhoCirc.Quantum.MatrixLemmas
public import LambdaRhoCirc.Quantum.PauliLemmas
public import LambdaRhoCirc.Quantum.PauliProp
public import LambdaRhoCirc.Quantum.PartialTrace
public import LambdaRhoCirc.Semantics.Substitution
public import LambdaRhoCirc.Semantics.Typing
public import LambdaRhoCirc.Semantics.SubstitutionLemma
public import LambdaRhoCirc.Semantics.Values
public import LambdaRhoCirc.Semantics.Reduction
public import LambdaRhoCirc.Semantics.SubjectReduction
public import LambdaRhoCirc.Semantics.Denotational
public import LambdaRhoCirc.Semantics.SemanticSubstitution
public import LambdaRhoCirc.Semantics.Progress
public import LambdaRhoCirc.Semantics.StrongNormalisation
public import LambdaRhoCirc.Semantics.Soundness
public import LambdaRhoCirc.Semantics.Repaired.Denotational
public import LambdaRhoCirc.Semantics.Repaired.Substitution
public import LambdaRhoCirc.Semantics.Repaired.Soundness
public import LambdaRhoCirc.Semantics.Discard
public import LambdaRhoCirc.Semantics.Adequacy
public import LambdaRhoCirc.Semantics.Repaired.Adequacy
public import LambdaRhoCirc.Examples.Gates
public import LambdaRhoCirc.Examples.Terms
public import LambdaRhoCirc.Examples.Typing
public import LambdaRhoCirc.Examples.Correctness
public import LambdaRhoCirc.Examples.TeleportEntries
public import LambdaRhoCirc.Semantics.Circuit.Reverse

/-!
# Density-matrix lambda calculus with a quantum let

A Lean 4 formalization of the extended calculus of
Díaz-Caro and Miguez, *A quantum let within the lambda calculus*
(arXiv:2608.29380), which extends `λ_ρ^∘` from Díaz-Caro,
arXiv:1705.00097.
-/

public section
