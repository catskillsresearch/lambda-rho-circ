[![Lean 4](https://img.shields.io/github/actions/workflow/status/catskillsresearch/lambda-rho-circ/build.yml?label=Lean%204)](https://github.com/catskillsresearch/lambda-rho-circ/actions/workflows/build.yml)

# Density-matrix lambda calculus in Lean 4

A Lean 4 formalization of the density-matrix lambda calculus of Díaz-Caro and Miguez, *A quantum let within the lambda calculus* ([arXiv:2608.29380](https://arxiv.org/abs/2608.29380)). That calculus extends `λ_ρ^∘` from Díaz-Caro, *A lambda calculus for density matrices with classical and probabilistic controls* ([arXiv:1705.00097](https://arxiv.org/abs/1705.00097)).

The blueprint file [`lambda-rho-circ-blueprint-mpe.md`](lambda-rho-circ-blueprint-mpe.md) is a conceptual sketch. Where the sketch differs from the 2026 paper, the paper is the source of truth. The differences are recorded below. The Qiskit compilation part of the blueprint is a later stage.

## Build

```sh
lake exe cache get
lake build
```

The project uses Lean `v4.37.1` and Mathlib `v4.37.1`. Every Lean file uses the module system. CI rejects warnings, `sorry`, and `axiom`.

## Dependency decision

Timeroot/Lean-QuantumInfo is Apache-2.0 and is currently on Lean `v4.33.0`. Its quantum-information library now lives mainly in [Physlib](https://github.com/leanprover-community/physlib) under `QuantumInfo/`, and the present Lean-QuantumInfo tree depends on Physlib. Stage 1 needs complex matrices, Kronecker products, traces, Hermitian and positive-semidefinite predicates, and explicit Pauli matrices. Mathlib already provides the matrix layer. The extended calculus also forms real linear combinations whose coefficients may be negative, so bundled mixed-state types such as `MState` are a poor fit for the syntax of terms. This repository therefore uses Mathlib matrices and does not depend on Lean-QuantumInfo. No Lean-QuantumInfo or Physlib code is vendored.

Mathlib is a pinned Lake dependency. Credit for that library belongs to the Mathlib contributors.

## Design choices

* Types are the paper's `n`, `(m, n)`, and `A ⊸ B`.
* Terms follow Table 1, plus `let x^{⊗n} = t in s`. Lambda abstractions are untyped.
* Variables are de Bruijn indices. Index `0` is the innermost binder. This changes the representation, not the calculus: the paper's named syntax and Barendregt convention are replaced by index substitution.
* Contexts are functions from de Bruijn indices to optional types. `none` is an unused slot. Binary rules split a context pointwise: a used slot belongs to exactly one side. Exchange is unnecessary for Subject Reduction and Progress because the de Bruijn order is fixed.
* Linear combinations are lists of real coefficient-term pairs. The paper treats sums as associative and commutative.
* Density-matrix constants are raw `2^n × 2^n` complex matrices. The typing rule `ax_ρ` requires the density-matrix predicate of Definition 2.1.
* The `let` rule uses an explicit combined Pauli decomposition. Proposition 3.1 is proved: the decomposition reconstructs a Hermitian matrix, and the coefficients of a density matrix sum to one. No axiom is used.
* When a Born probability vanishes, the post-measurement formula of the paper is undefined. The rewrite rule still multiplies that branch by zero, and the implementation fills the branch with the maximally mixed state.

## Differences between the blueprint sketch and the paper

Each item is a revision of the sketch toward the paper.

1. Types. The sketch has `bit`, `qbit_n`, `A ⊗ B`, `A ⊸ B`, and `!A`. The paper has `n`, `(m, n)`, and `A ⊸ B`. Classical bits and the `!` modality are part of Selinger-Valiron calculi, not of `λ_ρ^∘`.
2. Contexts. The sketch splits contexts so that bits and `!A` may be duplicated. The paper's system is affine for every type. Variables may be discarded and may not be duplicated.
3. Measurement. The sketch reduces `meas ρ` to a convex sum of `true ⊗ ρ_0` and `false ⊗ ρ_1`. In the paper, `π^m ρ^n` is a value. The Born-rule split happens only under `letcase^∘`.
4. Coefficients. The sketch uses convex weights. The 2026 extension allows negative real coefficients whose sum is still one, because the Pauli spectral decomposition of an entangled state is not a convex combination.
5. Binders. The sketch annotates lambdas with types and uses de Bruijn indices. The paper uses untyped `λx.t` and named variables. The formalization keeps the paper's untyped abstractions and uses de Bruijn indices, so substitution does not rename binders.
6. Extra sketch constructors. Bits, conditionals, a zero term, and a separate scalar multiplication former are absent from Table 1.
7. Adequacy. The sketch asks for reduction of a closed `qbit_n` term to a single density matrix equal to its denotation. The paper states adequacy as observational equivalence of denotationally equal closed terms, because function types admit distinct normal forms with the same denotation.
8. Trace preservation. The sketch asks that a closed term of type `qbit_n` have trace one. The paper's ground type `n` is interpreted as density matrices, and the metatheorems proved in the paper are Subject Reduction, Progress, Strong Normalisation, Soundness, and Adequacy, together with discard as partial trace.

Two further revisions follow the paper's own proofs rather than the sketch.

* Combining two identical summands is included in the rewrite system because the Progress argument of Appendix C.3 uses it. The merge applies at arbitrary positions, matching the paper's commutative treatment of sums. Adjacent transposition is not a rewrite rule, because swapping two summands twice is a loop and would defeat strong normalisation.
* The typing rules for `U^m` and `π^m` record the side condition `m ≤ n` from the type grammar.
* A real combination of density matrices with negative coefficients need not be positive semidefinite. Appendix C.2 treats the collapse `∑ p_i ρ_i → ρ'` by rule `ax_ρ`, which requires `ρ'` to be a density matrix. The collapse rule therefore fires only when the weighted sum is a density matrix. A convex combination always satisfies that side condition. A well-typed sum of density matrices whose weighted sum is not positive semidefinite does not collapse; Progress will have to account for that normal form.

## Representation check before the later proofs

The syntax now uses de Bruijn indices. Named capture-avoiding substitution needed fuel and binder renaming, which would make the substitution lemma and the later Subject Reduction proof heavier. Intrinsically typed terms would make the untyped reduction relation and the open-term Progress argument harder, so the syntax stays untyped.

Contexts are functions rather than lists. A pointwise split needs no length invariant, and weakening is the statement that every used slot of the smaller context is used, with the same type, in the larger one.

Substitution and renaming are parallel maps, lifted under binders and under the `n` binders of `let`. The general renaming lemma and the general substitution lemma are proved. Renaming is injective on used indices. Substitution assigns each used source variable a resource context contained in the target, and those resource contexts are disjoint. The beta instance and the simultaneous substitution of `n` closed terms for the binders of `let` follow from that invariant, with no leftover side hypotheses.

`sumApp` duplicates the argument, as in Table 2. Remark 5.2 records that this replication is why a simple decreasing measure is not obvious. Strong normalisation will follow the paper and add the projection rules of Appendix C.4.

The guarded collapse stays in place. Negative coefficients are treated as arising from `let` reduction. Nested sums need a closer check than the earlier claim that flattening is unnecessary. The well-typed term `1/2 * (2 |0⟩⟨0| + (-1) |1⟩⟨1|) + 1/2 * |1⟩⟨1|` has a non-positive inner sum, while the outer combination is `|0⟩⟨0|`. Guarded collapse does not fire on the inner sum, and the outer summands are not density constants, so the term is stuck even though its denotation is a density matrix. That term uses a negative coefficient in the source. A convex source program can still produce a nested sum after `let x = ρ in ∑ p_j (f_j x)`, but if the inner coefficients are convex and each summand becomes a density matrix, the inner total is positive and collapses. A `letcase` whose branch discards its variable, applied to a signed sum of measurements, reduces to a signed combination of the branch result; when that combination is a density matrix, collapse can still fire. Progress and Adequacy wait on Soundness.

The interpretation follows Section 4 over raw operators. Ground types are matrices and function types are plain functions, with pointwise sums. The environment is total and independent of the context. The denotation is the relation `Denotes θ Γ t A v`, covering every constructor. The context index is the smallest remedy for argument-type ambiguity: an untyped lookup lets a well-typed application receive two denotations. Application and tensor use one context on both sides, so the relation does not split contexts and does not use `Classical.choose`. Totality on well-typed terms is proved. Uniqueness and the semantic substitution lemma are not yet proved. Linearity, and preservation of affine combinations, are left for the next stage: they are needed for `letcaseSum` and for the positivity argument. Values that flow through variables operationally have trace one, so the relevant property there is preservation of affine combinations.

## Status

| # | Result | Status |
| --- | --- | --- |
| 1 | Lake project with pinned Mathlib | Implemented |
| 2 | Syntax of types and terms, Tables 1 and 3, with de Bruijn indices | Implemented |
| 3 | Affine typing, Table 3 and the `let` rule, with functional contexts | Implemented |
| 4 | Parallel de Bruijn renaming and substitution | Implemented |
| 5 | Values, Definition 2.2 | Implemented |
| 6 | Reduction, Tables 2 and 4 | Implemented |
| 7 | Combined Pauli decomposition as a computation | Implemented |
| 8 | Combined-decomposition components are single-qubit density matrices | Proved |
| 9 | Pauli expansion of an `n`-qubit matrix, Equation (1) | Proved |
| 10 | Proposition 3.1, reconstruction and coefficient sum | Proved |
| 11 | Matrix lemmas for unitary evolution, tensor, weighted sums, and measurement | Proved |
| 12 | Pauli Hermitian matrices, all eigenprojectors, and spectral decomposition of each Pauli matrix | Proved |
| 13 | Substitution lemma, Appendix C.1 | Proved |
| 14 | Subject Reduction, Theorem 5.1 | Proved |
| 15 | Progress, Theorem 5.2 | Pending |
| 16 | Strong Normalisation, Theorem 5.3 | Pending |
| 17 | Denotational semantics, Section 4 | Pending |
| 18 | Soundness, Theorem 5.4 | Pending |
| 19 | Adequacy, Theorem 5.5 | Pending |
| 20 | Discard as partial trace, Proposition 5.1 | Pending |
| 21 | Teleportation and bit-flip examples | Pending |
| 22 | Qiskit compilation from the blueprint | Pending |

Finished theorems will be marked Proved.

## Layout

* [`LambdaRhoCirc/Syntax/Types.lean`](LambdaRhoCirc/Syntax/Types.lean) types
* [`LambdaRhoCirc/Syntax/Terms.lean`](LambdaRhoCirc/Syntax/Terms.lean) terms
* [`LambdaRhoCirc/Quantum/Matrices.lean`](LambdaRhoCirc/Quantum/Matrices.lean) density matrices and quantum operations
* [`LambdaRhoCirc/Quantum/Pauli.lean`](LambdaRhoCirc/Quantum/Pauli.lean) Pauli decomposition used by `let`
* [`LambdaRhoCirc/Quantum/MatrixLemmas.lean`](LambdaRhoCirc/Quantum/MatrixLemmas.lean) density preservation for the matrix rewrite rules
* [`LambdaRhoCirc/Quantum/PauliLemmas.lean`](LambdaRhoCirc/Quantum/PauliLemmas.lean) Pauli spectral facts used by Proposition 3.1
* [`LambdaRhoCirc/Quantum/PauliProp.lean`](LambdaRhoCirc/Quantum/PauliProp.lean) Proposition 3.1, reconstruction and coefficient sum
* [`LambdaRhoCirc/Semantics/Substitution.lean`](LambdaRhoCirc/Semantics/Substitution.lean) de Bruijn substitution
* [`LambdaRhoCirc/Semantics/Typing.lean`](LambdaRhoCirc/Semantics/Typing.lean) affine typing with functional contexts
* [`LambdaRhoCirc/Semantics/SubstitutionLemma.lean`](LambdaRhoCirc/Semantics/SubstitutionLemma.lean) renaming and substitution lemmas
* [`LambdaRhoCirc/Semantics/Values.lean`](LambdaRhoCirc/Semantics/Values.lean) values
* [`LambdaRhoCirc/Semantics/Reduction.lean`](LambdaRhoCirc/Semantics/Reduction.lean) reduction
* [`LambdaRhoCirc/Semantics/SubjectReduction.lean`](LambdaRhoCirc/Semantics/SubjectReduction.lean) Subject Reduction, Theorem 5.1
* [`LambdaRhoCirc/Semantics/Denotational.lean`](LambdaRhoCirc/Semantics/Denotational.lean) relational denotational semantics over raw operators

## References

* A. Díaz-Caro and T. Miguez, *A quantum let within the lambda calculus*, [arXiv:2608.29380](https://arxiv.org/abs/2608.29380).
* A. Díaz-Caro, *A lambda calculus for density matrices with classical and probabilistic controls*, [arXiv:1705.00097](https://arxiv.org/abs/1705.00097).
* The Mathlib Community, [Mathlib](https://github.com/leanprover-community/mathlib4).
