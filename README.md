[![Lean 4](https://img.shields.io/github/actions/workflow/status/catskillsresearch/lambda-rho-circ/build.yml?label=Lean%204)](https://github.com/catskillsresearch/lambda-rho-circ/actions/workflows/build.yml)

# Density-matrix lambda calculus in Lean 4

A Lean 4 formalization of the density-matrix lambda calculus of Díaz-Caro and Miguez, *A quantum let within the lambda calculus* ([arXiv:2608.29380](https://arxiv.org/abs/2608.29380)). That calculus extends `λ_ρ^∘` from Díaz-Caro, *A lambda calculus for density matrices with classical and probabilistic controls* ([arXiv:1705.00097](https://arxiv.org/abs/1705.00097)).

The blueprint file [`lambda-rho-circ-blueprint-mpe.md`](lambda-rho-circ-blueprint-mpe.md) is a conceptual sketch. Where the sketch differs from the 2026 paper, the paper is the source of truth. Where the sketch differs from the Lean code, the Lean code takes precedence. The differences are recorded below. The circuit operational semantics from the blueprint is formalized as an addition beyond the paper (row 24).

The full English writeup is [`LambdaRhoCirc.pdf`](LambdaRhoCirc.pdf), the standalone submission archive is [`lambda-rho-circ-hexagon.zip`](lambda-rho-circ-hexagon.zip), and the Palomar verification setup lives in [`LambdaRhoCircComparator/Challenge.lean`](LambdaRhoCircComparator/Challenge.lean), [`LambdaRhoCircComparator/Solution.lean`](LambdaRhoCircComparator/Solution.lean), [`comparator.json`](comparator.json), [`formalization.yaml`](formalization.yaml), and [`model-cards.md`](model-cards.md). `LambdaRhoCircComparator/Challenge.lean` imports only Mathlib (934 lines, 59.1 KiB), contains its own copies of the definitions, and states all 28 compared theorems. Readers should audit the definitions in the pinned `LambdaRhoCircComparator/Challenge.lean` at the submitted commit; comments are omitted from the packed Challenge to stay under Palomar's 1,000-line cap, while full docstrings and mathematical narrative live in this README, `formalization.yaml`, and the library modules under `LambdaRhoCirc/`. The repository is licensed under Apache-2.0 ([`LICENSE`](LICENSE)).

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

* Reduction is the one-step relation `Step`, comprising rewrite rules and congruences. Progress and Strong Normalisation are proved for this relation. Its unrestricted beta rule, `(λ^{A ⊸ B}.t) r → t[r/x]`, substitutes any argument `r`, including a reducible non-value. Congruence allows either side of an application to reduce.
* Types are the paper's `n`, `(m, n)`, and `A ⊸ B`.
* Terms follow Table 1, plus `let x^{⊗n} = t in s`. Abstractions carry their domain and codomain, `λ^{A ⊸ B}.t`, so the denotation of an application is a function of the term.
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
5. Binders. The sketch annotates lambdas with types and uses de Bruijn indices. The paper uses untyped `λx.t` and named variables. The formalization uses de Bruijn indices, so substitution does not rename binders, and annotates each abstraction with its domain and codomain so the denotation does not depend on a typing derivation.
6. Extra sketch constructors. Bits, conditionals, a zero term, and a separate scalar multiplication former are absent from Table 1.
7. Adequacy. The sketch asks for reduction of a closed `qbit_n` term to a single density matrix equal to its denotation. The paper states adequacy as observational equivalence of denotationally equal closed terms, because function types admit distinct normal forms with the same denotation.
8. Trace preservation. The sketch asks that a closed term of type `qbit_n` have trace one. The paper's ground type `n` is interpreted as density matrices, and the metatheorems proved in the paper are Subject Reduction, Progress, Strong Normalisation, Soundness, and Adequacy, together with discard as partial trace.

Two further revisions follow the paper's own proofs rather than the sketch.

* Combining two identical summands is included in the rewrite system because the Progress argument of Appendix C.3 uses it. The merge applies at arbitrary positions, matching the paper's commutative treatment of sums. Adjacent transposition is not a rewrite rule, because swapping two summands twice is a loop and would defeat strong normalisation.
* The typing rules for `U^m` and `π^m` record the side condition `m ≤ n` from the type grammar.
* A real combination of density matrices with negative coefficients need not be positive semidefinite. Table 2 collapses `∑ p_i ρ_i` with no side condition. Appendix C.2 types the collapsed matrix by `ax_ρ`, which requires a density matrix. The closed term `2 |0⟩⟨0| + (-1) |1⟩⟨1|` has type `1` and reduces to `2 |0⟩⟨0| - |1⟩⟨1|`, which is not positive semidefinite. Theorem 5.1 therefore fails for this calculus. The other cases of Appendix C.2 are proved for derivations in which every collapse happens to produce a density matrix.

* The blueprint sketch describes call-by-value evaluation. The formalized reduction `Step` has an unrestricted beta rule and allows either side of an application to reduce (see Design choices).

## Representation check before the later proofs

The syntax uses de Bruijn indices. Named capture-avoiding substitution needed fuel and binder renaming. Abstractions carry type annotations, which is a representational choice for the denotational semantics. The reduction relation remains defined on the annotated syntax.

Contexts are functions rather than lists. A pointwise split needs no length invariant, and weakening is the statement that every used slot of the smaller context is used, with the same type, in the larger one.

Substitution and renaming are parallel maps, lifted under binders and under the `n` binders of `let`. The general renaming lemma and the general substitution lemma are proved. Renaming is injective on used indices. Substitution assigns each used source variable a resource context contained in the target, and those resource contexts are disjoint. The beta instance and the simultaneous substitution of `n` closed terms for the binders of `let` follow from that invariant, with no leftover side hypotheses.

`sumApp` duplicates the argument, as in Table 2. Remark 5.2 records that this replication is why a simple decreasing measure is not obvious. Strong normalisation follows Appendix C.4 by augmenting `Step` with the projection rule `∑ p_i t_i →_ext t_j` and using Girard's reducibility candidates (`Red`); because the proof does not depend on Subject Reduction, Theorem 5.3 holds as stated for every well-typed term (open or closed) of the original calculus.

The denotation follows Section 4. It is a total function of the term and a total environment. Ground values are raw matrices, and function values are plain functions with pointwise addition and scaling. `letcase^∘` uses the same `postMeas` operation as the rewrite rule. `let` uses the combined decomposition. The semantic substitution lemma is proved for parallel substitution, for beta substitution, and for `substMany`.

Progress is proved in the open-term form of Appendix C.3, and Theorem 5.2 follows for the empty context. Sums are lists, so a nested sum is a different term from its flattening. The paper treats `∑` as associative, which identifies those two terms. The proof uses the list reading. A well-typed sum of type `n` is never a value, and a nested sum reduces by congruence when an inner summand reduces. Table 2 has no flattening rule, and the closed theorem does not need one.

The refined semantics (Lean namespace `Repaired`) is a constructive refinement of Section 4. A measurement type `(m, n)` is interpreted as a formal real linear combination of matrices, `Op n →₀ ℝ`, rather than as their matrix sum. `π^m t` (`meas`) stores the input matrix of `t` with weight one. `letcase^∘` computes Born weights and post-measurement states separately for each stored matrix, evaluates the branches on those states, and then combines the branch results with the stored coefficients, which is what the reduction rules do. Every other clause is unchanged. Under this interpretation, semantic substitution, type preservation of denotation, and soundness hold for every reduction rule, including `letcaseSum`. The counterexample to the original semantics is sound under this refinement. On a single measurement, the refined and original `letcase^∘` clauses agree for ground-typed branches. Later stages use the refined semantics.

A well-typed term denotes a value of its type, so soundness comparisons do not use the default value of an ill-typed term. A discarding `letcase^∘` branch is affine: if the branch ignores its variable, its denotation is a constant `c`, and `p · F(σ/p) = L(σ) + tr(σ) · c` is linear in `σ` when `p ≠ 0`. Discard alone therefore preserves the combination. The intermediate step of Appendix C.6 needs that affine argument in place of linearity. The `letcase^∘` clause of Section 4 divides by the Born weight. Section 3.4 allows negative coefficients, and a well-typed measurement can have Born weight zero while `π ρ π†` is nonzero. On that input the clause is undefined. For every stand-in matrix `σ`, the counterexample still has `0 • σ + 1 • rhoOne ≠ block`, so the failure does not depend on the default chosen in `postMeas`. The distributivity rule `letcaseSum` does not preserve the denotation: the combined scrutinee drops an outcome whose total weight vanishes, while the distributed reduct keeps the contributions of the summands. Several other rules of the original semantics are recorded as separate soundness lemmas.

Discard as partial trace (Proposition 5.1) is proved for discarding the first qubit, together with Example 5.1 (`tr_1(β_00) = I / 2`) and Example 5.2 (`let x^{⊗2} = β_00 in x_2 →* I / 2`). The combined decomposition enumerates Pauli strings and eigenspace choices in canonical lexicographic order so that `sumMerge` merges the `P = I` eigenspaces into the combined decomposition of `tr_1(ρ)` and cancels the `P ∈ {X, Y, Z}` blocks to zero, reducing the left-hand side to the exact one-step reduct of the right-hand side. Generalizing `partialTrace1` and Proposition 5.1 to an arbitrary qubit position `k` or to subsets of qubits (Remark 5.1) is not separately formalized.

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
| 14 | Subject Reduction, Theorem 5.1 | Counterexample |
| 15 | Progress, Theorem 5.2 | Proved |
| 16 | Strong Normalisation, Theorem 5.3 | Proved |
| 17 | Denotational semantics, Section 4 | Implemented |
| 18 | Semantic substitution lemma, Appendix C.5 | Proved |
| 19 | Soundness, Theorem 5.4, original semantics | Counterexample |
| 20 | Soundness, Theorem 5.4, refined semantics | Proved |
| 21 | Adequacy, Theorem 5.5 (original: Counterexample; refined: Proved) | Proved (refined) |
| 22 | Discard as partial trace, Proposition 5.1 | Proved |
| 23 | Teleportation and bit-flip examples | Proved |
| 24 | Circuit operational semantics (hardware operational semantics), from the blueprint | Proved (addition beyond the paper) |

Row 23 proves the typing claims of Section 6: `teleport : 1 ⊸ 1` and `bitflip : 1 ⊸ 1`, with their components (`Enc₃`, `Synd₅`, and `Dec₃` are formalized as explicit basis-permutation unitaries). Teleportation is evaluated semantically on the concrete input `|0⟩⟨0|` only; end-to-end semantic correctness of the bit-flip code is not proved. As an addition, the refined denotation of the teleportation term with the standard branch order is reduced to an explicit sum over the four Bob branches (`teleportStd_value`); the printed branch order of Section 6.1 swaps the middle two corrections relative to the standard circuit.

The evaluation on the input `|0⟩⟨0|` is proved in [`LambdaRhoCirc/Examples/TeleportEntries.lean`](LambdaRhoCirc/Examples/TeleportEntries.lean), by explicit entry computations for the circuit, the measurement and the partial trace. Under the refined semantics, the term with the standard branch order returns its input (`teleportStd_ket0`), while the term as printed in Section 6.1, with branch order `{q₃, Z q₃, X q₃, Z (X q₃)}`, returns the maximally mixed state `(1/2)(|0⟩⟨0| + |1⟩⟨1|)` (`teleport_ket0`), so it does not return its input (`teleport_ket0_ne`). The terms `bobStd` and `teleportStd` are the refinement that uses the standard branch order `{q₃, X q₃, Z q₃, Z (X q₃)}`.

Row 21 is stated as in Theorem 5.5 and Definition 5.1, with contexts formalised as terms with one hole. For the original semantics it does not hold: the counterexample term of the soundness counterexample and the density constant `rhoOne` are closed, well typed of type `2`, and have the same denotation, but the empty context separates them, because the counterexample term reduces only through `soundnessRight` and never reaches `rhoOne` (`adequacy_counterexample`, `not_adequacy`). For the refined semantics, [`LambdaRhoCirc/Semantics/Repaired/Adequacy.lean`](LambdaRhoCirc/Semantics/Repaired/Adequacy.lean) proves the full adequacy theorem (`Repaired.adequacy_repaired`) via a relaxed typing invariant (`Repaired.WTyping`) that tracks unit-trace Hermitian matrices (`Repaired.IsUnitHerm`) on nonzero-weight branches, yielding unconditional Subject Reduction, closed Progress, iterated Repaired Soundness, and Ground Normalisation (`Repaired.ground_normalisation`, using Theorem 5.3). Because Section 3.4 allows negative weights, literal `ObsEq` requiring a positive-semidefinite normal form cannot hold even for `t = r = subjectReductionCounterTerm` (`Repaired.not_adequacy_repaired_density`); the refinement `Repaired.ObsEqHerm` requires a unit-trace Hermitian matrix normal form and `HoleFresh` contexts (no stray hole-index occurrences in sibling `sumAt` summands).

Finished theorems will be marked Proved. A stated theorem that fails on the paper's rules is marked Counterexample.

## Layout

* [`LambdaRhoCirc/Syntax/Types.lean`](LambdaRhoCirc/Syntax/Types.lean) types
* [`LambdaRhoCirc/Syntax/Terms.lean`](LambdaRhoCirc/Syntax/Terms.lean) terms
* [`LambdaRhoCirc/Quantum/Matrices.lean`](LambdaRhoCirc/Quantum/Matrices.lean) density matrices and quantum operations
* [`LambdaRhoCirc/Quantum/Pauli.lean`](LambdaRhoCirc/Quantum/Pauli.lean) Pauli decomposition used by `let`
* [`LambdaRhoCirc/Quantum/MatrixLemmas.lean`](LambdaRhoCirc/Quantum/MatrixLemmas.lean) density preservation for the matrix rewrite rules
* [`LambdaRhoCirc/Quantum/PauliLemmas.lean`](LambdaRhoCirc/Quantum/PauliLemmas.lean) Pauli spectral facts used by Proposition 3.1
* [`LambdaRhoCirc/Quantum/PauliProp.lean`](LambdaRhoCirc/Quantum/PauliProp.lean) Proposition 3.1, reconstruction and coefficient sum
* [`LambdaRhoCirc/Quantum/PartialTrace.lean`](LambdaRhoCirc/Quantum/PartialTrace.lean) first-qubit partial trace `tr_1`, density preservation, Pauli trace identity, Bell state `β_00`, and Example 5.1
* [`LambdaRhoCirc/Semantics/Substitution.lean`](LambdaRhoCirc/Semantics/Substitution.lean) de Bruijn substitution
* [`LambdaRhoCirc/Semantics/Typing.lean`](LambdaRhoCirc/Semantics/Typing.lean) affine typing with functional contexts
* [`LambdaRhoCirc/Semantics/SubstitutionLemma.lean`](LambdaRhoCirc/Semantics/SubstitutionLemma.lean) renaming and substitution lemmas
* [`LambdaRhoCirc/Semantics/Values.lean`](LambdaRhoCirc/Semantics/Values.lean) values
* [`LambdaRhoCirc/Semantics/Reduction.lean`](LambdaRhoCirc/Semantics/Reduction.lean) reduction
* [`LambdaRhoCirc/Semantics/SubjectReduction.lean`](LambdaRhoCirc/Semantics/SubjectReduction.lean) Subject Reduction cases and the counterexample to Theorem 5.1
* [`LambdaRhoCirc/Semantics/Denotational.lean`](LambdaRhoCirc/Semantics/Denotational.lean) denotational semantics, Section 4
* [`LambdaRhoCirc/Semantics/SemanticSubstitution.lean`](LambdaRhoCirc/Semantics/SemanticSubstitution.lean) semantic substitution lemma, Appendix C.5
* [`LambdaRhoCirc/Semantics/Progress.lean`](LambdaRhoCirc/Semantics/Progress.lean) Progress, Theorem 5.2 and Appendix C.3
* [`LambdaRhoCirc/Semantics/StrongNormalisation.lean`](LambdaRhoCirc/Semantics/StrongNormalisation.lean) Strong Normalisation, Theorem 5.3 and Appendix C.4 (reducibility candidates with sum projection)
* [`LambdaRhoCirc/Semantics/Soundness.lean`](LambdaRhoCirc/Semantics/Soundness.lean) type preservation of denotation, soundness lemmas for the original semantics, and the `letcaseSum` counterexample to Theorem 5.4
* [`LambdaRhoCirc/Semantics/Repaired/`](LambdaRhoCirc/Semantics/Repaired/) refined measurement semantics, semantic substitution, soundness for every reduction rule, ground normalisation, and adequacy (Theorem 5.5)
* [`LambdaRhoCirc/Semantics/Adequacy.lean`](LambdaRhoCirc/Semantics/Adequacy.lean) contexts, observational equivalence, the counterexample to Theorem 5.5 for the original semantics, and compositionality for the repaired semantics
* [`LambdaRhoCirc/Semantics/Discard.lean`](LambdaRhoCirc/Semantics/Discard.lean) Proposition 5.1 (discard as partial trace) and Example 5.2
* [`LambdaRhoCirc/Examples/Gates.lean`](LambdaRhoCirc/Examples/Gates.lean) Hadamard, Pauli, CNOT, `Enc₃`, `Synd₅` and `Dec₃` matrices for Section 6
* [`LambdaRhoCirc/Examples/Terms.lean`](LambdaRhoCirc/Examples/Terms.lean) teleportation and bit-flip terms of Section 6
* [`LambdaRhoCirc/Examples/Typing.lean`](LambdaRhoCirc/Examples/Typing.lean) typing of the Section 6 examples
* [`LambdaRhoCirc/Examples/Correctness.lean`](LambdaRhoCirc/Examples/Correctness.lean) partial correctness results for teleportation under the refined semantics
* [`LambdaRhoCirc/Examples/TeleportEntries.lean`](LambdaRhoCirc/Examples/TeleportEntries.lean) evaluation of teleportation on `|0⟩⟨0|`: the standard branch order returns the input, the printed branch order does not
* [`LambdaRhoCirc/Semantics/Circuit/Basic.lean`](LambdaRhoCirc/Semantics/Circuit/Basic.lean) abstract dynamic-circuit language `Circ`, semantics `Circ.run`, and fuelled term-to-circuit translation `toCircuit` (blueprint addition)
* [`LambdaRhoCirc/Semantics/Circuit/Reverse.lean`](LambdaRhoCirc/Semantics/Circuit/Reverse.lean) circuit-to-term translation `ofCircuit`, ground and physical-fragment equivalences (`circuit_term_equiv_ground`, `circuit_term_equiv`), and raw-syntax obstruction witnesses (blueprint addition)

## References

* A. Díaz-Caro and T. Miguez, *A quantum let within the lambda calculus*, [arXiv:2608.29380](https://arxiv.org/abs/2608.29380).
* A. Díaz-Caro, *A lambda calculus for density matrices with classical and probabilistic controls*, [arXiv:1705.00097](https://arxiv.org/abs/1705.00097).
* The Mathlib Community, [Mathlib](https://github.com/leanprover-community/mathlib4).


## Circuit operational semantics (row 24)

Row 24 is a circuit operational semantics that agrees with the denotational semantics under the conditions below. It comes from the blueprint (`lambda-rho-circ-blueprint-mpe.md`, section "Compiling to Qiskit (Hardware Operational Semantics)") and is an addition beyond the paper, which does not mention Qiskit or OpenQASM.

The modules in [`LambdaRhoCirc/Semantics/Circuit/`](LambdaRhoCirc/Semantics/Circuit/) give dynamic circuits (`Circ`) a semantics `Circ.run` valued in the refined semantic domains. The translation `toCircuit` sends λρ∘ terms to circuits, evaluating host-side computation such as beta reduction on the way. The translation `ofCircuit` sends a circuit back to a λρ∘ term; if the circuit is well typed (`CTyping Γ c A`), the resulting term has type `A` under `WTyping false` in the same context (`ofCircuit_typed`). A type is ground when it is a density-matrix type or a measurement type, and a context is ground when every variable it declares has a ground type. An environment matches a context (`Models θ Γ`) when it assigns to each declared variable a value of its declared type.

* **Forward preservation** (`circuit_semantics_agrees`). If `toCircuit fuel t = some c`, and `WTyping b Γ t A` for either value of the flag `b`, and `A` is ground, then in every environment matching `Γ` the circuit semantics of `c` equals the refined denotation of `t`.
* **Reverse preservation** (`ofCircuit_denote`). If `CTyping Γ c A`, and both the context `Γ` and the result type `A` are ground, then in every environment matching `Γ` the refined denotation of `ofCircuit c` equals the circuit semantics of `c`.
* **Term to circuit to term** (`ofCircuit_toCircuit_denote`). If `toCircuit fuel t = some c`, and `WTyping b Γ t A`, and both `A` and `Γ` are ground, then in every environment matching `Γ` the refined denotation of `ofCircuit c` equals that of `t`.
* **Circuit to term to circuit** (`toCircuit_ofCircuit_run`). If `CTyping Γ c A` and the fuel is strictly greater than the depth of `c`, then `toCircuit fuel (ofCircuit c)` succeeds and yields some circuit `c'` with the same circuit semantics as `c` in every environment. Neither the context nor the result type needs to be ground.

The ground restrictions cannot simply be dropped. Circuit typing permits mixtures of function-valued variables: the circuit evaluator keeps the first function in such a mixture, whereas the term denotation takes a pointwise weighted sum. Reverse preservation can therefore fail on well-typed open circuits with function variables.

For closed ground terms that translate successfully and closed well-formed ground circuits, the two translations are mutually inverse up to semantic equality (`circuit_term_equiv_ground`). This restricts to the equivalence `circuit_term_equiv` on the physical fragment.

A closed ground term that translates successfully belongs to the physical fragment when its denoted value is physical in every environment. Membership therefore depends on the denoted value, not on the signs of coefficients in the syntax. A value is physical when it is a positive semidefinite matrix, or a measurement combination with nonnegative coefficients on positive semidefinite matrices. For example, if `ρ` is a density-matrix constant, `2ρ + (-1)ρ` translates and denotes `ρ`, so it belongs to the physical fragment. Physical circuits are likewise closed well-formed ground circuits whose semantics is a physical value in every environment.

On raw syntax the correspondence is only almost an isomorphism. It is many-to-one: beta redexes and other host-side computation disappear (`beta_redex_same_circuit`), and lambda abstractions have no circuit. The term `2 |0⟩⟨0| + (-1) |1⟩⟨1|` from the subject-reduction counterexample is closed and well typed and translates to a circuit, but denotes `diag(2, -1)`. It is excluded from the physical fragment because this denotation has the negative eigenvalue `-1`, and no physical circuit has its semantics (`negative_weight_term_not_physical`, `negative_weight_term_no_physical_circuit`).

Three further limitations apply: `Circ` is an abstract dynamic-circuit language with no Qiskit or OpenQASM code generation; the `split` constructor keeps the combined Pauli decomposition as a primitive; and `toCircuit` is fuel-limited, with totality at `toCircuitFuel` not proved.
