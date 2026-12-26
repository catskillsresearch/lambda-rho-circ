# Quantum Lambda Calculus Comparative Foundations
## Introduction

Two foundational 2006 papers established the primary theoretical paradigms for quantum functional programming:

1. **Selinger & Valiron (2006) -- Quantum Lambda Calculus ($\lambda_q$):** *A lambda calculus for quantum computation with classical control* (*Mathematical Structures in Computer Science*, Vol. 16, Issue 3, pp. 527--552; preprint `arXiv:cs/0404056`). Defines the **"quantum data, classical control"** paradigm using affine intuitionistic linear logic to prevent qubit cloning alongside probabilistic measurement on an external quantum state.
2. **Arrighi & Dowek (2006) -- Lineal (Linear-Algebraic Lambda Calculus):** *Lineal: A linear-algebraic Lambda-calculus* (`arXiv:quant-ph/0612199`; full journal version in *Logical Methods in Computer Science*, 2017). Defines the **"quantum control"** paradigm by extending the untyped $\lambda$-calculus directly with vector-space structures ($\alpha \cdot t + \beta \cdot u$), enabling superpositions of execution paths.

For standard gate-based quantum hardware (such as Qiskit), **classical control over quantum data** is the exact architectural match, whereas Lineal's unrestricted algebraic superpositions and infinite recursion cannot be built physically. Rather than adopting Valiron's stateful pointer-and-register syntax ($[Q; M]$) or circuit-scripting DSLs (such as Quipper or QWIRE), this blueprint selects **Alejandro Diaz-Caro's deterministic density-matrix calculus $\lambda_\rho^\circ$** (`arXiv:1705.00097`, *APLAS 2017* / *Information and Computation* 2020) and its August 2026 Pauli spectral extension **$\lambda_\rho^{\circ\mathsf{let}}$** (`arXiv:2608.29380`).

### Choosing `lambda-rho-circ` ($\lambda_\rho^\circ$)

* **Purely Algebraic & Pointer-Free:** Eliminates external heaps, register addresses ($r_0, r_1$), and freshness/disjointness bookkeeping; density matrices $\rho$ are first-class $\lambda$-terms.
* **Deterministic Convex-Geometry Reduction:** Unlike $\lambda_\rho$ (which uses probabilistic coin-flip transitions $t \to_{p_i} r_i$), $\lambda_\rho^\circ$ folds measurement outcomes deterministically into formal convex sums ($\sum_i p_i \cdot r_i$) inside the term algebra, matching density-matrix denotational semantics directly without requiring probability monads (`PMF`) in the step relation.
* **Direct Compatibility with Lean 4 Libraries & Qiskit:** Maps cleanly onto `MState` (mixed states) and completely positive maps in **`Lean-QuantumInfo`** (`arXiv:2510.08672`), while closed ground terms can be compiled automatically to Qiskit / OpenQASM 3 dynamic circuits (`measure` + `if_test`) to guarantee hardware implementability.

---

## Selinger & Valiron (2006) vs. Arrighi & Dowek (2006)

| Dimension | Selinger & Valiron (2006) -- $\lambda_q$ | Arrighi & Dowek (2006) -- Lineal |
| :--- | :--- | :--- |
| **Paper Title** | *A lambda calculus for quantum computation with classical control* | *Lineal: A linear-algebraic Lambda-calculus* |
| **Control Paradigm** | **Quantum data, classical control** (QRAM model) | **Quantum control** (superposition of programs/terms) |
| **Type Discipline** | **Statically typed** (affine linear logic with `!` modality) | **Untyped** (vector-space extension of untyped $\lambda$-calculus) |
| **No-Cloning Enforcement** | Static type-checking prevents duplicating linear resources | Operational call-by-value/base restriction on $\beta$-reduction |
| **Superposition Location** | Encapsulated inside an external quantum register / density matrix | Explicit in term syntax ($\alpha \cdot t + \beta \cdot u$) |
| **Measurement** | Built-in primitive (`meas`) producing probabilistic branching | External to core calculus (reduction is unitary/linear) |
| **Evaluation & Confluence** | Call-by-value; probabilistic state transitions | Call-by-value/base; **confluent** modulo vector-space equations |

## Academic Buy-In, Hardware Limits & Safe Quantum Control

* **Adoption & Hardware Alignment:** $\lambda_q$ achieved roughly $4\text{--}5\times$ the citation footprint of Lineal ($\approx 240+$ MSCS citations) because physical quantum computers operate under classical host control (QRAM). Everything expressible in Qiskit (allocation, unitary gates, mid-circuit measurement, classical `if_test` branching, Bell states, teleportation, QFT, Grover, Shor) fits comfortably inside classical-control quantum calculi.
* **Hardware Realizability of Lineal:** Full untyped Lineal cannot be built physically because it allows non-unitary/norm-violating sums ($t + t$, $t - t \to 0$), infinite-dimensional state spaces via unbounded recursion ($Y(\lambda x.\, x + x)$), and dynamic physical rewiring. Restricted unitary fragments ($\lambda_{\mathcal{S}_1}$, symmetric pattern-matching calculi) can model photonic quantum switches and indefinite causal order, while practical safe languages like **QML (2005)** (strict linear logic + orthogonality $t \perp u$) and **Silq (2020)** (`qfree` automatic uncomputation) evolved largely from independent reversible-computing traditions.

---

## Choosing Diaz-Caro's $\lambda_\rho^\circ$ Over Valiron-Style Pointer Calculi

While Faggian, Lopez, & Valiron (*CSL 2025*, `arXiv:2411.14856`) modernize $\lambda_q$ as a probabilistic rewriting system over state-term pairs $[Q; M]$, **Diaz-Caro's $\lambda_\rho^\circ$** offers a cleaner mathematical and formalization target:

| Dimension | Diaz-Caro ($\lambda_\rho^\circ$ / $\lambda_\rho^{\circ\mathsf{let}}$, 2017--2026) | Faggian, Lopez, & Valiron (CSL 2025) |
| :--- | :--- | :--- |
| **Core Mathematical Domain** | **Linear algebra, convex geometry & superoperators** | **Proof theory, linear logic & probabilistic rewriting** |
| **Quantum Representation** | First-class density matrices $\rho$ (no pointers/heaps) | External multi-qubit state $Q$ indexed by pointers $r_i$ |
| **Measurement Rule** | **Deterministic** convex sum $\sum_i p_i \cdot r_i$ | Probabilistic distribution over $[Q_i; M_i]$ pairs |
| **Denotational Semantics** | **Built into the paper** (types $\to$ matrix spaces, terms $\to$ CPMs) | Operational rewriting only (confluence & standardization) |
| **Subsystem Discarding** | Algebraic Pauli spectral `let` + partial trace (`arXiv:2608.29380`) | Pointer dropping / garbage collection in external state $Q$ |

Diaz-Caro & Malherbe (*APLAS 2017*, `arXiv:1705.00097`) define two closely related calculi:

* **$\lambda_\rho$ (Probabilistic Operational Semantics):** Measurement triggers a probabilistic step $t \to_{p_i} r_i$, modeling a single-shot execution run.
* **$\lambda_\rho^\circ$ (Deterministic Mixed-Trace Semantics -- Chosen Target):** Measurement folds all branches into a formal convex combination:

$$t \longrightarrow p_0 \cdot r_0 + p_1 \cdot r_1$$

Reduction is completely deterministic, normal forms are convex sums of density matrices ($\sum_i p_i \cdot \rho_i$), and the operational semantics mirrors the density-matrix/topological denotational semantics directly.

---

## Compiling to Qiskit (Hardware Operational Semantics)

Even though $\lambda_\rho^\circ$ is a pure higher-order algebraic calculus, closed ground-type programs represent physically realizable **completely positive trace-preserving (CPTP) maps** with classical control and can be compiled automatically to Qiskit / OpenQASM 3 Python scripts:

| $\lambda_\rho^\circ$ / $\lambda_\rho^{\circ\mathsf{let}}$ Construct | Compilation Strategy & Qiskit Equivalent | Hardware Implementability |
| :--- | :--- | :--- |
| **Higher-order $\beta$-redexes** | Normalized away statically on the classical host before circuit emission | Native (compile-time partial evaluation) |
| **Basis states $\lvert 0\rangle\langle 0\rvert^{\otimes n}$** | `QuantumCircuit(n)` initialized in $\lvert 0\dots 0\rangle$ | Native |
| **Unitary conjugation $U \rho U^\dagger$** | `qc.append(UnitaryGate(U), qubits)` or decomposed elementary gates | Native via Qiskit transpiler |
| **Measurement + classical branching** | `qc.measure(q, c)` + `with qc.if_test((c, 1)):` dynamic blocks | Native (OpenQASM 3 dynamic circuits) |
| **Convex sum $\sum_i p_i \cdot t_i$** | Ensemble average over single-shot Qiskit executions (or `DensityMatrix` simulator) | Native (Born-rule sampling across shots) |
| **Unused bound variable / `let` split** | Partial trace ($\mathrm{Tr}_i$): leave qubit wire idle/unmeasured at circuit end | Native (zero hardware cost) |
| **Arbitrary literal $\rho$ constant** | Ancilla purification (Stinespring dilation) + `StatePreparation` | Requires state synthesis if not built from $\lvert 0\rangle$ |

**Two-Tier Operational Equivalence:**

1. **Ensemble / Topological Density-Matrix Semantics ($\lambda_\rho^\circ$):** Deterministic reduction of a term $t$ matches Qiskit's `qiskit.quantum_info.DensityMatrix` evolution $[\![ t ]\!]$.
2. **Single-Shot Circuit Semantics (Qiskit Script / IR):** Unraveling convex measurement splits into dynamic `measure` + `if_test` branches yields a hardware-executable Qiskit script whose expected output distribution equals $[\![ t ]\!]$.

---
## Lean 4 implementation sketch

### Types and Linear Context Splitting (`Syntax/Types.lean` & `Semantics/Typing.lean`)
To prevent qubit cloning statically while permitting classical boolean duplication ($\mathrm{bit}$, $\mathrm{qbit}_n$, $A \otimes B$, $A \multimap B$, $!A$):

```lean
inductive QType where
  | bit    : QType                       -- Classical boolean bit (duplicable)
  | qbit   : Nat -> QType                -- n-qubit density matrix space (C^{2^n x 2^n})
  | tensor : QType -> QType -> QType     -- A (x) B (Kronecker product of spaces)
  | lolli  : QType -> QType -> QType     -- A -o B (linear function space / superoperator)
  | bang   : QType -> QType              -- !A (classical / duplicable thunk)
  deriving DecidableEq, Repr
```

Linear context splitting $\Gamma = \Gamma_1 \bowtie \Gamma_2$ (`Split : Ctx -> Ctx -> Ctx -> Prop`) allows `bit` and `!A` variables to appear in both sub-contexts while forcing `qbit n` and `A -o B` variables to route exclusively to one branch.

### Terms with First-Class Density Matrices & Convex Sums (`Syntax/Terms.lean`)
Using de Bruijn indices (`Nat`) for bound variables and `MState (Fin (2 ^ n))` from `Lean-QuantumInfo` for ground density-matrix constants ($\rho$, $U \rho U^\dagger$, $t_1 \otimes t_2$, $\mathrm{let}\, x^{\otimes n} = \rho \,\mathrm{in}\, t$, $0$, $t_1 + t_2$, $p \cdot t$):

```lean
inductive QTerm where
  | var    : Nat -> QTerm
  | lam    : QType -> QTerm -> QTerm
  | app    : QTerm -> QTerm -> QTerm
  | btrue  : QTerm
  | bfalse : QTerm
  | cond   : QTerm -> QTerm -> QTerm -> QTerm             -- Classical if-then-else on bit
  | state  : {n : Nat} -> MState (Fin (2 ^ n)) -> QTerm  -- First-class density matrix rho
  | gate   : {n : Nat} -> Matrix.unitaryGroup (Fin (2 ^ n)) Complex -> QTerm -> QTerm -- U rho U*
  | meas   : QTerm -> QTerm                             -- Projective measurement on qubit 0
  | tens   : QTerm -> QTerm -> QTerm                     -- t1 (x) t2
  | letTen : Nat -> QTerm -> QTerm -> QTerm               -- 2026 Pauli spectral split (let x^(x)n = rho in t)
  | zero   : QTerm                                     -- Zero operator (0)
  | add    : QTerm -> QTerm -> QTerm                     -- Formal sum (t1 + t2)
  | smul   : Real -> QTerm -> QTerm                      -- Real scalar weighting (p * t)
```

### Deterministic Operational Semantics (`Semantics/Reduction.lean`)
In $\lambda_\rho^\circ$, measurement on a density matrix $\rho$ deterministically produces a convex combination of post-measurement states weighted by Born probabilities $p_0 = \mathrm{Tr}(P_0 \rho)$ and $p_1 = \mathrm{Tr}(P_1 \rho)$:

$$\mathrm{meas}(\rho) \longrightarrow p_0 \cdot (\mathrm{true} \otimes \rho_0) + p_1 \cdot (\mathrm{false} \otimes \rho_1)$$

```lean
-- Conceptual reduction rules (modulo convex congruence `TermEquiv`):
-- 1. Beta:        (lam A body) v  --> body[v / 0]
-- 2. Unitary:     gate U (state rho) --> state (MState.conjugate U rho)
-- 3. Measurement: meas (state rho)   -->
--      smul (prob0 rho) (tens btrue  (state (post0 rho))) +
--      smul (prob1 rho) (tens bfalse (state (post1 rho)))
-- 4. Linearity:   app (add t1 t2) u --> add (app t1 u) (app t2 u)
--                 app (smul p t) u  --> smul p (app t u)
```

### D. Topological / Denotational Semantics & Main Theorems (`Denotational/`)

1. **Type Interpretation ($[\![ A ]\!]$):**
   * $[\![ \mathrm{bit} ]\!] := \mathbb{R} \times \mathbb{R}$ (`Real x Real`, classical probability weights for `true` and `false` with standard Euclidean topology).
   * $[\![ \mathrm{qbit}_n ]\!] := \mathrm{HermitianMat}(\mathrm{Fin}(2^n), \mathbb{C})$ (trace-non-increasing positive operators equipped with the trace-norm / operator-norm topology).
   * $[\![ A \otimes B ]\!] := [\![ A ]\!] \otimes [\![ B ]\!]$ (projective/Hilbert--Schmidt tensor product).
   * $[\![ A \multimap B ]\!] := \mathrm{ContinuousLinearMap}\ \mathbb{C}\ [\![ A ]\!]\ [\![ B ]\!]$ (restricted to completely positive trace-non-increasing maps on well-typed terms).
2. **Core Metatheorems to Mechanize:**
   * **Subject Reduction (Type Preservation):** $\Gamma \vdash t : A \implies t \longrightarrow t' \implies \Gamma \vdash t' : A$.
   * **Trace / Norm Preservation:** If $\emptyset \vdash t : \mathrm{qbit}_n$, then $\mathrm{Tr}([\![ t ]\!]) = 1$ (CPTP guarantee).
   * **Denotational Soundness:** $t \longrightarrow t' \implies [\![ t ]\!] = [\![ t' ]\!]$ (every operational step -- including deterministic convex measurement splits -- is an exact identity in the density-matrix model).
   * **Strong Normalization & Adequacy:** Every well-typed closed term $\emptyset \vdash t : \mathrm{qbit}_n$ reduces in finitely many steps to a canonical form $\mathrm{state}(\rho)$ such that $\rho = [\![ t ]\!]$.
   * **Qiskit Compilation Soundness:** For any closed ground term $\emptyset \vdash t : \mathrm{qbit}_n$ built from $\lvert 0\rangle\langle 0\rvert$ and unitary gates, translating $t$ via `Compile.lean` produces a dynamic Qiskit circuit whose density-matrix semantics equals $[\![ t ]\!]$.

---

## References

1. **Selinger, P., & Valiron, B. (2006).** *A lambda calculus for quantum computation with classical control.* Mathematical Structures in Computer Science, 16(3), 527--552. (`https://arxiv.org/abs/cs/0404056`)
2. **Arrighi, P., & Dowek, G. (2006 / 2017).** *Lineal: A linear-algebraic Lambda-calculus.* Logical Methods in Computer Science, 13(1). (`https://arxiv.org/abs/quant-ph/0612199`)
3. **Diaz-Caro, A., & Malherbe, O. (2017 / 2020).** *A Lambda Calculus for Density Matrices with Classical and Probabilistic Controls.* APLAS 2017 / Information and Computation. (`https://arxiv.org/abs/1705.00097`)
4. **Faggian, C., Lopez, G., & Valiron, B. (2025).** *A Rewriting Theory for Quantum Lambda-Calculus.* CSL 2025. (`https://arxiv.org/abs/2411.14856`)
5. **Diaz-Caro, A., et al. (2026).** *A Quantum `let` Within the Lambda Calculus.* (`https://arxiv.org/abs/2608.29380`)
6. **Meiburg, A., Lessa, L., & Williamson, R. (2025).** *Lean-QuantumInfo: A Lean 4 Formalization of Quantum Information Theory.* (`https://arxiv.org/abs/2510.08672`)
7. **Lean 4 `Metatheory` Library (2025).** *Modular Mechanized Rewriting and Confluence in Lean 4.* (`https://arxiv.org/abs/2512.09280`)
