"""Catalog of chapters and Lean modules for the LambdaRhoCirc writeup."""

CHAPTERS = [
    {
        "id": 1,
        "title": "Syntax and Quantum Matrix Preliminaries",
        "figure": "syntax-and-quantum-dependencies",
    },
    {
        "id": 2,
        "title": "Operational Semantics, Typing, and Substitution",
        "figure": "operational-semantics-dependencies",
    },
    {
        "id": 3,
        "title": "Metatheory of the Original Semantics",
        "figure": "original-metatheory-dependencies",
    },
    {
        "id": 4,
        "title": "Refined Measurement Semantics, Adequacy, and Discard",
        "figure": "refined-semantics-dependencies",
    },
    {
        "id": 5,
        "title": "Quantum Protocol Examples",
        "figure": "examples-dependencies",
    },
    {
        "id": 6,
        "title": "Circuit Operational Semantics",
        "figure": "circuit-semantics-dependencies",
    },
]

MODULES = [
    # Chapter 1: Syntax and Quantum Matrix Preliminaries
    {
        "chapter": 1,
        "file": "LambdaRhoCirc/StatementDefs.lean",
        "title": "Shared Statement Definitions of the Library",
        "body": (
            r"This module collects the headline definitions used across the later chapters of the library. The Palomar "
            r"Challenge in \texttt{LambdaRhoCircComparator/Challenge.lean} imports only Mathlib and contains its own copies "
            r"of the definitions, which \texttt{lake comparator} compares against "
            r"\texttt{LambdaRhoCircComparator/Solution.lean}. Readers should audit the definitions in the pinned Challenge "
            r"at the submitted commit. Names and namespaces are unchanged. The module contains the index equivalence "
            r"\texttt{succIndexEquiv} and the reconstruction maps \texttt{combinedMatrix} and \texttt{reconstructed} of "
            r"Proposition~3.1; the first-qubit partial trace \texttt{partialTrace1} and the Bell state \texttt{bell00}; the "
            r"freeness predicate \texttt{Free} and strong normalisation \texttt{SNStep}; the one-hole contexts \texttt{Ctx'} "
            r"with \texttt{Ctx'.plug} and \texttt{Ctx'.fillVar}, and observational equivalence \texttt{ObsEq}; the "
            r"environment predicate \texttt{Models}; and the refined notions \texttt{IsUnitHerm}, \texttt{WTyping}, "
            r"\texttt{HoleFresh}, and \texttt{ObsEqHerm}. It also contains the counterexample term $2\,|0\rangle\langle 0| + "
            r"(-1)\,|1\rangle\langle 1|$, the Section~6 gates and protocol terms, and the circuit language \texttt{Circ}, "
            r"its semantics \texttt{Circ.run}, the translations \texttt{toCircuit} and \texttt{ofCircuit}, and the physical "
            r"fragment \texttt{PTerm} and \texttt{PCirc}. No theorem of the formalization is proved here, apart from the "
            r"elementary index identity \texttt{succPow} used by \texttt{succIndexEquiv}."
        ),
    },
    {
        "chapter": 1,
        "file": "LambdaRhoCirc/Syntax/Types.lean",
        "title": "Types of the Density-Matrix Lambda Calculus",
        "quote": "types",
        "body": (
            r"The inductive family $\mathrm{Ty}$ generates the three type constructors of the calculus: "
            r"an $n$-qubit density-matrix type $\mathrm{dens}\,n$, a measurement-outcome type "
            r"$\mathrm{meas}\,m\,n$ recording the measurement of the first $m$ qubits of an $n$-qubit register, "
            r"and a linear arrow $A \multimap B$. A recursive predicate $\mathrm{WellFormed}$ enforces the "
            r"side condition $m \le n$ at every measurement type occurring inside a type."
        ),
    },
    {
        "chapter": 1,
        "file": "LambdaRhoCirc/Syntax/Terms.lean",
        "title": "Terms and Density-Matrix Constants",
        "quote": "terms",
        "body": (
            r"Terms are represented inductively with de Bruijn indices for bound variables: variables "
            r"$\mathrm{var}\,k$, explicitly typed abstractions $\lambda^{A \multimap B}.\,t$, applications, "
            r"raw $2^n \times 2^n$ complex matrix constants $\mathrm{dens}\,n\,\rho$, unitary applications "
            r"$\mathrm{unitary}\,m\,U\,t$, projective measurements $\mathrm{meas}\,m\,t$, tensor products, "
            r"finite real-weighted linear combinations $\mathrm{sum}\,xs$ stored as ordered lists "
            r"$\mathrm{List}\,(\mathbb{R} \times \mathrm{Term})$, measurement eliminators "
            r"$\mathrm{letcase}\,m\,r\,\mathit{bs}$, and the quantum tensor eliminator "
            r"$\mathrm{qlet}\,n\,t\,s$. A structural size measure $\mathrm{Term.size}$ and a density-constant "
            r"predicate $\mathrm{isDens}$ are provided for termination and case analysis."
        ),
    },
    {
        "chapter": 1,
        "file": "LambdaRhoCirc/Quantum/Matrices.lean",
        "title": "Density Matrices, Unitary Evolution, and Projective Measurement",
        "quote": "matrices",
        "body": (
            r"For each $n \in \mathbb{N}$, $\mathrm{Op}\,n$ denotes the space of $2^n \times 2^n$ complex "
            r"matrices indexed by $\mathrm{Fin}(2^n)$. A matrix $\rho \in \mathrm{Op}\,n$ satisfies "
            r"$\mathrm{IsDensity}\,\rho$ when it is positive semidefinite and has trace $1$; a matrix $U$ "
            r"satisfies $\mathrm{IsUnitary}\,U$ when $U^\dagger U = I$ and $U U^\dagger = I$. "
            r"The module defines the maximally mixed state $I/2^n$, the Kronecker product $\mathrm{kronOp}$ "
            r"via the canonical index equivalence $\mathrm{Fin}(2^n) \times \mathrm{Fin}(2^m) \simeq \mathrm{Fin}(2^{n+m})$, "
            r"right-padding $\mathrm{padRight}\,h\,U$ of an $m$-qubit operator to $n \ge m$ qubits, unitary "
            r"conjugation $\mathrm{evolve}\,h\,U\,\rho = \overline{U}\rho\overline{U}^\dagger$, computational-basis "
            r"projectors $\mathrm{basisProj}$, Born probabilities $\mathrm{bornProb}\,P\,\rho = \mathrm{Re}(\tr(P\rho))$, "
            r"post-measurement states $\mathrm{postMeas}$ (falling back to the maximally mixed state when the "
            r"Born probability vanishes), and real-weighted matrix sums $\mathrm{weightedSum}$."
        ),
    },
    {
        "chapter": 1,
        "file": "LambdaRhoCirc/Quantum/MatrixLemmas.lean",
        "title": "Density Preservation under Quantum Operations",
        "quote": "matrix_lemmas",
        "body": (
            r"This module establishes the linear-algebraic closure properties required by operational and "
            r"denotational soundness. Unitary conjugation by a padded unitary preserves Hermiticity, trace, "
            r"positive semidefiniteness, and hence $\mathrm{IsDensity}$. The Kronecker product preserves "
            r"Hermiticity, trace multiplicativity, positive semidefiniteness, and $\mathrm{IsDensity}$. "
            r"Real-weighted sums of Hermitian matrices remain Hermitian, preserve unit trace whenever the "
            r"weights sum to $1$, and preserve $\mathrm{IsDensity}$ when all weights are nonnegative. "
            r"For computational-basis projectors $P_i$, Born probabilities are nonnegative and sum to $1$, "
            r"each post-measurement state $\mathrm{postMeas}$ is a density matrix, and the maximally mixed "
            r"state satisfies $\mathrm{IsDensity}$."
        ),
    },
    {
        "chapter": 1,
        "file": "LambdaRhoCirc/Quantum/Pauli.lean",
        "title": "Pauli Operator Basis and Combined Decomposition",
        "quote": "pauli",
        "body": (
            r"The four single-qubit Pauli operators $I, X, Y, Z$ are indexed by an inductive type $\mathrm{Pauli}$, "
            r"with explicit $2\times 2$ complex matrices $\mathrm{pauliMat}$, eigenprojectors $\mathrm{pauliProj}$ "
            r"(two rank-one projectors for each Pauli matrix, with $I$ split into $|0\rangle\langle 0|$ and $|1\rangle\langle 1|$), "
            r"and eigenvalues $\mathrm{pauliEig} \in \{\pm 1\}$. For an $n$-qubit matrix $\rho$, the Pauli "
            r"coordinate of a string $s : \mathrm{Fin}\,n \to \mathrm{Pauli}$ is "
            r"$\alpha_s = \mathrm{Re}(\tr(P_s \rho)) / 2^n$. Enumerating all $4^n$ Pauli strings and all $2^n$ "
            r"eigenprojector choices yields the explicit finite list $\mathrm{combinedDecomposition}\,n\,\rho$ "
            r"of real weights paired with lists of $n$ single-qubit density matrices."
        ),
    },
    {
        "chapter": 1,
        "file": "LambdaRhoCirc/Quantum/PauliLemmas.lean",
        "title": "Spectral Decomposition of the Pauli Matrices",
        "quote": "pauli_lemmas",
        "body": (
            r"Each Pauli matrix $\sigma \in \{I, X, Y, Z\}$ is proved Hermitian, and its eigenprojectors "
            r"$\mathrm{pauliProj}\,\sigma\,b$ are proved to be single-qubit density matrices (Hermitian, "
            r"positive semidefinite, and trace $1$) via explicit rank-one outer products $|v\rangle\langle v|$. "
            r"The module verifies the spectral identity $\sigma = \sum_{b \in \{0,1\}} \lambda_{\sigma,b}\,\mathrm{pauliProj}\,\sigma\,b$, "
            r"orthogonality of the Pauli basis under the Hilbert--Schmidt inner product "
            r"$\tr(\sigma_a \sigma_b) = 2\,\delta_{ab}$, and completeness of the single-qubit Pauli basis on "
            r"$\mathrm{Op}\,1$."
        ),
    },
    {
        "chapter": 1,
        "file": "LambdaRhoCirc/Quantum/PauliProp.lean",
        "title": "Reconstruction and Unit Coefficient Sum",
        "quote": "pauli_prop",
        "body": (
            r"Inducting on the qubit count $n$ via the equivalence $\mathrm{Fin}(2) \times \mathrm{Fin}(2^n) \simeq \mathrm{Fin}(2^{n+1})$, "
            r"this module proves the $n$-qubit Pauli expansion and its spectral refinement (Proposition~3.1). "
            r"For every Hermitian matrix $\rho \in \mathrm{Op}\,n$, $\mathrm{reconstructed\_eq}$ shows that "
            r"summing the weighted tensor products of the single-qubit density matrices in "
            r"$\mathrm{combinedDecomposition}\,n\,\rho$ recovers $\rho$ identically. "
            r"For every density matrix $\rho$, $\mathrm{combinedDecomposition\_coeff\_sum}$ shows that the real "
            r"weights in $\mathrm{combinedDecomposition}\,n\,\rho$ sum to $1$, since only the all-$I$ Pauli "
            r"string contributes to the trace."
        ),
    },
    {
        "chapter": 1,
        "file": "LambdaRhoCirc/Quantum/PartialTrace.lean",
        "title": "First-Qubit Partial Trace and the Bell State",
        "quote": "partial_trace",
        "body": (
            r"The partial trace over the first qubit of an $(n+1)$-qubit operator $\rho \in \mathrm{Op}(n+1)$ "
            r"is defined entrywise by $(\mathrm{partialTrace1}\,\rho)_{ij} = \sum_{a \in \mathrm{Fin}\,2} \rho_{(a,i),(a,j)}$. "
            r"The module proves linearity of $\mathrm{partialTrace1}$, preservation of $\mathrm{IsDensity}$, "
            r"the tensor identity $\mathrm{partialTrace1}(\rho_1 \otimes \rho_2) = \tr(\rho_1)\,\rho_2$, "
            r"and the Pauli-string trace identity needed for Proposition~5.1. It also defines the two-qubit "
            r"Bell state $\mathrm{bell00} = |\Phi^+\rangle\langle\Phi^+|$ and proves Example~5.1 "
            r"($\mathrm{example\_5\_1}$): $\mathrm{partialTrace1}\,\mathrm{bell00} = I/2$."
        ),
    },
    # Chapter 2: Operational Semantics, Typing, and Substitution
    {
        "chapter": 2,
        "file": "LambdaRhoCirc/Semantics/Substitution.lean",
        "title": "Parallel de Bruijn Renaming and Substitution",
        "quote": "substitution",
        "body": (
            r"Capture-avoiding variable operations are formalized via parallel renamings "
            r"$\xi : \mathbb{N} \to \mathbb{N}$ and parallel substitutions $\sigma : \mathbb{N} \to \mathrm{Term}$. "
            r"Lifting functions $\mathrm{liftRen}$, $\mathrm{liftRenN}$, $\mathrm{liftSubst}$, and "
            r"$\mathrm{liftSubstN}$ shift indices across single binders ($\lambda$, $\mathsf{letcase}^\circ$) "
            r"and $n$-ary binders ($\mathsf{let}\,x^{\otimes n}$). Single-variable substitution $\mathrm{subst0}$ "
            r"and simultaneous $n$-variable substitution $\mathrm{substMany}$ are derived as instances, and "
            r"standard functoriality and composition laws for renaming and substitution are proved."
        ),
    },
    {
        "chapter": 2,
        "file": "LambdaRhoCirc/Semantics/Typing.lean",
        "title": "Affine Type System with Quantum Let",
        "quote": "typing",
        "body": (
            r"Typing contexts are functions $\Gamma : \mathbb{N} \to \mathrm{Option}\,\mathrm{Ty}$, with "
            r"$\mathrm{Ctx.Split}\,\Gamma\,\Gamma_1\,\Gamma_2$ requiring every used slot of $\Gamma$ to belong "
            r"to at most one of $\Gamma_1, \Gamma_2$ (and permitting weakening, i.e., unused variables). "
            r"The inductive typing judgment $\mathrm{Typing}\,\Gamma\,t\,A$ implements Table~3 and Section~3.4: "
            r"affine variable lookup, density-matrix constants guarded by $\mathrm{IsDensity}\,\rho$, "
            r"abstraction and application, unitary application with $\mathrm{IsUnitary}\,U$ and $m \le n$, "
            r"measurement with $m \le n$, tensor product, real-weighted sums whose coefficients sum to $1$ "
            r"(with every summand sharing the same context and type), measurement elimination with $2^m$ branches "
            r"each binding a variable of type $\mathrm{dens}\,n$, and the $\mathrm{qlet}\,n$ rule binding $n$ "
            r"single-qubit variables of type $\mathrm{dens}\,1$."
        ),
    },
    {
        "chapter": 2,
        "file": "LambdaRhoCirc/Semantics/SubstitutionLemma.lean",
        "title": "Typing Preservation under Renaming and Substitution",
        "quote": "substitution_lemma",
        "body": (
            r"This module proves the affine renaming and parallel substitution lemmas (Appendix~C.1). "
            r"Given an injective renaming on the used slots of $\Gamma$ ($\mathrm{InjOnUsed}$), typing is "
            r"preserved under $\mathrm{Term.rename}$. Given a substitution $\sigma$ together with a family of "
            r"pairwise disjoint contexts owning each substituted term ($\mathrm{SubstOwns}$), typing is "
            r"preserved under $\mathrm{Term.subst}$. Specializing to single and $n$-ary substitutions yields "
            r"the concrete substitution lemmas for $\mathrm{subst0}$ and $\mathrm{substMany}$ used in Subject "
            r"Reduction and Strong Normalisation."
        ),
    },
    {
        "chapter": 2,
        "file": "LambdaRhoCirc/Semantics/Values.lean",
        "title": "Values of the Calculus",
        "quote": "values",
        "body": (
            r"Following Definition~2.2, $\mathrm{BaseVal}$ characterizes non-density values: abstractions, "
            r"measurements of density-matrix constants $\mathrm{meas}\,m\,(\mathrm{dens}\,n\,\rho)$, and "
            r"nonempty linear combinations of pairwise syntactically distinct base values. A term satisfies "
            r"$\mathrm{Value}$ when it is either a $\mathrm{BaseVal}$ or a density-matrix constant "
            r"$\mathrm{dens}\,n\,\rho$. Helper lemmas establish inversion principles and show that values "
            r"exclude reducible redexes of the corresponding shapes."
        ),
    },
    {
        "chapter": 2,
        "file": "LambdaRhoCirc/Semantics/Reduction.lean",
        "title": "Reduction Rules",
        "quote": "reduction",
        "body": (
            r"The one-step reduction relation $\mathrm{Step}\,t\,r$ formalizes Tables~2 and~4: unrestricted "
            r"$\beta$-reduction $(\lambda^{A \multimap B}.\,t)\,r \to t[r/x]$, which substitutes any argument $r$, including "
            r"a reducible non-value, unitary and tensor evaluation on density constants, measurement elimination "
            r"$\mathrm{letcaseMeas}$ via Born probabilities and post-measurement states, sum collapse on density constants "
            r"($\mathrm{sumDens}$), merging equal summands ($\mathrm{sumSame}$) and flattening nested sums "
            r"($\mathrm{sumMerge}$), linear distribution of sums across applications and $\mathsf{letcase}^\circ$ "
            r"($\mathrm{appSum}$, $\mathrm{letcaseSum}$), the quantum $\mathsf{let}$ decomposition rule $\mathrm{qletDens}$ "
            r"using $\mathrm{combinedDecomposition}$, and congruence rules. In particular, either side of an application may "
            r"reduce. Progress and Strong Normalisation use this relation. Reflexive-transitive closure $\mathrm{Steps}$ and "
            r"common-reduct joinability $\mathrm{Join}$ are defined atop $\mathrm{Step}$."
        ),
    },
    # Chapter 3: Metatheory of the Original Semantics
    {
        "chapter": 3,
        "file": "LambdaRhoCirc/Semantics/SubjectReduction.lean",
        "title": "Subject Reduction and Its Negative-Weight Counterexample",
        "quote": "subject_reduction",
        "body": (
            r"Theorem~5.1 is analyzed in two parts. First, $\mathrm{subject\_reduction\_of\_density\_collapses}$ "
            r"proves that $\mathrm{Typing}\,\Gamma\,t\,A$ and $\mathrm{Step}\,t\,r$ imply "
            r"$\mathrm{Typing}\,\Gamma\,r\,A$ whenever every $\mathrm{sumDens}$ collapse inside the step "
            r"produces a positive-semidefinite matrix ($\mathrm{CollapsesDensity}$). Second, because Section~3.4 "
            r"admits negative real weights summing to $1$, the closed well-typed term "
            r"$t_0 = 2\,|0\rangle\langle 0| + (-1)\,|1\rangle\langle 1|$ of type $\mathrm{dens}\,1$ steps via "
            r"$\mathrm{sumDens}$ to $\mathrm{dens}\,1\,\mathrm{diag}(2,-1)$, which fails $\mathrm{IsDensity}$ "
            r"and therefore fails $\mathrm{Typing}$ ($\mathrm{subject\_reduction\_counterexample}$, "
            r"$\mathrm{not\_subject\_reduction}$)."
        ),
    },
    {
        "chapter": 3,
        "file": "LambdaRhoCirc/Semantics/Progress.lean",
        "title": "Progress for Closed Well-Typed Terms",
        "quote": "progress",
        "body": (
            r"Theorem~5.2 holds as stated in the source paper. By induction on a typing derivation with a "
            r"generalized open-term invariant ($\mathrm{progress\_open}$), every closed well-typed term "
            r"$\mathrm{Typing}\,\mathrm{Ctx.empty}\,t\,A$ is either a $\mathrm{Value}$ or admits a one-step "
            r"reduct $\exists r,\,\mathrm{Step}\,t\,r$ ($\mathrm{progress}$). In the list representation of "
            r"sums, duplicate or nested summands are handled explicitly by $\mathrm{sumSame}$ and "
            r"$\mathrm{sumMerge}$ so that every non-value sum can step."
        ),
    },
    {
        "chapter": 3,
        "file": "LambdaRhoCirc/Semantics/StrongNormalisation.lean",
        "title": "Strong Normalisation via Reducibility Candidates",
        "quote": "strong_normalisation",
        "body": (
            r"Theorem~5.3 holds as stated. Following Appendix~C.4 and Girard's reducibility-candidate method, "
            r"the reduction relation is extended by a sum-projection rule ($\mathrm{ExtStep}$) so that strong "
            r"normalisation of a sum implies strong normalisation of each summand. Reducibility sets "
            r"$\mathrm{Red}\,A$ are defined by recursion on $A$: $\mathrm{SN}$ at ground types and preservation "
            r"of $\mathrm{Red}$ under application at arrow types. The module proves CR1--CR3, closure under "
            r"sums, $\lambda$-abstraction, application, unitary/measurement, tensor, $\mathsf{letcase}^\circ$, "
            r"and $\mathsf{let}$, yielding the fundamental lemma ($\mathrm{fundamental}$) and strong "
            r"normalisation of every well-typed term under $\mathrm{Step}$ ($\mathrm{strong\_normalisation}$)."
        ),
    },
    {
        "chapter": 3,
        "file": "LambdaRhoCirc/Semantics/Denotational.lean",
        "title": "Original Denotational Semantics",
        "quote": "denotational",
        "body": (
            r"Section~4's denotational semantics is formalized as a total function $\mathrm{denote}\,\theta\,t$ "
            r"returning a tagged semantic value $\mathrm{Val}$ (an $n$-qubit matrix at $\mathrm{dens}\,n$, "
            r"an $n$-qubit matrix at $\mathrm{meas}\,m\,n$ representing the post-measurement mixture "
            r"$\sum_i P_i \rho P_i$, and a function $\mathrm{Val} \to \mathrm{Val}$ at $A \multimap B$). "
            r"Linear combinations are evaluated via pointwise matrix/function arithmetic ($\mathrm{semSum}$), "
            r"measurement elimination normalizes each block $P_i \rho P_i$ by $\tr(P_i \rho)$ before invoking "
            r"branch $i$, and $\mathrm{qlet}$ expands $\mathrm{combinedDecomposition}$ linearly."
        ),
    },
    {
        "chapter": 3,
        "file": "LambdaRhoCirc/Semantics/SemanticSubstitution.lean",
        "title": "Semantic Substitution for the Original Semantics",
        "quote": "semantic_substitution",
        "body": (
            r"Formalizing Appendix~C.5 for the original denotational semantics, this module defines environment "
            r"renaming $\mathrm{Env.rename}$ and environment substitution $\mathrm{Env.subst}$, and proves that "
            r"$\mathrm{denote}\,\theta\,(\mathrm{Term.rename}\,\xi\,t) = \mathrm{denote}\,(\theta.\mathrm{rename}\,\xi)\,t$ "
            r"and $\mathrm{denote}\,\theta\,(\mathrm{Term.subst}\,\sigma\,t) = \mathrm{denote}\,(\theta.\mathrm{subst}\,\sigma)\,t$. "
            r"Specializing gives the single-variable and $n$-ary semantic substitution identities "
            r"$\mathrm{denote\_subst0}$ and $\mathrm{denote\_substMany}$."
        ),
    },
    {
        "chapter": 3,
        "file": "LambdaRhoCirc/Semantics/Soundness.lean",
        "title": "Soundness Cases and the Measurement-Sum Counterexample",
        "quote": "soundness",
        "body": (
            r"This module proves type preservation of $\mathrm{denote}$ ($\mathrm{denote\_typed}$), "
            r"independence of the denotation from the zero-probability fallback state ($\mathrm{default\_independent}$), "
            r"and soundness of the original semantics for $\beta$-reduction, matrix evaluation rules, sum "
            r"merges, and congruence rules. It then constructs an explicit counterexample to Theorem~5.4 on "
            r"the distribution rule $\mathrm{letcaseSum}$: a closed well-typed term $\mathrm{soundnessLeft}$ of "
            r"type $\mathrm{dens}\,2$ whose scrutinee is a signed linear combination of measurements whose "
            r"$0$-outcome Born probabilities cancel to $0$ while the off-diagonal matrix block remains nonzero. "
            r"Stepping via $\mathrm{letcaseSum}$ to $\mathrm{soundnessRight}$ changes the denotation, yielding "
            r"$\mathrm{soundness\_counterexample}$ and $\mathrm{not\_soundness}$."
        ),
    },
    {
        "chapter": 3,
        "file": "LambdaRhoCirc/Semantics/Adequacy.lean",
        "title": "Contexts, Original Adequacy Counterexample, and Refined Compositionality",
        "quote": "adequacy",
        "body": (
            r"One-hole term contexts are formalized as an inductive type $\mathrm{Ctx'}$ with plugging "
            r"$\mathrm{Ctx'.plug}$ and hole-variable filling $\mathrm{Ctx'.fillVar}$. Observational equivalence "
            r"$\mathrm{ObsEq}\,A\,t\,r$ requires that for every ground-typed closing context $C$, both "
            r"$C[t]$ and $C[r]$ reduce to a common density-matrix constant $\mathrm{dens}\,k\,\rho$ with "
            r"$\mathrm{IsDensity}\,\rho$. For the original semantics, $\mathrm{soundnessLeft}$ and "
            r"$\mathrm{dens}\,2\,\mathrm{rhoOne}$ are closed, well typed of type $\mathrm{dens}\,2$, and have "
            r"equal denotations, yet the empty context separates them because $\mathrm{soundnessLeft}$ never "
            r"reduces to $\mathrm{dens}\,2\,\mathrm{rhoOne}$ ($\mathrm{adequacy\_counterexample}$, "
            r"$\mathrm{not\_adequacy}$). The module also proves environment-agreement lemmas and "
            r"$\mathrm{compositionality\_repaired}$ for the refined semantics."
        ),
    },
    # Chapter 4: Refined Measurement Semantics, Adequacy, and Discard
    {
        "chapter": 4,
        "file": "LambdaRhoCirc/Semantics/Repaired/Denotational.lean",
        "title": "Componentwise Measurement Denotational Semantics",
        "quote": "repaired_denotational",
        "body": (
            r"To make measurement elimination linear in signed combinations of measurements, the refined semantics (kept in "
            r"Lean namespace $\mathrm{Repaired}$) interprets $\mathrm{meas}\,m\,n$ as finitely supported real-valued "
            r"functions $\mathrm{Op}\,n \to_0 \mathbb{R}$ rather than collapsing a measurement sum into a single matrix. A "
            r"measurement $\mathrm{meas}\,m\,t$ stores the input matrix $\rho$ denoted by $t$ with weight one, as the point "
            r"mass $1 \cdot \delta_\rho$; linear combinations add finitely supported functions pointwise. For each stored "
            r"matrix separately, $\mathrm{letcase}$ computes the Born weights and post-measurement states and evaluates its "
            r"branches on those states ($\mathrm{letcaseSem}$). It then combines the branch results, weighting each stored "
            r"matrix's contribution by that matrix's coefficient. On $\mathrm{dens}\,n$ and $A \multimap B$, the semantic "
            r"domains are unchanged."
        ),
    },
    {
        "chapter": 4,
        "file": "LambdaRhoCirc/Semantics/Repaired/Substitution.lean",
        "title": "Semantic Substitution for the Refined Semantics",
        "quote": "semantic_substitution",
        "body": (
            r"This module establishes renaming and parallel substitution invariance for the refined denotational "
            r"semantics $\mathrm{Repaired.denote}$, yielding $\mathrm{Repaired.denote\_subst0}$ and "
            r"$\mathrm{Repaired.denote\_substMany}$ in exact parallel to the original semantics."
        ),
    },
    {
        "chapter": 4,
        "file": "LambdaRhoCirc/Semantics/Repaired/Soundness.lean",
        "title": "Unconditional Soundness of the Refined Semantics",
        "quote": "soundness",
        "body": (
            r"In the refined semantics, $\mathrm{meas}$ stores its input matrix with weight one, and $\mathrm{letcase}$ "
            r"computes Born weights and post-measurement states separately for each stored matrix before combining the "
            r"branch results. Under this componentwise measurement semantics, every reduction rule in Tables~2 and~4 "
            r"preserves denotation unconditionally: $\mathrm{Repaired.soundness}$ proves that for every "
            r"$\mathrm{Models}\,\theta\,\Gamma$, $\mathrm{Typing}\,\Gamma\,t\,A$, and $\mathrm{Step}\,t\,r$, one has "
            r"$\mathrm{Repaired.denote}\,\theta\,t = \mathrm{Repaired.denote}\,\theta\,r$. Moreover, "
            r"$\mathrm{Repaired.single\_measurement\_agrees}$ confirms that the refined semantics agrees with the original "
            r"semantics on single (unmixed) measurements, and $\mathrm{Repaired.counterexample\_sound}$ verifies invariance "
            r"on the original counterexample step."
        ),
    },
    {
        "chapter": 4,
        "file": "LambdaRhoCirc/Semantics/Repaired/Adequacy.lean",
        "title": "Hermitian Observational Equivalence and Refined Adequacy",
        "quote": "adequacy",
        "body": (
            r"To close Subject Reduction under signed linear combinations, this module introduces "
            r"$\mathrm{IsUnitHerm}\,\rho$ (Hermitian of trace $1$) and a relaxed typing judgment "
            r"$\mathrm{WTyping}\,b\,\Gamma\,t\,A$ allowing unit-trace Hermitian constants (with $b = \mathrm{true}$ "
            r"permitting arbitrary matrices in zero-weight branches). It proves unconditional Subject Reduction "
            r"($\mathrm{wtyping\_subject\_reduction}$), closed Progress ($\mathrm{wtyping\_progress}$), and "
            r"iterated Soundness ($\mathrm{wtyping\_soundness}$). Combined with Strong Normalisation, this gives "
            r"$\mathrm{ground\_normalisation}$: every closed well-typed term of type $\mathrm{dens}\,n$ reduces "
            r"to a unit-trace Hermitian constant equal to its refined denotation. "
            r"Because negative weights preclude positive-semidefinite normal forms even for $t = r = t_0$ "
            r"($\mathrm{not\_adequacy\_repaired\_density}$), observational equivalence is refined to "
            r"$\mathrm{ObsEqHerm}$, comparing unit-trace Hermitian normal forms across $\mathrm{HoleFresh}$ "
            r"contexts, yielding full Adequacy ($\mathrm{adequacy\_repaired}$)."
        ),
    },
    {
        "chapter": 4,
        "file": "LambdaRhoCirc/Semantics/Discard.lean",
        "title": "Discard as Partial Trace and the Bell-State Example",
        "quote": "discard",
        "body": (
            r"This module proves Proposition~5.1 for discarding the first qubit ($\mathrm{proposition\_5\_1}$): "
            r"for any $(n+1)$-qubit density matrix $\rho$ and any term $s$ typed in $\mathrm{Ctx.cons}\,\mathrm{none}\,\Gamma$ "
            r"(so de Bruijn index $0$ is unused in $s$), $\mathrm{qlet}\,(n+1)\,(\mathrm{dens}\,(n+1)\,\rho)\,s$ "
            r"and $\mathrm{qlet}\,n\,(\mathrm{dens}\,n\,(\mathrm{partialTrace1}\,\rho))\,(\mathrm{Term.rename}\,\mathrm{Nat.pred}\,s)$ "
            r"are joinable ($\mathrm{Join}$), reducing to a common linear combination by the Pauli-trace identity. "
            r"General $k$-th qubit discard is not separately formalized. "
            r"Examples~5.2 ($\mathrm{example\_5\_2}$, $\mathrm{example\_5\_2\_join}$) verify that discarding the "
            r"first qubit of the Bell state $\mathrm{bell00}$ reduces to the maximally mixed single-qubit state."
        ),
    },
    # Chapter 5: Quantum Protocol Examples
    {
        "chapter": 5,
        "file": "LambdaRhoCirc/Examples/Gates.lean",
        "title": "Gate and Circuit Matrices for Teleportation and Bit-Flip",
        "quote": "teleport",
        "body": (
            r"This module defines the concrete quantum gates used in Section~6: computational-basis states "
            r"$|0\rangle\langle 0|$ and $|1\rangle\langle 1|$, the Hadamard gate $\mathsf{H}$, Pauli gates "
            r"$\mathsf{X}$ and $\mathsf{Z}$, the two-qubit $\mathsf{Cnot}$ gate, and the three-qubit bit-flip "
            r"encoder $\mathsf{Enc}_3$, decoder $\mathsf{Dec}_3$, and five-qubit syndrome extractor "
            r"$\mathsf{Synd}_5$ constructed as explicit basis-permutation matrices ($\mathrm{permOp}$). "
            r"Each gate is proved to satisfy $\mathrm{IsUnitary}$."
        ),
    },
    {
        "chapter": 5,
        "file": "LambdaRhoCirc/Examples/Terms.lean",
        "title": "Teleportation and Bit-Flip Terms",
        "quote": "bitflip",
        "body": (
            r"Using the gates of the preceding module, this file encodes the Section~6 terms in de Bruijn syntax: "
            r"$\mathrm{alice}$, Bob's printed branch ordering $\mathrm{bob}$ ($\{q_3, \Z q_3, \X q_3, \Z(\X q_3)\}$) "
            r"and standard branch ordering $\mathrm{bobStd}$ ($\{q_3, \X q_3, \Z q_3, \Z(\X q_3)\}$), the "
            r"corresponding teleportation programs $\mathrm{teleport}$ and $\mathrm{teleportStd}$, and the "
            r"three-qubit bit-flip components $\mathrm{encode}$, $\mathrm{correct}$, $\mathrm{decode}$, and "
            r"$\mathrm{bitflip}$."
        ),
    },
    {
        "chapter": 5,
        "file": "LambdaRhoCirc/Examples/Typing.lean",
        "title": "Typing of Teleportation and Bit-Flip",
        "quote": "teleport",
        "body": (
            r"Every typing claim of Section~6 is proved with respect to the empty context: "
            r"$\mathrm{typing\_alice}$, $\mathrm{typing\_bob}$, $\mathrm{typing\_bobStd}$, "
            r"$\mathrm{typing\_teleport}$, and $\mathrm{typing\_teleportStd}$ for teleportation, and "
            r"$\mathrm{typing\_encode}$, $\mathrm{typing\_correct}$, $\mathrm{typing\_decode}$, and "
            r"$\mathrm{typing\_bitflip}$ for the three-qubit bit-flip code. In particular, both "
            r"$\mathrm{teleport}$ and $\mathrm{bitflip}$ have type $1 \multimap 1$."
        ),
    },
    {
        "chapter": 5,
        "file": "LambdaRhoCirc/Examples/Correctness.lean",
        "title": "Reduction of the Refined Teleportation Term to Four Branches",
        "quote": "teleport",
        "body": (
            r"As an addition beyond the paper's typing claims, this module evaluates the refined denotation of "
            r"$\mathrm{qlet}\,3$ when only the third qubit is retained ($\mathrm{denote\_qlet\_third}$), showing "
            r"that it equals the two-qubit partial trace $\mathrm{traceTwo}$. Applying this to Bob's four "
            r"measurement branches yields an explicit formula ($\mathrm{teleportStd\_value}$) reducing "
            r"$\mathrm{Repaired.denote}\,(\mathrm{teleportStd}\,\rho)$ to the sum of the four Born-weighted "
            r"and corrected partial traces of Alice's three-qubit state."
        ),
    },
    {
        "chapter": 5,
        "file": "LambdaRhoCirc/Examples/TeleportEntries.lean",
        "title": "Evaluation on the Zero State and Branch-Order Refinement",
        "quote": "teleport",
        "body": (
            r"Computing the $8\times 8$ matrix entries of Alice's circuit on the concrete input $|0\rangle\langle 0|$ "
            r"explicitly, this module proves two complementary results under the refined semantics. "
            r"For the standard branch ordering, $\mathrm{teleportStd\_ket0}$ proves "
            r"$\mathrm{Repaired.denote}\,(\mathrm{teleportStd}\,|0\rangle\langle 0|) = |0\rangle\langle 0|$. "
            r"For the printed branch ordering of Section~6.1, $\mathrm{teleport\_ket0}$ proves "
            r"$\mathrm{Repaired.denote}\,(\mathrm{teleport}\,|0\rangle\langle 0|) = \frac{1}{2}(|0\rangle\langle 0| + |1\rangle\langle 1|)$, "
            r"whence $\mathrm{teleport\_ket0\_ne}$ shows it does not return $|0\rangle\langle 0|$. "
            r"Arbitrary input states for teleportation and semantic correctness of $\mathrm{bitflip}$ are not proved."
        ),
    },
    # Chapter 6: Circuit Operational Semantics (Blueprint Addition)
    {
        "chapter": 6,
        "file": "LambdaRhoCirc/Semantics/Circuit/Basic.lean",
        "title": "Dynamic Circuit Language and Term-to-Circuit Translation",
        "quote": "blueprint_circuit",
        "body": (
            r"This chapter formalizes a circuit operational semantics that agrees with the refined denotational semantics, "
            r"derived from the repository blueprint (an addition not present in the source paper). An abstract "
            r"dynamic-circuit language $\mathrm{Circ}$ comprises circuit variables, state preparations $\mathrm{prep}$, "
            r"unitary gates $\mathrm{gate}$, tensor composition $\mathrm{tensor}$, weighted mixtures $\mathrm{mix}$, dynamic "
            r"classical branching $\mathrm{measureCase}$, measurement tags $\mathrm{measureTag}$, and a primitive "
            r"Pauli-decomposition split $\mathrm{split}$. Its operational semantics $\mathrm{Circ.run}$ evaluates circuits "
            r"directly into $\mathrm{Repaired.Val}$. A fuelled translator $\mathrm{toCircuit}$ normalizes host-side "
            r"$\beta$-redexes via $\mathrm{hostStep}$ and translates ground constructs structurally; "
            r"$\mathrm{circuit\_semantics\_agrees}$ proves that whenever $\mathrm{toCircuit}\,\mathit{fuel}\,t = "
            r"\mathrm{some}\,c$ and $\mathrm{Repaired.WTyping}\,b\,\Gamma\,t\,A$ with $A$ ground, then for every environment "
            r"$\theta$ matching $\Gamma$ ($\mathrm{Repaired.Models}\,\theta\,\Gamma$), $\mathrm{Circ.run}\,\theta\,c = "
            r"\mathrm{Repaired.denote}\,\theta\,t$. Totality of $\mathrm{toCircuitClosed}$ at the default fuel "
            r"$\mathrm{toCircuitFuel}$ is not proved, and no Qiskit or OpenQASM code generation is included."
        ),
    },
    {
        "chapter": 6,
        "file": "LambdaRhoCirc/Semantics/Circuit/Reverse.lean",
        "title": "Circuit-to-Term Translation and Physical-Fragment Equivalence",
        "quote": "blueprint_circuit",
        "body": (
            r"The reverse translation $\mathrm{ofCircuit}$ embeds every well-typed circuit "
            r"($\mathrm{CTyping}\,\Gamma\,c\,A$) into a $\lambda_\rho^\circ$ term typed under "
            r"$\mathrm{Repaired.WTyping}\,\mathrm{false}\,\Gamma$ at type $A$ ($\mathrm{ofCircuit\_typed}$). The following "
            r"results relate the circuit operational semantics to the refined denotational semantics. \begin{itemize} \item "
            r"Reverse preservation ($\mathrm{ofCircuit\_denote}$): if $\mathrm{CTyping}\,\Gamma\,c\,A$ and both $\Gamma$ and "
            r"$A$ are ground, then the refined denotation of $\mathrm{ofCircuit}\,c$ equals the circuit semantics of $c$ in "
            r"every environment matching $\Gamma$. \item Term to circuit to term ($\mathrm{ofCircuit\_toCircuit\_denote}$): "
            r"if $\mathrm{toCircuit}\,\mathit{fuel}\,t = \mathrm{some}\,c$ and $\mathrm{Repaired.WTyping}\,b\,\Gamma\,t\,A$, "
            r"and both $A$ and $\Gamma$ are ground, then the refined denotations of $\mathrm{ofCircuit}\,c$ and $t$ agree in "
            r"every environment matching $\Gamma$. \item Circuit to term to circuit ($\mathrm{toCircuit\_ofCircuit\_run}$): "
            r"if $\mathrm{CTyping}\,\Gamma\,c\,A$ and the fuel is strictly greater than the depth of $c$, then translating "
            r"$\mathrm{ofCircuit}\,c$ back succeeds and yields a circuit with the same semantics as $c$ in every "
            r"environment. \end{itemize} Circuit typing permits mixtures of function-valued variables. The circuit evaluator "
            r"keeps the first function in such a mixture, whereas the term denotation takes a pointwise weighted sum, so the "
            r"ground restrictions are needed for reverse preservation.  These results induce an equivalence "
            r"$\mathrm{circuit\_term\_equiv\_ground}$ between closed ground terms that translate and closed well-formed "
            r"ground circuits modulo semantic equality. A closed ground term that translates belongs to the physical "
            r"fragment when its denoted value is physical in every environment. Thus membership depends on the denoted "
            r"value, $\mathrm{PhysicalVal}$: a positive-semidefinite matrix, or a measurement combination with nonnegative "
            r"coefficients on positive-semidefinite matrices. A negative coefficient in the syntax does not itself exclude a "
            r"term: for a density-matrix constant $\rho$, $2\rho + (-1)\rho$ denotes the positive-semidefinite matrix "
            r"$\rho$.  Explicit witnesses show why the correspondence on raw syntax is only almost an isomorphism: "
            r"$\beta$-redexes collapse to the same circuit ($\mathrm{beta\_redex\_same\_circuit}$). The term "
            r"$2|0\rangle\langle 0| + (-1)|1\rangle\langle 1|$ translates to a circuit but is excluded from the physical "
            r"fragment because its denotation $\mathrm{diag}(2,-1)$ has the negative eigenvalue $-1$, and it matches no "
            r"physical circuit ($\mathrm{negative\_weight\_term\_not\_physical}$, "
            r"$\mathrm{negative\_weight\_term\_no\_physical\_circuit}$)."
        ),
    },
]
