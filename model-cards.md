# Model Cards

AI systems that contributed to this Lean 4 formalization of
Alejandro Díaz-Caro and Tomás Miguez, *A quantum let within the lambda calculus*
([arXiv:2608.29380](https://arxiv.org/abs/2608.29380)), extending `λ_ρ^∘`
([arXiv:1705.00097](https://arxiv.org/abs/1705.00097)).
Human lead: Lars Warren Ericson (Catskills Research Company).

| System | Role | Dates | Contribution |
|---|---|---|---|
| cursor-cloud-agent | Formalizer (PRs #1–#10) | 2026-12-29 to 2026-12-30 | Authored syntax, matrix and Pauli libraries, Proposition 3.1, de Bruijn substitution, typing, reduction, Subject Reduction counterexample, Progress, original denotational semantics, Soundness counterexample, and refined componentwise measurement semantics and Soundness. The specific underlying model name was not recorded in repository git history or PR metadata. |
| grok-bot | Formalizer and Writeup (PRs #11–#17, writeup) | 2026-12-29 to 2026-12-30 | Authored first-qubit Discard as Partial Trace (Proposition 5.1, Examples 5.1–5.2), Section 6 typing and teleportation `|0⟩⟨0|` evaluation (printed branch-order counterexample and standard-order refinement), Strong Normalisation (Theorem 5.3), Adequacy counterexample and refined Adequacy (Theorem 5.5), blueprint circuit operational semantics in both directions, English writeup PDF, Hexagon zip, and Palomar setup. |

## cursor-cloud-agent

- **Toolchain:** `leanprover/lean4:v4.37.1`, Mathlib `v4.37.1`.
- **Recorded metadata:** Git commits and PRs #1–#10 carry Cursor cloud-agent footers without naming the underlying model; no specific model identifier is guessed here.
- **Verification:** All merged modules pass `lake build` and `.github/check.py` with 0 errors, 0 warnings, 0 `sorry`, and 0 custom `axiom`.

## grok-bot

- **Toolchain:** `leanprover/lean4:v4.37.1`, Mathlib `v4.37.1`.
- **Verification:** `lake build` and `lake build LambdaRhoCircComparator.Challenge LambdaRhoCircComparator.Solution` pass with 0 errors and 0 warnings; all library modules in `LambdaRhoCirc/` have 0 `sorry` and 0 custom `axiom`; all headline theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`.
- **Provenance:** Based on Díaz-Caro & Miguez (2026) (`arXiv:2608.29380`), Díaz-Caro (2017) (`arXiv:1705.00097`), and the repository blueprint `lambda-rho-circ-blueprint-mpe.md`. None of the authors of the source papers was contacted during this formalization.
