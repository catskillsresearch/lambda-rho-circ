module

public import LambdaRhoCirc.StatementDefs

/-!
# Palomar challenge: Formalization of lambda calculus with quantum let in Lean 4

The theorem statements below are the only holes. Every definition that occurs
in them is imported from LambdaRhoCirc.StatementDefs, which the library also
imports, so the definitions are shared rather than copied. Only the theorem
proofs are sorry in the Challenge.
-/

@[expose] public section

open Matrix
open scoped Kronecker Classical ComplexOrder ComplexConjugate BigOperators

namespace LambdaRhoCirc

/-- Proposition 3.1, reconstruction. A Hermitian matrix is recovered from its
combined Pauli decomposition. Density matrices are the case used by `let`. -/
theorem reconstructed_eq (n : Nat) {ρ : Op n} (hρ : ρ.IsHermitian) :
    reconstructed n ρ = ρ := by
  sorry

/-- Proposition 3.1, coefficient sum. The combined coefficients of a density
matrix sum to one. -/
theorem combinedDecomposition_coeff_sum (n : Nat) {ρ : Op n} (hρ : IsDensity ρ) :
    ((combinedDecomposition n ρ).map Prod.fst).sum = 1 := by
  sorry

/-- Theorem 5.1 fails for the unguarded collapse of Table 2. The closed term
`2 |0⟩⟨0| + (-1) |1⟩⟨1|` has type `1`, and it reduces to the matrix
`2 |0⟩⟨0| - |1⟩⟨1|`, which is not positive semidefinite and therefore is
not typed by `ax_ρ`. -/
theorem subject_reduction_counterexample :
    Typing Ctx.empty subjectReductionCounterTerm (.dens 1) ∧
      Step subjectReductionCounterTerm (.dens 1 subjectReductionCounterMatrix) ∧
      ¬ Typing Ctx.empty (.dens 1 subjectReductionCounterMatrix) (.dens 1) := by
  sorry

/-- Theorem 5.1, as stated, does not hold for the calculus of Tables 2 and 3
with the coefficient revision of Section 3.4. -/
theorem not_subject_reduction :
    ¬ ∀ (Γ : Ctx) (t r : Term) (A : Ty),
        Typing Γ t A → Step t r → Typing Γ r A := by
  sorry

/-- Theorem 5.2. A closed well-typed term is a value or reduces. -/
theorem progress {t : Term} {A : Ty} (ht : Typing Ctx.empty t A) :
    Value t ∨ ∃ r, Step t r := by
  sorry

/-- Theorem 5.3 (Strong Normalisation): every closed well-typed term is
strongly normalising under `Step`. -/
theorem strong_normalisation {t : Term} {A : Ty}
    (ht : Typing Ctx.empty t A) : SNStep t := by
  sorry

/-- Theorem 5.4, as stated, does not hold for the calculus of Tables 2 and 4
with the coefficient revision of Section 3.4. -/
theorem not_soundness :
    ¬ ∀ (θ : Env) (t r : Term),
        Typing Ctx.empty t (.dens 2) → Step t r →
          denote θ t = denote θ r := by
  sorry

end LambdaRhoCirc

namespace LambdaRhoCirc.Repaired

/-- Soundness of the repaired semantics: every reduction preserves the
denotation of a well-typed term. -/
theorem soundness {Γ : Ctx} {θ : Env} {t r : Term} {A : Ty}
    (hθ : Models θ Γ) (ht : Typing Γ t A) (hs : Step t r) :
    denote θ t = denote θ r := by
  sorry

end LambdaRhoCirc.Repaired

namespace LambdaRhoCirc.AdequacyCE

theorem not_adequacy : ¬ AdequacyStatement := by
  sorry

end LambdaRhoCirc.AdequacyCE

namespace LambdaRhoCirc.Repaired

/-- Ground normalisation: every closed well-typed ground term reduces in
finitely many steps to a unit-trace Hermitian matrix constant whose matrix
matches its repaired denotation. -/
theorem ground_normalisation {t : Term} {n : Nat}
    (ht : Typing Ctx.empty t (.dens n)) :
    ∃ ρ : Op n, IsUnitHerm ρ ∧ Steps t (.dens n ρ) ∧
      denote Env.empty t = ⟨.dens n, ρ⟩ := by
  sorry

/-- Theorem 5.5 (Adequacy) for the repaired semantics, up to unit-trace
Hermitian matrix normal forms. -/
theorem adequacy_repaired {A : Ty} {t r : Term}
    (ht : Typing Ctx.empty t A) (hr : Typing Ctx.empty r A)
    (heq : denote Env.empty t = denote Env.empty r) :
    ObsEqHerm A t r := by
  sorry

/-- Even for the repaired semantics and `t = r`, literal `ObsEq` (which
demands a positive-semidefinite `IsDensity` normal form) fails on
`subjectReductionCounterTerm`, because Section 3.4 allows negative weights
that collapse to a unit-trace Hermitian matrix with a negative eigenvalue. -/
theorem not_adequacy_repaired_density :
    ∃ (A : Ty) (t : Term),
      Typing Ctx.empty t A ∧
      denote Env.empty t = denote Env.empty t ∧
      ¬ ObsEq A t t := by
  sorry

end LambdaRhoCirc.Repaired

namespace LambdaRhoCirc

/-- Proposition 5.1 (Discard as Partial Trace), Section 5.1 of arXiv:2608.29380:
if `ρ` is an `(n + 1)`-qubit density matrix and `s` is typed without the
first qubit variable (`Ctx.cons none Γ ⊢ s : A`), then
`let x^{⊗(n+1)} = ρ in s ↓ let y^{⊗n} = tr_1(ρ) in s[y_1/x_2, ..., y_n/x_{n+1}]`. -/
theorem proposition_5_1 {n : Nat} {Γ : Ctx} {A : Ty}
    (ρ : Op (n + 1)) (_hρ : IsDensity ρ)
    {s : Term} (hs : Typing (Ctx.cons none Γ) s A) :
    Join (.qlet (n + 1) (.dens (n + 1) ρ) s)
         (.qlet n (.dens n (partialTrace1 ρ)) (Term.rename Nat.pred s)) := by
  sorry

/-- Example 5.2: `let x^{⊗2} = β_00 in x_2` reduces to `tr_1(β_00) = I / 2`. -/
theorem example_5_2 :
    Steps (.qlet 2 (.dens 2 bell00) (.var 1)) (.dens 1 (maximallyMixed 1)) := by
  sorry

end LambdaRhoCirc

namespace LambdaRhoCirc.Examples

/-- The teleportation term as printed has type `1 ⊸ 1`. -/
theorem typing_teleport : Typing Ctx.empty teleport (.lolli (.dens 1) (.dens 1)) := by
  sorry

/-- The teleportation term with the standard branch order has type `1 ⊸ 1`. -/
theorem typing_teleportStd : Typing Ctx.empty teleportStd (.lolli (.dens 1) (.dens 1)) := by
  sorry

/-- The bit-flip term has type `1 ⊸ 1`. -/
theorem typing_bitflip : Typing Ctx.empty bitflip (.lolli (.dens 1) (.dens 1)) := by
  sorry

/-- On the input ket0, the teleportation term with the standard branch
order returns the input. -/
theorem teleportStd_ket0 :
    Repaired.denote Repaired.Env.empty (.app teleportStd (.dens 1 ket0)) = ⟨.dens 1, ket0⟩ := by
  sorry

/-- On the input ket0, the teleportation term as printed, with branch
order q3, Z q3, X q3, Z (X q3), returns the maximally mixed state. -/
theorem teleport_ket0 :
    Repaired.denote Repaired.Env.empty (.app teleport (.dens 1 ket0)) =
      ⟨.dens 1, (1 / 2 : ℝ) • (ket0 + ket1)⟩ := by
  sorry

/-- Counterexample: the teleportation term as printed does not return its
input on ket0. -/
theorem teleport_ket0_ne :
    Repaired.denote Repaired.Env.empty (.app teleport (.dens 1 ket0)) ≠ ⟨.dens 1, ket0⟩ := by
  sorry

end LambdaRhoCirc.Examples

namespace LambdaRhoCirc.Circuit

/-- The circuit operational semantics agrees with the repaired denotational
semantics on every closed ground term that translates to a circuit. -/
theorem circuit_semantics_agrees (fuel : Nat) : CorrectC fuel := by
  sorry

theorem ofCircuit_typed {Γ : Ctx} {c : Circ} {A : Ty} (h : CTyping Γ c A) :
    Repaired.WTyping false Γ (ofCircuit c) A := by
  sorry

/-- The translated term denotes the circuit semantics. -/
theorem ofCircuit_denote {Γ : Ctx} {c : Circ} {A : Ty} (h : CTyping Γ c A)
    (hΓ : CtxGround Γ) (hA : IsGround A) :
    ∀ θ : Repaired.Env, Repaired.Models θ Γ →
    Repaired.denote θ (ofCircuit c) = Circ.run θ c := by
  sorry

/-- Round trip from terms to circuits and back preserves the repaired denotation. -/
theorem ofCircuit_toCircuit_denote {fuel : Nat} {t : Term} {c : Circ} {Γ : Ctx} {A : Ty}
    (hc : toCircuit fuel t = some c) {b : Bool} (ht : Repaired.WTyping b Γ t A)
    (hA : IsGround A) (hΓ : CtxGround Γ) (θ : Repaired.Env) (hθ : Repaired.Models θ Γ) :
    Repaired.denote θ (ofCircuit c) = Repaired.denote θ t := by
  sorry

/-- Round trip from circuits to terms and back preserves the circuit semantics,
given enough fuel. -/
theorem toCircuit_ofCircuit_run {c : Circ} {Γ : Ctx} {A : Ty} (ht : CTyping Γ c A)
    {fuel : Nat} (hf : c.depth < fuel) :
    ∃ c', toCircuit fuel (ofCircuit c) = some c' ∧ ∀ θ, Circ.run θ c' = Circ.run θ c := by
  sorry

/-- The term `2 |0⟩⟨0| + (-1) |1⟩⟨1|` is closed, well typed and translates to a
circuit, but its denotation is not positive semidefinite. -/
theorem negative_weight_term_not_physical :
    Repaired.WTyping false Ctx.empty subjectReductionCounterTerm (.dens 1) ∧
    (∃ c, toCircuit 10 subjectReductionCounterTerm = some c) ∧
    ∀ θ, ¬ PhysicalVal (Repaired.denote θ subjectReductionCounterTerm) := by
  sorry

/-- No circuit of the physical fragment has the semantics of
`2 |0⟩⟨0| + (-1) |1⟩⟨1|`. -/
theorem negative_weight_term_no_physical_circuit (c : PCirc) (θ : Repaired.Env) :
    Circ.run θ c.base.circ ≠ Repaired.denote θ subjectReductionCounterTerm := by
  sorry

/-- Many-to-one: the beta redex `(λ x. x) |0⟩⟨0|` and its reduct `|0⟩⟨0|`
are syntactically different, yet both translate to the same circuit. -/
theorem beta_redex_same_circuit :
    Term.app (.lam (.dens 1) (.dens 1) (.var 0)) (.dens 1 proj0) ≠ .dens 1 proj0 ∧
    toCircuit 5 (.app (.lam (.dens 1) (.dens 1) (.var 0)) (.dens 1 proj0)) =
      toCircuit 5 (.dens 1 proj0) := by
  sorry

end LambdaRhoCirc.Circuit
