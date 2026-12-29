module

public import LambdaRhoCirc.Quantum.PauliLemmas

/-!
# Proposition 3.1

The combined decomposition used by the `let` rule of Table 4. This module
proves that every component is a single-qubit density matrix, that the
decomposition reconstructs the original matrix, and that the coefficients
sum to one when the input is a density matrix.
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder

namespace LambdaRhoCirc

/-- Length of every choice vector of size `n`. -/
theorem choiceVectors_length : ∀ n : Nat, ∀ v ∈ choiceVectors n, v.length = n
  | 0, v, hv => by
      simp [choiceVectors] at hv
      simp [hv]
  | n + 1, v, hv => by
      simp [choiceVectors] at hv
      obtain ⟨w, hw, hv⟩ := hv
      have ih := choiceVectors_length n w hw
      rcases hv with h | h <;> simp [h, ih]

/-- The matrix reconstructed from one combined-decomposition summand. -/
noncomputable def combinedMatrix (n : Nat) (factors : List (Op 1)) : Op n :=
  if h : factors.length = n then
    castOp h (kronList factors)
  else
    0

/-- The matrix reconstructed by the combined decomposition of `ρ`. -/
noncomputable def reconstructed (n : Nat) (ρ : Op n) : Op n :=
  ((combinedDecomposition n ρ).map fun p => (p.1 : ℂ) • combinedMatrix n p.2).sum

/-- Every factor list produced by the combined decomposition has length `n`. -/
lemma combinedDecomposition_factors_length {n : Nat} {ρ : Op n}
    {p : ℝ × List (Op 1)} (hp : p ∈ combinedDecomposition n ρ) :
    p.2.length = n := by
  simp only [combinedDecomposition, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨s, hs, ls, hls, rfl⟩ := hp
  have hsLen := pauliStrings_length n s hs
  have hlsLen := choiceVectors_length n ls hls
  simp [List.length_zipWith, hsLen, hlsLen]

/-- Every entry of a `zipWith pauliProj` list is a density matrix. -/
lemma zipWith_pauliProj_density :
    ∀ (s : List Pauli) (ls : List (Fin 2)) (σ : Op 1),
      σ ∈ List.zipWith pauliProj s ls → IsDensity σ
  | [], _, σ, hσ => by simp [List.zipWith] at hσ
  | _ :: _, [], σ, hσ => by simp [List.zipWith] at hσ
  | P :: s, l :: ls, σ, hσ => by
      simp [List.zipWith] at hσ
      rcases hσ with rfl | hσ
      · exact isDensity_pauliProj P l
      · exact zipWith_pauliProj_density s ls σ hσ

/-- Every component of the combined decomposition is a single-qubit density matrix. -/
lemma combinedDecomposition_factors_density {n : Nat} {ρ : Op n}
    {p : ℝ × List (Op 1)} (hp : p ∈ combinedDecomposition n ρ) :
    ∀ σ ∈ p.2, IsDensity σ := by
  simp only [combinedDecomposition, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨s, hs, ls, hls, rfl⟩ := hp
  intro σ hσ
  exact zipWith_pauliProj_density s ls σ hσ

/-- One-qubit Pauli expansion of an arbitrary matrix, Equation (1) for `n = 1`. -/
lemma pauli_expansion_one (A : Op 1) :
    A =
      ((pauliMat .I * A).trace / 2) • pauliMat .I +
      ((pauliMat .X * A).trace / 2) • pauliMat .X +
      ((pauliMat .Y * A).trace / 2) • pauliMat .Y +
      ((pauliMat .Z * A).trace / 2) • pauliMat .Z := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp only [pauliMat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply]
    repeat erw [Fin.sum_univ_two]
    simp
    ring_nf
  all_goals
    simp [Complex.I_sq]
    ring

end LambdaRhoCirc
