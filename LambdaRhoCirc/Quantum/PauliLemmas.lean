module

public import LambdaRhoCirc.Quantum.MatrixLemmas
public import LambdaRhoCirc.Quantum.Pauli

/-!
# Pauli spectral facts

This module starts the proof of Sections 3.1–3.3 of arXiv:2608.29380.
It records that the Pauli matrices are Hermitian, that the computational
basis projectors and the explicit eigenprojectors of Section 3.2 are
single-qubit density matrices, and that each Pauli matrix is recovered
from those projectors.

Proposition 3.1, that the combined decomposition reconstructs an arbitrary
density matrix, is continued after these local facts.
-/

@[expose] public section

open Matrix
open scoped ComplexConjugate ComplexOrder

namespace LambdaRhoCirc

/-- `|0⟩⟨0|`. -/
noncomputable def proj0 : Op 1 :=
  Matrix.of fun i j => if i.val = 0 ∧ j.val = 0 then 1 else 0

/-- `|1⟩⟨1|`. -/
noncomputable def proj1 : Op 1 :=
  Matrix.of fun i j => if i.val = 1 ∧ j.val = 1 then 1 else 0

lemma isDensity_proj0 : IsDensity proj0 := by
  refine ⟨?_, ?_, ?_⟩
  · refine IsHermitian.ext ?_
    intro i j
    fin_cases i <;> fin_cases j <;> simp [proj0]
  · have hdiag : proj0 = diagonal fun i : Qubit 1 => if i.val = 0 then (1 : ℂ) else 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [proj0, diagonal]
    rw [hdiag]
    exact PosSemidef.diagonal fun i => by
      by_cases h : i.val = 0 <;> simp [h]
  · simp [trace, diag, proj0]

lemma isDensity_proj1 : IsDensity proj1 := by
  refine ⟨?_, ?_, ?_⟩
  · refine IsHermitian.ext ?_
    intro i j
    fin_cases i <;> fin_cases j <;> simp [proj1]
  · have hdiag : proj1 = diagonal fun i : Qubit 1 => if i.val = 1 then (1 : ℂ) else 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [proj1, diagonal]
    rw [hdiag]
    exact PosSemidef.diagonal fun i => by
      by_cases h : i.val = 1 <;> simp [h]
  · simp [trace, diag, proj1]
    decide

/-- The Pauli matrices are Hermitian. -/
lemma isHermitian_pauliMat (P : Pauli) : (pauliMat P).IsHermitian := by
  refine IsHermitian.ext ?_
  intro i j
  cases P <;> fin_cases i <;> fin_cases j <;> simp [pauliMat]

/-- Spectral decomposition of each Pauli matrix, Section 3.2 and Appendix A. -/
lemma pauliMat_eq_spectral (P : Pauli) :
    pauliMat P =
      (pauliEig P 0 : ℂ) • pauliProj P 0 + (pauliEig P 1 : ℂ) • pauliProj P 1 := by
  ext i j
  cases P <;> fin_cases i <;> fin_cases j <;> simp [pauliMat, pauliProj, pauliEig] <;> ring

/-- The computational-basis projectors of a single qubit are density matrices. -/
lemma isDensity_pauliProj_IZ (P : Pauli) (hP : P = .I ∨ P = .Z) (l : Fin 2) :
    IsDensity (pauliProj P l) := by
  rcases hP with hP | hP <;> subst hP <;> fin_cases l
  · simpa [pauliProj, proj0] using isDensity_proj0
  · simpa [pauliProj, proj1] using isDensity_proj1
  · simpa [pauliProj, proj0] using isDensity_proj0
  · simpa [pauliProj, proj1] using isDensity_proj1

/-- The unnormalised vector whose outer product is an `X` or `Y` eigenprojector. -/
noncomputable def pauliKet (P : Pauli) (l : Fin 2) : Qubit 1 → ℂ
  | i =>
    match P, l.val, i.val with
    | .X, 0, _ => 1
    | .X, _, 0 => 1
    | .X, _, _ => -1
    | .Y, 0, 0 => 1
    | .Y, 0, _ => Complex.I
    | .Y, _, 0 => 1
    | .Y, _, _ => -Complex.I
    | _, _, _ => 0

lemma pauliProj_eq_outer (P : Pauli) (hP : P = .X ∨ P = .Y) (l : Fin 2) :
    pauliProj P l = ((((1 / 2 : ℝ) : ℂ)) • vecMulVec (pauliKet P l) (star (pauliKet P l))) := by
  ext i j
  rcases hP with hP | hP <;> subst hP <;> fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp [pauliProj, pauliKet, vecMulVec_apply, Pi.star_apply] <;> ring

lemma isDensity_pauliProj_XY (P : Pauli) (hP : P = .X ∨ P = .Y) (l : Fin 2) :
    IsDensity (pauliProj P l) := by
  have houter := pauliProj_eq_outer P hP l
  have hpsd0 : (vecMulVec (pauliKet P l) (star (pauliKet P l))).PosSemidef :=
    posSemidef_vecMulVec_self_star _
  have hnn : (0 : ℂ) ≤ (((1 / 2 : ℝ) : ℂ)) :=
    Complex.zero_le_real.mpr (by norm_num)
  have hpsd : (pauliProj P l).PosSemidef := by
    rw [houter]
    exact hpsd0.smul hnn
  refine ⟨hpsd.1, hpsd, ?_⟩
  rcases hP with hP | hP <;> subst hP <;> fin_cases l <;>
    simp [pauliProj, trace, diag]

/-- Every explicit eigenprojector of Section 3.2 is a single-qubit density matrix. -/
lemma isDensity_pauliProj (P : Pauli) (l : Fin 2) : IsDensity (pauliProj P l) := by
  cases P
  · exact isDensity_pauliProj_IZ .I (Or.inl rfl) l
  · exact isDensity_pauliProj_XY .X (Or.inl rfl) l
  · exact isDensity_pauliProj_XY .Y (Or.inr rfl) l
  · exact isDensity_pauliProj_IZ .Z (Or.inr rfl) l

end LambdaRhoCirc
