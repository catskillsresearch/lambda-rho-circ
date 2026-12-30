module

public import LambdaRhoCirc.Quantum.PauliProp

/-!
# Partial trace over the first qubit and the Bell state

This module formalizes the partial trace `tr_1` of Section 5.1 of
arXiv:2608.29380, its linearity, density-matrix preservation, action on
Kronecker products and Pauli strings, and Example 5.1 (`tr_1(β_00) = I / 2`).
-/

@[expose] public section

open Matrix
open scoped ComplexConjugate ComplexOrder

namespace LambdaRhoCirc

/-- Partial trace over the first (leading) qubit of an `(n + 1)`-qubit
operator, Section 5.1. -/
noncomputable def partialTrace1 {n : Nat} (ρ : Op (n + 1)) : Op n :=
  Matrix.of fun i j =>
    ∑ a : Fin 2,
      ρ ((succIndexEquiv n).symm (a, i)) ((succIndexEquiv n).symm (a, j))

@[simp] lemma partialTrace1_apply {n : Nat} (ρ : Op (n + 1)) (i j : Qubit n) :
    partialTrace1 ρ i j =
      ∑ a : Fin 2,
        ρ ((succIndexEquiv n).symm (a, i)) ((succIndexEquiv n).symm (a, j)) := rfl

/-- Linearity of `partialTrace1` with respect to addition. -/
lemma partialTrace1_add {n : Nat} (A B : Op (n + 1)) :
    partialTrace1 (A + B) = partialTrace1 A + partialTrace1 B := by
  ext i j
  simp [partialTrace1_apply, Finset.sum_add_distrib]

/-- Linearity of `partialTrace1` with respect to scalar multiplication. -/
lemma partialTrace1_smul {n : Nat} (c : ℂ) (A : Op (n + 1)) :
    partialTrace1 (c • A) = c • partialTrace1 A := by
  ext i j
  simp [partialTrace1_apply]; ring

/-- Linearity of `partialTrace1` over finite sums. -/
lemma partialTrace1_sum {n : Nat} {ι : Type*} [Fintype ι] (f : ι → Op (n + 1)) :
    partialTrace1 (∑ x, f x) = ∑ x, partialTrace1 (f x) := by
  ext i j
  simp only [partialTrace1_apply, Matrix.sum_apply]
  exact Finset.sum_comm

/-- Defining property of `tr_1` on product operators (Section 5.1):
`tr_1(A ⊗ B) = tr(A) • B`. -/
lemma partialTrace1_castSuccOp_kronOp {n : Nat} (A : Op 1) (B : Op n) :
    partialTrace1 (castSuccOp n (kronOp A B)) = A.trace • B := by
  ext i j
  simp only [partialTrace1_apply, castSuccOp_apply, kronOp_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : (prodIndexEquiv 1 n).symm (((succIndexEquiv n).symm (a, i)).cast (succPow n)) = (a, i) := by
    change succIndexEquiv n ((succIndexEquiv n).symm (a, i)) = (a, i)
    exact succIndex_symm_apply n (a, i)
  have h2 : (prodIndexEquiv 1 n).symm (((succIndexEquiv n).symm (a, j)).cast (succPow n)) = (a, j) := by
    change succIndexEquiv n ((succIndexEquiv n).symm (a, j)) = (a, j)
    exact succIndex_symm_apply n (a, j)
  rw [h1, h2]

/-- On a tensor product of Pauli eigenprojectors, `tr_1` drops the first factor
since each single-qubit eigenprojector has trace `1`. -/
lemma partialTrace1_projStringOp {n : Nat} (P : Pauli) (s' : Fin n → Pauli)
    (l : Fin 2) (ls' : Fin n → Fin 2) :
    partialTrace1 (projStringOp (n + 1) (Fin.cons P s') (Fin.cons l ls')) =
      projStringOp n s' ls' := by
  have hproj :
      projStringOp (n + 1) (Fin.cons P s') (Fin.cons l ls') =
        castSuccOp n (kronOp (pauliProj P l) (projStringOp n s' ls')) := by
    simp [projStringOp, kronFun, Fin.cons_zero, Fin.cons_succ]
  rw [hproj, partialTrace1_castSuccOp_kronOp, (isDensity_pauliProj P l).2.2, one_smul]

/-- Partial trace preserves the full trace. -/
lemma trace_partialTrace1 {n : Nat} (ρ : Op (n + 1)) :
    (partialTrace1 ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag, partialTrace1_apply]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (succIndexEquiv n).symm _ _ fun _ => rfl

/-- Partial trace preserves Hermiticity. -/
lemma isHermitian_partialTrace1 {n : Nat} {ρ : Op (n + 1)} (hρ : ρ.IsHermitian) :
    (partialTrace1 ρ).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, partialTrace1_apply, star_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := congrFun (congrFun hρ.eq ((succIndexEquiv n).symm (a, i)))
    ((succIndexEquiv n).symm (a, j))
  simpa [conjTranspose_apply] using h

/-- Kraus operator selecting the `a`-th block of the leading qubit. -/
private def kraus1 {n : Nat} (a : Fin 2) : Matrix (Qubit n) (Qubit (n + 1)) ℂ :=
  Matrix.of fun i k => if k = (succIndexEquiv n).symm (a, i) then 1 else 0

private lemma partialTrace1_eq_kraus_sum {n : Nat} (ρ : Op (n + 1)) :
    partialTrace1 ρ =
      kraus1 (n := n) 0 * ρ * (kraus1 (n := n) 0)ᴴ +
      kraus1 (n := n) 1 * ρ * (kraus1 (n := n) 1)ᴴ := by
  ext i j
  simp only [partialTrace1_apply, Matrix.add_apply, Matrix.mul_apply,
    conjTranspose_apply, kraus1, Matrix.of_apply, Fin.sum_univ_two]
  have hterm : ∀ a : Fin 2,
      ∑ x : Qubit (n + 1),
        (∑ y : Qubit (n + 1),
          (if y = (succIndexEquiv n).symm (a, i) then (1 : ℂ) else 0) * ρ y x) *
        star (if x = (succIndexEquiv n).symm (a, j) then (1 : ℂ) else 0) =
      ρ ((succIndexEquiv n).symm (a, i)) ((succIndexEquiv n).symm (a, j)) := by
    intro a
    rw [Finset.sum_eq_single ((succIndexEquiv n).symm (a, j))]
    · rw [Finset.sum_eq_single ((succIndexEquiv n).symm (a, i))]
      · simp
      · intro y _ hy; simp [hy]
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    · intro x _ hx; simp [hx]
    · intro hj; exact (hj (Finset.mem_univ _)).elim
  rw [hterm 0, hterm 1]

/-- Partial trace preserves positive semidefiniteness. -/
lemma posSemidef_partialTrace1 {n : Nat} {ρ : Op (n + 1)} (hρ : ρ.PosSemidef) :
    (partialTrace1 ρ).PosSemidef := by
  rw [partialTrace1_eq_kraus_sum]
  exact (hρ.mul_mul_conjTranspose_same (kraus1 0)).add
    (hρ.mul_mul_conjTranspose_same (kraus1 1))

/-- Partial trace maps density matrices to density matrices. -/
lemma isDensity_partialTrace1 {n : Nat} {ρ : Op (n + 1)} (hρ : IsDensity ρ) :
    IsDensity (partialTrace1 ρ) :=
  ⟨isHermitian_partialTrace1 hρ.1, posSemidef_partialTrace1 hρ.2.1,
    by rw [trace_partialTrace1, hρ.2.2]⟩

/-- Tracing `(I ⊗ B) ρ` equals tracing `B · tr_1(ρ)`. -/
lemma trace_kronOp_I_mul {n : Nat} (B : Op n) (ρ : Op (n + 1)) :
    (castSuccOp n (kronOp (pauliMat .I) B) * ρ).trace =
      (B * partialTrace1 ρ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTrace1_apply]
  rw [← Fintype.sum_equiv (succIndexEquiv n).symm
    (fun p : Fin 2 × Qubit n =>
      ∑ k : Qubit (n + 1),
        castSuccOp n (kronOp (pauliMat .I) B) ((succIndexEquiv n).symm p) k *
          ρ k ((succIndexEquiv n).symm p))
    _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hinner : ∀ a : Fin 2,
      ∑ k : Qubit (n + 1),
        castSuccOp n (kronOp (pauliMat .I) B) ((succIndexEquiv n).symm (a, i)) k *
          ρ k ((succIndexEquiv n).symm (a, i)) =
      ∑ j : Qubit n,
        B i j * ρ ((succIndexEquiv n).symm (a, j)) ((succIndexEquiv n).symm (a, i)) := by
    intro a
    rw [← Fintype.sum_equiv (succIndexEquiv n).symm
      (fun q : Fin 2 × Qubit n =>
        castSuccOp n (kronOp (pauliMat .I) B)
          ((succIndexEquiv n).symm (a, i)) ((succIndexEquiv n).symm q) *
        ρ ((succIndexEquiv n).symm q) ((succIndexEquiv n).symm (a, i)))
      _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : (prodIndexEquiv 1 n).symm (((succIndexEquiv n).symm (a, i)).cast (succPow n)) = (a, i) :=
        succIndex_symm_apply n (a, i)
      have h2 : (prodIndexEquiv 1 n).symm (((succIndexEquiv n).symm (a, j)).cast (succPow n)) = (a, j) :=
        succIndex_symm_apply n (a, j)
      simp [castSuccOp_apply, kronOp_apply, h1, h2, pauliMat]
    · intro b _ hb
      refine Finset.sum_eq_zero fun j _ => ?_
      have h1 : (prodIndexEquiv 1 n).symm (((succIndexEquiv n).symm (a, i)).cast (succPow n)) = (a, i) :=
        succIndex_symm_apply n (a, i)
      have h2 : (prodIndexEquiv 1 n).symm (((succIndexEquiv n).symm (b, j)).cast (succPow n)) = (b, j) :=
        succIndex_symm_apply n (b, j)
      simp [castSuccOp_apply, kronOp_apply, h1, h2, pauliMat, hb.symm]
    · intro ha; exact (ha (Finset.mem_univ _)).elim
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]

/-- Pauli trace identity for leading `I`:
`tr((I ⊗ P_{s'}) ρ) = tr(P_{s'} · tr_1(ρ))`. -/
lemma trace_pauliStringOp_I_mul {n : Nat} (s' : Fin n → Pauli) (ρ : Op (n + 1)) :
    (pauliStringOp (n + 1) (Fin.cons .I s') * ρ).trace =
      (pauliStringOp n s' * partialTrace1 ρ).trace := by
  have h : pauliStringOp (n + 1) (Fin.cons .I s') =
      castSuccOp n (kronOp (pauliMat .I) (pauliStringOp n s')) := by
    simp [pauliStringOp, kronFun, Fin.cons_zero, Fin.cons_succ]
  rw [h, trace_kronOp_I_mul]

/-- Pauli coefficient identity for leading `I`:
`2 * α(I ⊗ P_{s'}, ρ) = α(P_{s'}, tr_1(ρ))`. -/
lemma two_mul_pauliCoeff_I {n : Nat} (s' : Fin n → Pauli) (ρ : Op (n + 1)) :
    2 * pauliCoeff (pauliStringOp (n + 1) (Fin.cons .I s')) ρ =
      pauliCoeff (pauliStringOp n s') (partialTrace1 ρ) := by
  unfold pauliCoeff
  rw [trace_pauliStringOp_I_mul, pow_succ]
  have hpow : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hpow]

/-- The two-qubit Bell state `β_00 = |Φ^+⟩⟨Φ^+|`, Example 5.1. -/
noncomputable def bell00 : Op 2 :=
  Matrix.of fun i j =>
    if (i.val = 0 ∨ i.val = 3) ∧ (j.val = 0 ∨ j.val = 3) then (1 / 2 : ℂ) else 0

private def bell00Vec : Matrix (Qubit 2) (Fin 1) ℂ :=
  Matrix.of fun i _ => if i.val = 0 ∨ i.val = 3 then 1 else 0

private lemma bell00_eq_rank1 :
    bell00 = (1 / 2 : ℂ) • (bell00Vec * (1 : Matrix (Fin 1) (Fin 1) ℂ) * bell00Vecᴴ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bell00, bell00Vec, Matrix.mul_apply, conjTranspose_apply]

/-- The Bell state `β_00` is a valid two-qubit density matrix. -/
lemma isDensity_bell00 : IsDensity bell00 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [bell00, conjTranspose_apply]
  · rw [bell00_eq_rank1]
    have hnn : (0 : ℂ) ≤ (1 / 2 : ℂ) := by simp
    exact (PosSemidef.one.mul_mul_conjTranspose_same bell00Vec).smul hnn
  · simp only [Matrix.trace, Matrix.diag, bell00, Matrix.of_apply]
    erw [Fin.sum_univ_four]
    norm_num

/-- Example 5.1: tracing out the first qubit of the Bell state `β_00` gives
the maximally mixed state `I / 2`. -/
theorem example_5_1 : partialTrace1 bell00 = maximallyMixed 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [partialTrace1_apply, bell00, maximallyMixed, succIndexEquiv,
      prodIndexEquiv, Fin.sum_univ_two]

end LambdaRhoCirc
