module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.UnitaryGroup
public import LambdaRhoCirc.Quantum.Matrices

/-!
# Matrix lemmas for the rewrite rules

These lemmas support Subject Reduction for the matrix rules of Table 2 of
arXiv:2608.29380: unitary evolution, tensor, collapse of a combination of
density matrices, and measurement.

The 2026 extension allows negative coefficients (Section 3.4). A real
combination of density matrices whose coefficients sum to one is Hermitian
and has trace one, but it need not be positive semidefinite. Convex
combinations, including the Born weights of a measurement, are always
density matrices.
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder

namespace LambdaRhoCirc

/-- A left unitary is also a right unitary. -/
lemma isUnitary_mul_conjTranspose {n : Nat} {U : Op n} (hU : IsUnitary U) :
    U * U.conjTranspose = 1 := by
  have hUinv : U * U⁻¹ = 1 :=
    mul_nonsing_inv U (isUnit_det_of_left_inverse hU)
  rwa [← inv_eq_left_inv hU]

/-- The identity is unitary. -/
lemma isUnitary_one {n : Nat} : IsUnitary (1 : Op n) := by
  simp [IsUnitary]

/-- Reindexing preserves the trace. -/
lemma trace_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (A : Matrix ι ι ℂ) : (reindex e e A).trace = A.trace := by
  simp only [trace, diag, reindex_apply, submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

/-- Reindexing preserves the density-matrix predicate. -/
lemma isDensity_reindex {n m : Nat} (e : Qubit n ≃ Qubit m) {ρ : Op n}
    (hρ : IsDensity ρ) : IsDensity (reindex e e ρ) :=
  ⟨hρ.1.reindex e, hρ.2.1.submatrix e.symm, (trace_reindex e ρ).trans hρ.2.2⟩

/-- Reindexing preserves unitarity. -/
lemma isUnitary_reindex {n m : Nat} (e : Qubit n ≃ Qubit m) {U : Op n}
    (hU : IsUnitary U) : IsUnitary (reindex e e U) := by
  unfold IsUnitary
  have hmul : reindex e e (U.conjTranspose * U) =
      reindex e e U.conjTranspose * reindex e e U :=
    map_mul (reindexAlgEquiv ℂ ℂ e) _ _
  rw [conjTranspose_reindex, ← hmul, hU]
  simp [reindex_apply]

/-- Casting along an equality of qubit counts preserves density. -/
lemma isDensity_castOp {n n' : Nat} (h : n = n') {ρ : Op n} (hρ : IsDensity ρ) :
    IsDensity (castOp h ρ) := by
  subst h
  exact hρ

/-- Casting along an equality of qubit counts preserves unitarity. -/
lemma isUnitary_castOp {n n' : Nat} (h : n = n') {U : Op n} (hU : IsUnitary U) :
    IsUnitary (castOp h U) := by
  subst h
  exact hU

/-- The Kronecker product of two density matrices is a density matrix, as a
matrix indexed by pairs. -/
lemma isDensity_kronecker {n m : Nat} {ρ : Op n} {σ : Op m}
    (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    (ρ ⊗ₖ σ).IsHermitian ∧ (ρ ⊗ₖ σ).PosSemidef ∧ (ρ ⊗ₖ σ).trace = 1 := by
  refine ⟨?_, hρ.2.1.kronecker hσ.2.1, ?_⟩
  · change (ρ ⊗ₖ σ)ᴴ = ρ ⊗ₖ σ
    rw [conjTranspose_kronecker, hρ.1.eq, hσ.1.eq]
  · rw [trace_kronecker, hρ.2.2, hσ.2.2, mul_one]

/-- The Kronecker product of density matrices is a density matrix. -/
lemma isDensity_kronOp {n m : Nat} {ρ : Op n} {σ : Op m}
    (hρ : IsDensity ρ) (hσ : IsDensity σ) : IsDensity (kronOp ρ σ) := by
  have hk := isDensity_kronecker hρ hσ
  refine ⟨?_, ?_, ?_⟩
  · exact (show (ρ ⊗ₖ σ).IsHermitian from hk.1).reindex _
  · exact hk.2.1.submatrix (prodIndexEquiv n m).symm
  · exact (trace_reindex (prodIndexEquiv n m) (ρ ⊗ₖ σ)).trans hk.2.2

/-- The Kronecker product of unitaries is unitary. -/
lemma isUnitary_kronOp {n m : Nat} {U : Op n} {V : Op m}
    (hU : IsUnitary U) (hV : IsUnitary V) : IsUnitary (kronOp U V) := by
  have hU' : U ∈ unitaryGroup (Qubit n) ℂ :=
    (Unitary.mem_iff).2 ⟨hU, isUnitary_mul_conjTranspose hU⟩
  have hV' : V ∈ unitaryGroup (Qubit m) ℂ :=
    (Unitary.mem_iff).2 ⟨hV, isUnitary_mul_conjTranspose hV⟩
  have hk := kronecker_mem_unitary hU' hV'
  have hkU : (U ⊗ₖ V).conjTranspose * (U ⊗ₖ V) = 1 := (Unitary.mem_iff.1 hk).1
  unfold IsUnitary kronOp
  have hmul :
      reindex (prodIndexEquiv n m) (prodIndexEquiv n m)
          ((U ⊗ₖ V).conjTranspose * (U ⊗ₖ V)) =
        reindex (prodIndexEquiv n m) (prodIndexEquiv n m) (U ⊗ₖ V).conjTranspose *
          reindex (prodIndexEquiv n m) (prodIndexEquiv n m) (U ⊗ₖ V) :=
    map_mul (reindexAlgEquiv ℂ ℂ (prodIndexEquiv n m)) _ _
  rw [conjTranspose_reindex, ← hmul, hkU]
  simp [reindex_apply]

/-- Padding a unitary by identities yields a unitary. -/
lemma isUnitary_padRight {m n : Nat} (h : m ≤ n) {U : Op m} (hU : IsUnitary U) :
    IsUnitary (padRight h U) :=
  isUnitary_castOp (Nat.add_sub_of_le h) (isUnitary_kronOp hU isUnitary_one)

/-- Unitary evolution preserves density matrices. Table 2, rule `U^m ρ^n`. -/
lemma isDensity_evolve {n : Nat} {U ρ : Op n} (hU : IsUnitary U) (hρ : IsDensity ρ) :
    IsDensity (evolve U ρ) := by
  refine ⟨?_, hρ.2.1.mul_mul_conjTranspose_same U, ?_⟩
  · change (U * ρ * U.conjTranspose)ᴴ = U * ρ * U.conjTranspose
    simp [conjTranspose_mul, hρ.1.eq, Matrix.mul_assoc]
  · unfold evolve
    rw [trace_mul_cycle, hU, one_mul, hρ.2.2]

/-- Computational-basis projectors are Hermitian. -/
lemma isHermitian_basisProj (m : Nat) (i : Qubit m) : (basisProj m i).IsHermitian := by
  refine isHermitian_diagonal_of_self_adjoint _ ?_
  funext j
  by_cases h : j = i <;> simp [h]

/-- Computational-basis projectors are idempotent. -/
lemma basisProj_idem (m : Nat) (i : Qubit m) :
    basisProj m i * basisProj m i = basisProj m i := by
  unfold basisProj
  rw [diagonal_mul_diagonal]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h]

/-- Computational-basis projectors are positive semidefinite. -/
lemma posSemidef_basisProj (m : Nat) (i : Qubit m) : (basisProj m i).PosSemidef :=
  PosSemidef.diagonal fun j => by
    by_cases h : j = i <;> simp [h]

/-- The computational-basis projectors sum to the identity. -/
lemma sum_basisProj (m : Nat) : ∑ i : Qubit m, basisProj m i = 1 := by
  ext j k
  simp [basisProj]
  by_cases hjk : j = k
  · subst hjk
    simp
  · simp [hjk]

/-- The maximally mixed state is a density matrix. -/
lemma isDensity_maximallyMixed (n : Nat) : IsDensity (maximallyMixed n) := by
  have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hnn : (0 : ℂ) ≤ (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) :=
    Complex.zero_le_real.mpr (inv_nonneg.mpr hpos.le)
  have hsmul : maximallyMixed n = (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Op n) := by
    unfold maximallyMixed
    congr 1
    simp
  rw [hsmul]
  refine ⟨isHermitian_one.smul (IsSelfAdjoint.of_nonneg hnn), PosSemidef.one.smul hnn, ?_⟩
  have hcard : (Fintype.card (Qubit n) : ℂ) = (2 ^ n : ℂ) := by simp [Qubit]
  rw [trace_smul, trace_one, hcard]
  have hne : (2 ^ n : ℂ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero n (two_ne_zero : (2 : ℕ) ≠ 0))
  field_simp [hne]
  simp [div_eq_inv_mul]

/-- A weighted sum of Hermitian matrices is Hermitian. -/
lemma isHermitian_weightedSum {n : Nat} {xs : List (ℝ × Op n)}
    (h : ∀ p ∈ xs, p.2.IsHermitian) : (weightedSum xs).IsHermitian := by
  induction xs with
  | nil =>
      simp [weightedSum]
  | cons p ps ih =>
      have hp : ((p.1 : ℂ) • p.2).IsHermitian :=
        (h p (by simp)).smul (by simp [IsSelfAdjoint, Complex.conj_ofReal])
      have hps : (weightedSum ps).IsHermitian :=
        ih fun q hq => h q (by simp [hq])
      simpa [weightedSum] using hp.add hps

/-- The trace of a weighted sum is the weighted sum of the traces. -/
lemma trace_weightedSum {n : Nat} (xs : List (ℝ × Op n)) :
    (weightedSum xs).trace = (xs.map fun p => (p.1 : ℂ) * p.2.trace).sum := by
  induction xs with
  | nil =>
      simp [weightedSum]
  | cons p ps ih =>
      simp [weightedSum, trace_add, trace_smul]
      congr 1
      refine List.map_congr_left ?_
      intro q hq
      simp [trace_smul]

/-- A nonnegative combination of positive semidefinite matrices is positive
semidefinite. -/
lemma posSemidef_weightedSum_nonneg {n : Nat} {xs : List (ℝ × Op n)}
    (hnn : ∀ p ∈ xs, 0 ≤ p.1) (hd : ∀ p ∈ xs, IsDensity p.2) :
    (weightedSum xs).PosSemidef := by
  induction xs with
  | nil =>
      simpa [weightedSum] using (PosSemidef.zero : (0 : Op n).PosSemidef)
  | cons p ps ih =>
      have hp : 0 ≤ p.1 := hnn p (by simp)
      have hsmul : ((p.1 : ℂ) • p.2).PosSemidef :=
        (hd p (by simp)).2.1.smul (Complex.zero_le_real.mpr hp)
      have hps : (weightedSum ps).PosSemidef :=
        ih (fun q hq => hnn q (List.mem_cons_of_mem _ hq))
          (fun q hq => hd q (List.mem_cons_of_mem _ hq))
      simpa [weightedSum] using hsmul.add hps

/-- If every matrix is a density matrix, the weighted trace is the sum of the
coefficients. -/
lemma weightedSum_trace_eq_coeff_sum {n : Nat} {xs : List (ℝ × Op n)}
    (hd : ∀ p ∈ xs, IsDensity p.2) :
    (xs.map fun p => (p.1 : ℂ) * p.2.trace).sum =
      ((xs.map Prod.fst).sum : ℂ) := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
      have hdp : p.2.trace = 1 := (hd p (by simp)).2.2
      have hdps : ∀ q ∈ ps, IsDensity q.2 := fun q hq => hd q (List.mem_cons_of_mem _ hq)
      simp [hdp, ih hdps]

/-- A convex combination of density matrices is a density matrix. -/
lemma isDensity_weightedSum_nonneg {n : Nat} {xs : List (ℝ × Op n)}
    (hnn : ∀ p ∈ xs, 0 ≤ p.1)
    (hsum : (xs.map Prod.fst).sum = 1)
    (hd : ∀ p ∈ xs, IsDensity p.2) :
    IsDensity (weightedSum xs) := by
  refine ⟨isHermitian_weightedSum fun p hp => (hd p hp).1, ?_, ?_⟩
  · exact posSemidef_weightedSum_nonneg hnn hd
  · have htr :
        (xs.map fun p => (p.1 : ℂ) * p.2.trace).sum =
          ((xs.map Prod.fst).sum : ℂ) :=
      weightedSum_trace_eq_coeff_sum hd
    rw [trace_weightedSum, htr, hsum]
    simp

/-- A real combination of density matrices with coefficient sum one is
Hermitian and has trace one. Positive-semidefiniteness can fail when a
coefficient is negative. -/
lemma weightedSum_hermitian_trace_one {n : Nat} {xs : List (ℝ × Op n)}
    (hsum : (xs.map Prod.fst).sum = 1)
    (hd : ∀ p ∈ xs, IsDensity p.2) :
    (weightedSum xs).IsHermitian ∧ (weightedSum xs).trace = 1 := by
  refine ⟨isHermitian_weightedSum fun p hp => (hd p hp).1, ?_⟩
  have htr :
      (xs.map fun p => (p.1 : ℂ) * p.2.trace).sum =
        ((xs.map Prod.fst).sum : ℂ) :=
    weightedSum_trace_eq_coeff_sum hd
  rw [trace_weightedSum, htr, hsum]
  simp

/-- For a Hermitian idempotent, the Born weight is the real part of `tr(π ρ)`. -/
lemma bornProb_eq_trace_re {n : Nat} {π ρ : Op n}
    (hπ : π.IsHermitian) (hIdem : π * π = π) :
    bornProb π ρ = (π * ρ).trace.re := by
  simp [bornProb, hπ.eq, hIdem]

/-- The Born weight of a projector on a density matrix is nonnegative. -/
lemma bornProb_nonneg {n : Nat} {π ρ : Op n}
    (hπ : π.IsHermitian) (hIdem : π * π = π) (hρ : IsDensity ρ) :
    0 ≤ bornProb π ρ := by
  have hpsd : (π * ρ * π).PosSemidef := by
    simpa [hπ.eq] using hρ.2.1.mul_mul_conjTranspose_same π
  have htr : 0 ≤ (π * ρ * π).trace := hpsd.trace_nonneg
  have hcycle : (π * ρ).trace = (π * ρ * π).trace := by
    rw [trace_mul_cycle, hIdem]
  have hre : 0 ≤ ((π * ρ * π).trace).re := (Complex.le_def.mp htr).1
  simpa [bornProb_eq_trace_re hπ hIdem, hcycle] using hre

/-- The trace of `π ρ π` equals the Born weight, as a complex number. -/
lemma trace_proj_conj {n : Nat} {π ρ : Op n}
    (hπ : π.IsHermitian) (hIdem : π * π = π) (hρ : IsDensity ρ) :
    (π * ρ * π).trace = (bornProb π ρ : ℂ) := by
  have hcycle : (π * ρ * π).trace = (π * ρ).trace := by
    rw [trace_mul_cycle, hIdem]
  have hstar : star ((π * ρ).trace) = (π * ρ).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hρ.1.eq, hπ.eq, trace_mul_comm]
  have hre : (π * ρ).trace = ((π * ρ).trace.re : ℂ) :=
    (Complex.conj_eq_iff_re.mp (by simpa [Complex.star_def] using hstar)).symm
  rw [hcycle, hre, bornProb_eq_trace_re hπ hIdem]

/-- Post-measurement states of density matrices are density matrices. -/
lemma isDensity_postMeas {n : Nat} {π ρ : Op n}
    (hπ : π.IsHermitian) (hIdem : π * π = π) (hρ : IsDensity ρ) :
    IsDensity (postMeas π ρ) := by
  unfold postMeas
  dsimp
  split_ifs with hp
  · exact isDensity_maximallyMixed n
  · have hp0 : 0 ≤ bornProb π ρ := bornProb_nonneg hπ hIdem hρ
    have hpsd : (π * ρ * π).PosSemidef := by
      simpa [hπ.eq] using hρ.2.1.mul_mul_conjTranspose_same π
    have hnn : (0 : ℂ) ≤ ((bornProb π ρ : ℂ)⁻¹) := by
      rw [← Complex.ofReal_inv]
      exact Complex.zero_le_real.mpr (inv_nonneg.mpr hp0)
    have hform : ((bornProb π ρ : ℂ)⁻¹) • (π * ρ * π.conjTranspose) =
        ((bornProb π ρ : ℂ)⁻¹) • (π * ρ * π) := by
      rw [hπ.eq]
    rw [hform]
    refine ⟨hpsd.1.smul (IsSelfAdjoint.of_nonneg hnn), hpsd.smul hnn, ?_⟩
    rw [trace_smul, trace_proj_conj hπ hIdem hρ]
    have hne : (bornProb π ρ : ℂ) ≠ 0 := by
      exact_mod_cast hp
    field_simp [hne]
    simpa [div_eq_inv_mul] using inv_mul_cancel₀ hne

/-- Reindexing preserves products. -/
lemma reindex_mul {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (A B : Matrix ι ι ℂ) :
    reindex e e (A * B) = reindex e e A * reindex e e B :=
  map_mul (reindexAlgEquiv ℂ ℂ e) A B

/-- Casting preserves products. -/
lemma castOp_mul {n n' : Nat} (h : n = n') (A B : Op n) :
    castOp h (A * B) = castOp h A * castOp h B := by
  subst h
  rfl

/-- Casting preserves the identity. -/
lemma castOp_one {n n' : Nat} (h : n = n') : castOp h (1 : Op n) = 1 := by
  subst h
  rfl

/-- Casting preserves the Hermitian property. -/
lemma isHermitian_castOp {n n' : Nat} (h : n = n') {A : Op n} (hA : A.IsHermitian) :
    (castOp h A).IsHermitian := by
  subst h
  exact hA

/-- Casting commutes with finite sums. -/
lemma castOp_sum {n n' : Nat} (h : n = n') {ι : Type*} (s : Finset ι) (f : ι → Op n) :
    ∑ i ∈ s, castOp h (f i) = castOp h (∑ i ∈ s, f i) := by
  subst h
  rfl

/-- Padded computational-basis projectors are Hermitian and idempotent. -/
lemma pad_basisProj_hermitian_idem {m n : Nat} (h : m ≤ n) (i : Qubit m) :
    (padRight h (basisProj m i)).IsHermitian ∧
      padRight h (basisProj m i) * padRight h (basisProj m i) =
        padRight h (basisProj m i) := by
  let π := basisProj m i
  let e := prodIndexEquiv m (n - m)
  let κ : Op (m + (n - m)) := reindex e e (π ⊗ₖ (1 : Op (n - m)))
  have hH : π.IsHermitian := isHermitian_basisProj m i
  have hI : π * π = π := basisProj_idem m i
  have hkH : (π ⊗ₖ (1 : Op (n - m))).IsHermitian := by
    change (π ⊗ₖ (1 : Op (n - m)))ᴴ = π ⊗ₖ 1
    rw [conjTranspose_kronecker, hH.eq, conjTranspose_one]
  have hkI : (π ⊗ₖ (1 : Op (n - m))) * (π ⊗ₖ 1) = π ⊗ₖ 1 := by
    rw [← mul_kronecker_mul, hI, mul_one]
  have hκH : κ.IsHermitian := hkH.reindex e
  have hκI : κ * κ = κ := by
    unfold κ
    rw [← reindex_mul e (π ⊗ₖ (1 : Op (n - m))) (π ⊗ₖ 1), hkI]
  have hcast :
      padRight h π = castOp (Nat.add_sub_of_le h) κ :=
    rfl
  constructor
  · rw [hcast]
    exact isHermitian_castOp (Nat.add_sub_of_le h) hκH
  · rw [hcast, ← castOp_mul, hκI]

/-- The padded computational-basis projectors sum to the identity. -/
lemma sum_pad_basisProj {m n : Nat} (h : m ≤ n) :
    ∑ i : Qubit m, padRight h (basisProj m i) = 1 := by
  let e := prodIndexEquiv m (n - m)
  have hsum :
      ∑ i : Qubit m, reindex e e (basisProj m i ⊗ₖ (1 : Op (n - m))) =
        reindex e e ((∑ i : Qubit m, basisProj m i) ⊗ₖ (1 : Op (n - m))) := by
    ext a b
    simp [Finset.sum_mul]
  have hpad :
      ∀ i, padRight h (basisProj m i) =
        castOp (Nat.add_sub_of_le h) (reindex e e (basisProj m i ⊗ₖ 1)) :=
    fun _ => rfl
  simp_rw [hpad]
  rw [castOp_sum, hsum, sum_basisProj]
  have honeK : ((1 : Op m) ⊗ₖ (1 : Op (n - m))) = 1 := one_kronecker_one
  rw [honeK]
  have hone :
      reindex e e (1 : Matrix (Qubit m × Qubit (n - m)) (Qubit m × Qubit (n - m)) ℂ) =
        1 := by
    simp [reindex_apply]
  rw [hone, castOp_one]

/-- Born weights of a computational-basis measurement sum to one. -/
lemma sum_bornProb {m n : Nat} (h : m ≤ n) {ρ : Op n} (hρ : IsDensity ρ) :
    ∑ i : Qubit m, bornProb (padRight h (basisProj m i)) ρ = 1 := by
  have hproj : ∀ i, (padRight h (basisProj m i)).IsHermitian ∧
      padRight h (basisProj m i) * padRight h (basisProj m i) =
        padRight h (basisProj m i) :=
    fun i => pad_basisProj_hermitian_idem h i
  have hre : ∀ i, bornProb (padRight h (basisProj m i)) ρ =
      ((padRight h (basisProj m i) * ρ).trace).re :=
    fun i => bornProb_eq_trace_re (hproj i).1 (hproj i).2
  have hsumtr :
      ∑ i : Qubit m, (padRight h (basisProj m i) * ρ).trace =
        ((∑ i : Qubit m, padRight h (basisProj m i)) * ρ).trace := by
    simp [Matrix.sum_mul, trace_sum]
  have hreal : ∀ i, (((padRight h (basisProj m i) * ρ).trace).re : ℂ) =
      (padRight h (basisProj m i) * ρ).trace := by
    intro i
    have hstar : star ((padRight h (basisProj m i) * ρ).trace) =
        (padRight h (basisProj m i) * ρ).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, hρ.1.eq, (hproj i).1.eq, trace_mul_comm]
    exact Complex.conj_eq_iff_re.mp (by simpa [Complex.star_def] using hstar)
  have hsumc :
      ∑ i : Qubit m, (padRight h (basisProj m i) * ρ).trace = (1 : ℂ) := by
    rw [hsumtr, sum_pad_basisProj, one_mul, hρ.2.2]
  have hsumr :
      ∑ i : Qubit m, ((padRight h (basisProj m i) * ρ).trace).re = 1 := by
    have hreSum := congrArg Complex.re hsumc
    have hreSum' : (∑ i : Qubit m, (padRight h (basisProj m i) * ρ).trace).re = 1 := by
      simpa using hreSum
    rw [Complex.re_sum] at hreSum'
    exact hreSum'
  simpa [hre] using hsumr

end LambdaRhoCirc
