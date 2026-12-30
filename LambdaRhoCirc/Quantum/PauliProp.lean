module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import LambdaRhoCirc.Quantum.PauliLemmas

/-!
# Proposition 3.1

The combined decomposition used by the `let` rule of Table 4. This module
proves Proposition 3.1: every component is a single-qubit density matrix,
a Hermitian matrix is reconstructed from the decomposition, and the
coefficients of a density matrix sum to one.
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder ComplexConjugate BigOperators

namespace LambdaRhoCirc

/-- The matrix reconstructed from one combined-decomposition summand.
The factors are tensored in list order, matching `kronFun`. -/
noncomputable def combinedMatrix (n : Nat) (factors : List (Op 1)) : Op n :=
  if h : factors.length = n then
    kronFun n fun i => factors[i.1]'(by simp [h])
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
  obtain ⟨s, _hs, ls, _hls, rfl⟩ := hp
  simp [combinedFactors]

/-- Every entry of a factor list is a density matrix when the list comes from
Pauli eigenprojectors. -/
lemma combinedFactors_density {n : Nat} (s : Fin n → Pauli) (ls : Fin n → Fin 2)
    {σ : Op 1} (hσ : σ ∈ combinedFactors n s ls) : IsDensity σ := by
  simp only [combinedFactors, List.mem_ofFn] at hσ
  obtain ⟨k, rfl⟩ := hσ
  exact isDensity_pauliProj (s k) (ls k)

/-- Every component of the combined decomposition is a single-qubit density matrix. -/
lemma combinedDecomposition_factors_density {n : Nat} {ρ : Op n}
    {p : ℝ × List (Op 1)} (hp : p ∈ combinedDecomposition n ρ) :
    ∀ σ ∈ p.2, IsDensity σ := by
  simp only [combinedDecomposition, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨s, _hs, ls, _hls, rfl⟩ := hp
  intro σ hσ
  exact combinedFactors_density s ls hσ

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

/-- Reading a cast operator is reading the original matrix at the cast index. -/
lemma castOp_apply {n m : Nat} (h : n = m) (A : Op n) (i j : Qubit m) :
    castOp h A i j =
      A (i.cast (congrArg (fun k => 2 ^ k) h.symm))
        (j.cast (congrArg (fun k => 2 ^ k) h.symm)) := by
  subst h
  rfl

/-- The leading qubit of an `(n+1)`-qubit index, in the high bits. -/
theorem succPow (n : Nat) : 2 ^ (n + 1) = 2 ^ (1 + n) :=
  congrArg (fun k => 2 ^ k) (Nat.add_comm n 1)

/-- Split an `(n+1)`-qubit basis index into the leading qubit and the rest. -/
def succIndexEquiv (n : Nat) : Qubit (n + 1) ≃ Fin 2 × Qubit n where
  toFun i := (prodIndexEquiv 1 n).symm (i.cast (succPow n))
  invFun p := ((prodIndexEquiv 1 n) p).cast (succPow n).symm
  left_inv i := by
    simp [Fin.cast_cast]
  right_inv p := by
    simp [Fin.cast_cast]

lemma succIndex_symm_apply (n : Nat) (p : Fin 2 × Qubit n) :
    succIndexEquiv n ((succIndexEquiv n).symm p) = p :=
  (succIndexEquiv n).apply_symm_apply p

lemma succIndex_apply_symm (n : Nat) (i : Qubit (n + 1)) :
    (succIndexEquiv n).symm (succIndexEquiv n i) = i :=
  (succIndexEquiv n).symm_apply_apply i

/-- Entries of a Kronecker product, after reindexing to `Fin (2^{n+m})`. -/
lemma kronOp_apply {n m : Nat} (A : Op n) (B : Op m) (i j : Qubit (n + m)) :
    kronOp A B i j =
      A ((prodIndexEquiv n m).symm i).1 ((prodIndexEquiv n m).symm j).1 *
        B ((prodIndexEquiv n m).symm i).2 ((prodIndexEquiv n m).symm j).2 := by
  simp [kronOp, reindex_apply, submatrix_apply]

/-- Casting along `1 + n = n + 1` preserves entries after transporting the index. -/
lemma castSuccOp_apply (n : Nat) (A : Op (1 + n)) (i j : Qubit (n + 1)) :
    castSuccOp n A i j = A (i.cast (succPow n)) (j.cast (succPow n)) := by
  unfold castSuccOp
  rw [castOp_apply]

/-- Entries of a tensored family split off the leading qubit. -/
lemma kronFun_succ_apply (n : Nat) (f : Fin (n + 1) → Op 1) (i j : Qubit (n + 1)) :
    kronFun (n + 1) f i j =
      f 0 (succIndexEquiv n i).1 (succIndexEquiv n j).1 *
        kronFun n (fun k => f k.succ) (succIndexEquiv n i).2
          (succIndexEquiv n j).2 := by
  simp only [kronFun]
  rw [castSuccOp_apply, kronOp_apply]
  simp [succIndexEquiv]

lemma pauliStringOp_succ_apply (n : Nat) (s : Fin (n + 1) → Pauli)
    (i j : Qubit (n + 1)) :
    pauliStringOp (n + 1) s i j =
      pauliMat (s 0) (succIndexEquiv n i).1 (succIndexEquiv n j).1 *
        pauliStringOp n (fun k => s k.succ) (succIndexEquiv n i).2
          (succIndexEquiv n j).2 :=
  kronFun_succ_apply n (fun k => pauliMat (s k)) i j

lemma projStringOp_succ_apply (n : Nat) (s : Fin (n + 1) → Pauli)
    (ls : Fin (n + 1) → Fin 2) (i j : Qubit (n + 1)) :
    projStringOp (n + 1) s ls i j =
      pauliProj (s 0) (ls 0) (succIndexEquiv n i).1 (succIndexEquiv n j).1 *
        projStringOp n (fun k => s k.succ) (fun k => ls k.succ)
          (succIndexEquiv n i).2 (succIndexEquiv n j).2 :=
  kronFun_succ_apply n (fun k => pauliProj (s k) (ls k)) i j

/-- Sum a function of Pauli strings by splitting off the leading label. -/
lemma sum_pauliFun_succ {M : Type*} [AddCommMonoid M] (n : Nat)
    (f : (Fin (n + 1) → Pauli) → M) :
    ∑ s, f s = ∑ P : Pauli, ∑ t : Fin n → Pauli, f (Fin.cons P t) := by
  let e : Pauli × (Fin n → Pauli) ≃ (Fin (n + 1) → Pauli) :=
    Fin.consEquiv fun _ => Pauli
  refine (Fintype.sum_equiv e (fun p => f (Fin.cons p.1 p.2)) f ?_).symm.trans ?_
  · intro p
    rfl
  · exact Fintype.sum_prod_type _

/-- Sum a function of choice vectors by splitting off the leading bit. -/
lemma sum_choiceFun_succ {M : Type*} [AddCommMonoid M] (n : Nat)
    (f : (Fin (n + 1) → Fin 2) → M) :
    ∑ ls, f ls = ∑ l : Fin 2, ∑ ms : Fin n → Fin 2, f (Fin.cons l ms) := by
  let e : Fin 2 × (Fin n → Fin 2) ≃ (Fin (n + 1) → Fin 2) :=
    Fin.consEquiv fun _ => Fin 2
  refine (Fintype.sum_equiv e (fun p => f (Fin.cons p.1 p.2)) f ?_).symm.trans ?_
  · intro p
    rfl
  · exact Fintype.sum_prod_type _

lemma sum_pauli (f : Pauli → ℂ) :
    ∑ P : Pauli, f P = f .I + f .X + f .Y + f .Z := by
  have h : (Finset.univ : Finset Pauli) = {.I, .X, .Y, .Z} := by
    ext P
    cases P <;> simp
  rw [h]
  simp
  abel

lemma sum_fun_fin_zero {M : Type*} [AddCommMonoid M]
    (f : (Fin 0 → Pauli) → M) :
    ∑ s, f s = f fun i => Fin.elim0 i := by
  refine Finset.sum_eq_single (fun i => Fin.elim0 i) ?_ ?_
  · intro s _ hs
    exact (hs (funext fun i => Fin.elim0 i)).elim
  · intro h
    exact (h (Finset.mem_univ _)).elim

lemma sum_choice_fin_zero {M : Type*} [AddCommMonoid M]
    (f : (Fin 0 → Fin 2) → M) :
    ∑ ls, f ls = f fun i => Fin.elim0 i := by
  refine Finset.sum_eq_single (fun i => Fin.elim0 i) ?_ ?_
  · intro s _ hs
    exact (hs (funext fun i => Fin.elim0 i)).elim
  · intro h
    exact (h (Finset.mem_univ _)).elim

lemma qubit_zero_eq (i j : Qubit 0) : i = j := by
  apply Fin.ext
  have hi : i.val < 1 := by
    simp
  have hj : j.val < 1 := by
    simp
  omega

/-- One-qubit completeness of the Pauli basis, entrywise. -/
lemma pauli_complete_one (a b c d : Fin 2) :
    ∑ P : Pauli, pauliMat P a b * pauliMat P c d =
      if a = d ∧ b = c then (2 : ℂ) else 0 := by
  rw [sum_pauli]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [pauliMat] <;> ring

lemma pauliStringOp_zero_apply (s : Fin 0 → Pauli) (i j : Qubit 0) :
    pauliStringOp 0 s i j = 1 := by
  simp [pauliStringOp, kronFun, Matrix.one_apply, qubit_zero_eq i j]

/-- Completeness of the `n`-qubit Pauli strings, entrywise. -/
lemma pauli_complete : ∀ (n : Nat) (a b c d : Qubit n),
    ∑ s : Fin n → Pauli,
        pauliStringOp n s a b * pauliStringOp n s c d =
      if a = d ∧ b = c then ((2 : ℂ) ^ n) else 0
  | 0, a, b, c, d => by
      rw [sum_fun_fin_zero]
      simp [pauliStringOp_zero_apply, qubit_zero_eq a d, qubit_zero_eq b c]
  | n + 1, a, b, c, d => by
      rw [sum_pauliFun_succ]
      simp_rw [pauliStringOp_succ_apply, Fin.cons_zero, Fin.cons_succ]
      have hsplit :
          ∀ P t,
            (pauliMat P (succIndexEquiv n a).1 (succIndexEquiv n b).1 *
                pauliStringOp n t (succIndexEquiv n a).2 (succIndexEquiv n b).2) *
              (pauliMat P (succIndexEquiv n c).1 (succIndexEquiv n d).1 *
                pauliStringOp n t (succIndexEquiv n c).2 (succIndexEquiv n d).2) =
              (pauliMat P (succIndexEquiv n a).1 (succIndexEquiv n b).1 *
                  pauliMat P (succIndexEquiv n c).1 (succIndexEquiv n d).1) *
                (pauliStringOp n t (succIndexEquiv n a).2 (succIndexEquiv n b).2 *
                  pauliStringOp n t (succIndexEquiv n c).2 (succIndexEquiv n d).2) := by
        intro P t
        ring
      simp_rw [hsplit]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [pauli_complete_one, pauli_complete n]
      have ha : a = d ↔
          (succIndexEquiv n a).1 = (succIndexEquiv n d).1 ∧
            (succIndexEquiv n a).2 = (succIndexEquiv n d).2 := by
        constructor
        · intro h; simp [h]
        · intro h
          apply (succIndexEquiv n).injective
          exact Prod.ext h.1 h.2
      have hb : b = c ↔
          (succIndexEquiv n b).1 = (succIndexEquiv n c).1 ∧
            (succIndexEquiv n b).2 = (succIndexEquiv n c).2 := by
        constructor
        · intro h; simp [h]
        · intro h
          apply (succIndexEquiv n).injective
          exact Prod.ext h.1 h.2
      by_cases h1 :
          (succIndexEquiv n a).1 = (succIndexEquiv n d).1 ∧
            (succIndexEquiv n b).1 = (succIndexEquiv n c).1
      · by_cases h2 :
            (succIndexEquiv n a).2 = (succIndexEquiv n d).2 ∧
              (succIndexEquiv n b).2 = (succIndexEquiv n c).2
        · have had : a = d := ha.mpr ⟨h1.1, h2.1⟩
          have hbc : b = c := hb.mpr ⟨h1.2, h2.2⟩
          simp [had, hbc, pow_succ]
          ring
        · have hbc : ¬ (a = d ∧ b = c) := by
            intro h
            exact h2 ⟨(ha.mp h.1).2, (hb.mp h.2).2⟩
          simp [h1, h2, hbc]
      · have hbc : ¬ (a = d ∧ b = c) := by
          intro h
          exact h1 ⟨(ha.mp h.1).1, (hb.mp h.2).1⟩
        simp [h1, hbc]

/-- The trace of a product, expanded entrywise. -/
lemma trace_mul_eq_sum {n : Nat} (P A : Op n) :
    (P * A).trace = ∑ k : Qubit n, ∑ l : Qubit n, P k l * A l k := by
  simp [trace, diag, Matrix.mul_apply]

/-- Pauli expansion of an arbitrary `n`-qubit matrix, Equation (1). -/
lemma pauli_expansion (n : Nat) (A : Op n) :
    A = ∑ s : Fin n → Pauli,
      ((pauliStringOp n s * A).trace / ((2 : ℂ) ^ n)) • pauliStringOp n s := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hpow : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  simp_rw [trace_mul_eq_sum]
  -- ∑_s (∑_k ∑_l P_k_l A_l_k) / 2^n * P_i_j
  have hre :
      ∑ s : Fin n → Pauli,
          ((∑ k : Qubit n, ∑ l : Qubit n,
              pauliStringOp n s k l * A l k) / (2 : ℂ) ^ n) *
            pauliStringOp n s i j =
        ∑ k : Qubit n, ∑ l : Qubit n,
          A l k *
            ((∑ s : Fin n → Pauli,
                pauliStringOp n s k l * pauliStringOp n s i j) /
              (2 : ℂ) ^ n) := by
    simp_rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro l _
    refine Finset.sum_congr rfl ?_
    intro s _
    ring
  rw [hre]
  simp_rw [pauli_complete]
  have hpick :
      ∑ k : Qubit n, ∑ l : Qubit n,
          A l k *
            ((if k = j ∧ l = i then (2 : ℂ) ^ n else 0) / (2 : ℂ) ^ n) =
        A i j := by
    simp_rw [ite_div, zero_div, div_self hpow]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hl
        simp [hl]
      · intro hi
        exact (hi (Finset.mem_univ _)).elim
    · intro k _ hk
      refine Finset.sum_eq_zero ?_
      intro l _
      simp [hk]
    · intro hj
      exact (hj (Finset.mem_univ _)).elim
  exact hpick.symm

lemma castOp_smul {n m : Nat} (h : n = m) (c : ℂ) (A : Op n) :
    castOp h (c • A) = c • castOp h A := by
  subst h
  simp [castOp]

lemma castSuccOp_sum {n : Nat} {ι : Type*} [Fintype ι] (f : ι → Op (1 + n)) :
    castSuccOp n (∑ i, f i) = ∑ i, castSuccOp n (f i) :=
  (castOp_sum (Nat.add_comm 1 n) Finset.univ f).symm

lemma castSuccOp_smul {n : Nat} (c : ℂ) (A : Op (1 + n)) :
    castSuccOp n (c • A) = c • castSuccOp n A :=
  castOp_smul (Nat.add_comm 1 n) c A

lemma kronOp_sum_left {n m : Nat} {ι : Type*} [Fintype ι] (f : ι → Op n) (B : Op m) :
    kronOp (∑ i, f i) B = ∑ i, kronOp (f i) B := by
  ext i j
  simp [kronOp_apply, Matrix.sum_apply, Finset.sum_mul]

lemma kronOp_sum_right {n m : Nat} {ι : Type*} [Fintype ι] (A : Op n) (f : ι → Op m) :
    kronOp A (∑ i, f i) = ∑ i, kronOp A (f i) := by
  ext i j
  simp [kronOp_apply, Matrix.sum_apply, Finset.mul_sum]

lemma kronOp_smul_left {n m : Nat} (c : ℂ) (A : Op n) (B : Op m) :
    kronOp (c • A) B = c • kronOp A B := by
  ext i j
  simp [kronOp_apply, Matrix.smul_apply]
  ring

lemma kronOp_smul_right {n m : Nat} (c : ℂ) (A : Op n) (B : Op m) :
    kronOp A (c • B) = c • kronOp A B := by
  ext i j
  simp [kronOp_apply, Matrix.smul_apply]
  ring

lemma eigProdFun_zero (s : Fin 0 → Pauli) (ls : Fin 0 → Fin 2) :
    eigProdFun 0 s ls = 1 := by
  simp [eigProdFun]

lemma eigProdFun_succ (n : Nat) (s : Fin (n + 1) → Pauli) (l : Fin 2)
    (ms : Fin n → Fin 2) :
    eigProdFun (n + 1) s (Fin.cons l ms) =
      pauliEig (s 0) l * eigProdFun n (fun k => s k.succ) ms := by
  simp [eigProdFun, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

lemma projStringOp_zero (s : Fin 0 → Pauli) (ls : Fin 0 → Fin 2) :
    projStringOp 0 s ls = 1 :=
  rfl

lemma pauliStringOp_zero (s : Fin 0 → Pauli) : pauliStringOp 0 s = 1 :=
  rfl

lemma real_smul_op {n : Nat} (r : ℝ) (A : Op n) : r • A = (r : ℂ) • A := by
  ext i j
  simp [Matrix.smul_apply, Complex.real_smul]

/-- Spectral expansion of an `n`-qubit Pauli string into tensor products of
eigenprojectors, Section 3.2 and the proof of Proposition 3.1. -/
lemma pauliStringOp_eq_spectral : ∀ (n : Nat) (s : Fin n → Pauli),
    pauliStringOp n s =
      ∑ ls : Fin n → Fin 2, (eigProdFun n s ls : ℂ) • projStringOp n s ls
  | 0, s => by
      rw [sum_choice_fin_zero]
      simp [pauliStringOp_zero, projStringOp_zero, eigProdFun_zero]
  | n + 1, s => by
      have hP := pauliMat_eq_spectral (s 0)
      have htail := pauliStringOp_eq_spectral n fun k => s k.succ
      have hlead :
          pauliMat (s 0) =
            ∑ l : Fin 2, (pauliEig (s 0) l : ℂ) • pauliProj (s 0) l := by
        simpa [Fin.sum_univ_two] using hP
      -- Expand the leading Pauli matrix and the tail, then distribute the tensor.
      change
          castSuccOp n
              (kronOp (pauliMat (s 0)) (pauliStringOp n fun k => s k.succ)) =
            ∑ ls : Fin (n + 1) → Fin 2,
              (eigProdFun (n + 1) s ls : ℂ) • projStringOp (n + 1) s ls
      rw [sum_choiceFun_succ (n := n)
        (f := fun ls => (eigProdFun (n + 1) s ls : ℂ) • projStringOp (n + 1) s ls)]
      rw [hlead, htail, kronOp_sum_left, castSuccOp_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [kronOp_smul_left, kronOp_sum_right, castSuccOp_smul, castSuccOp_sum,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun ms _ => ?_
      have heig := eigProdFun_succ n s l ms
      have hproj :
          projStringOp (n + 1) s (Fin.cons l ms) =
            castSuccOp n
              (kronOp (pauliProj (s 0) l)
                (projStringOp n (fun k => s k.succ) ms)) := by
        simp [projStringOp, kronFun, Fin.cons_zero, Fin.cons_succ]
      rw [← castSuccOp_smul, ← kronOp_smul_left, kronOp_smul_right, heig, hproj]
      rw [kronOp_smul_left, smul_smul, castSuccOp_smul, Complex.ofReal_mul, mul_comm]

lemma combinedFactors_length (n : Nat) (s : Fin n → Pauli) (ls : Fin n → Fin 2) :
    (combinedFactors n s ls).length = n := by
  simp [combinedFactors]

lemma combinedMatrix_factors (n : Nat) (s : Fin n → Pauli) (ls : Fin n → Fin 2) :
    combinedMatrix n (combinedFactors n s ls) = projStringOp n s ls := by
  have hlen := combinedFactors_length n s ls
  simp only [combinedMatrix, hlen, ↓reduceDIte, projStringOp]
  congr 1
  funext i
  simp [combinedFactors]

lemma mem_allPauliStrings : ∀ (n : Nat) (s : Fin n → Pauli), s ∈ allPauliStrings n
  | 0, s => by
      simp only [allPauliStrings, List.mem_singleton]
      exact Subsingleton.elim _ _
  | n + 1, s => by
      simp only [allPauliStrings, List.mem_flatMap, List.mem_map]
      refine ⟨s 0, ?_, fun k => s k.succ, mem_allPauliStrings n _, ?_⟩
      · cases s 0 <;> simp [pauliList]
      · funext k
        refine Fin.cases ?_ ?_ k <;> simp

lemma mem_allChoices : ∀ (n : Nat) (ls : Fin n → Fin 2), ls ∈ allChoices n
  | 0, ls => by
      simp only [allChoices, List.mem_singleton]
      exact Subsingleton.elim _ _
  | n + 1, ls => by
      simp only [allChoices, List.mem_flatMap, List.mem_map]
      refine ⟨ls 0, ?_, fun k => ls k.succ, mem_allChoices n _, ?_⟩
      · generalize ls 0 = b
        fin_cases b <;> simp [bitList]
      · funext k
        refine Fin.cases ?_ ?_ k <;> simp

lemma fin_cons_injective {α : Type*} {n : Nat} (a : α) :
    Function.Injective (fun f : Fin n → α => (Fin.cons a f : Fin (n + 1) → α)) := by
  intro f g h
  funext k
  have hk := congrFun h k.succ
  simpa using hk

lemma allPauliStrings_nodup : ∀ (n : Nat), (allPauliStrings n).Nodup
  | 0 => by simp [allPauliStrings]
  | n + 1 => by
      simp only [allPauliStrings]
      refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
      · intro P _
        exact (allPauliStrings_nodup n).map (fin_cons_injective P)
      · have hnd : pauliList.Nodup := by decide
        refine hnd.imp_of_mem ?_
        intro P Q _ _ hPQ s hsP hsQ
        simp only [List.mem_map] at hsP hsQ
        obtain ⟨f, _, rfl⟩ := hsP
        obtain ⟨g, _, hfg⟩ := hsQ
        have h0 := congrFun hfg 0
        simp at h0
        exact hPQ h0.symm

lemma allChoices_nodup : ∀ (n : Nat), (allChoices n).Nodup
  | 0 => by simp [allChoices]
  | n + 1 => by
      simp only [allChoices]
      refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
      · intro l _
        exact (allChoices_nodup n).map (fin_cons_injective l)
      · have hnd : bitList.Nodup := by decide
        refine hnd.imp_of_mem ?_
        intro l1 l2 _ _ hl s hs1 hs2
        simp only [List.mem_map] at hs1 hs2
        obtain ⟨f, _, rfl⟩ := hs1
        obtain ⟨g, _, hfg⟩ := hs2
        have h0 := congrFun hfg 0
        simp at h0
        exact hl h0.symm

lemma sum_allPauliStrings {M : Type*} [AddCommMonoid M]
    (n : Nat) (f : (Fin n → Pauli) → M) :
    ((allPauliStrings n).map f).sum = ∑ s : Fin n → Pauli, f s := by
  rw [← List.sum_toFinset f (allPauliStrings_nodup n)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext s
  simp [mem_allPauliStrings]

lemma sum_allChoices {M : Type*} [AddCommMonoid M]
    (n : Nat) (f : (Fin n → Fin 2) → M) :
    ((allChoices n).map f).sum = ∑ ls : Fin n → Fin 2, f ls := by
  rw [← List.sum_toFinset f (allChoices_nodup n)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext ls
  simp [mem_allChoices]

lemma sum_map_flatMap {α β M : Type*} [AddCommMonoid M]
    (xs : List α) (f : α → List β) (g : β → M) :
    ((xs.flatMap f).map g).sum = (xs.map fun a => ((f a).map g).sum).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- The list reconstruction equals the nested sum over Pauli strings and choices. -/
lemma reconstructed_eq_sum (n : Nat) (ρ : Op n) :
    reconstructed n ρ =
      ∑ s : Fin n → Pauli, ∑ ls : Fin n → Fin 2,
        ((pauliCoeff (pauliStringOp n s) ρ * eigProdFun n s ls : ℝ) : ℂ) •
          projStringOp n s ls := by
  unfold reconstructed combinedDecomposition
  rw [sum_map_flatMap, sum_allPauliStrings]
  refine Finset.sum_congr rfl ?_
  intro s _
  rw [List.map_map, sum_allChoices]
  refine Finset.sum_congr rfl ?_
  intro ls _
  simp [combinedMatrix_factors]
  rw [real_smul_op, Complex.ofReal_mul]

lemma isHermitian_kronOp {n m : Nat} {A : Op n} {B : Op m}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (kronOp A B).IsHermitian := by
  change (kronOp A B)ᴴ = kronOp A B
  simp [kronOp, conjTranspose_kronecker, hA.eq, hB.eq]

lemma isHermitian_kronFun : ∀ (n : Nat) (f : Fin n → Op 1),
    (∀ k, (f k).IsHermitian) → (kronFun n f).IsHermitian
  | 0, _, _ => by
      simp [kronFun]
  | n + 1, f, hf => by
      simp only [kronFun, castSuccOp]
      refine isHermitian_castOp _ ?_
      exact isHermitian_kronOp (hf 0) (isHermitian_kronFun n _ fun k => hf k.succ)

lemma isHermitian_pauliStringOp (n : Nat) (s : Fin n → Pauli) :
    (pauliStringOp n s).IsHermitian :=
  isHermitian_kronFun n _ fun k => isHermitian_pauliMat (s k)

lemma trace_castOp {n m : Nat} (h : n = m) (A : Op n) :
    (castOp h A).trace = A.trace := by
  subst h
  rfl

lemma trace_kronOp {n m : Nat} (A : Op n) (B : Op m) :
    (kronOp A B).trace = A.trace * B.trace := by
  rw [kronOp, trace_reindex, trace_kronecker]

lemma trace_kronFun : ∀ (n : Nat) (f : Fin n → Op 1),
    (∀ k, (f k).trace = 1) → (kronFun n f).trace = 1
  | 0, _, _ => by
      simp [kronFun, trace_one]
  | n + 1, f, hf => by
      simp only [kronFun, castSuccOp]
      rw [trace_castOp, trace_kronOp, hf 0, trace_kronFun n _ fun k => hf k.succ]
      simp

lemma trace_projStringOp (n : Nat) (s : Fin n → Pauli) (ls : Fin n → Fin 2) :
    (projStringOp n s ls).trace = 1 :=
  trace_kronFun n _ fun k => (isDensity_pauliProj (s k) (ls k)).2.2

lemma trace_mul_conj {n : Nat} {A B : Op n}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    conj ((A * B).trace) = (A * B).trace := by
  rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, hA.eq, hB.eq,
    trace_mul_comm]

lemma pauliCoeff_eq_complex {n : Nat} {ρ : Op n} (hρ : ρ.IsHermitian)
    (s : Fin n → Pauli) :
    ((pauliStringOp n s * ρ).trace / (2 : ℂ) ^ n) =
      (pauliCoeff (pauliStringOp n s) ρ : ℂ) := by
  have hre :
      (((pauliStringOp n s * ρ).trace.re : ℝ) : ℂ) =
        (pauliStringOp n s * ρ).trace :=
    Complex.conj_eq_iff_re.mp
      (trace_mul_conj (isHermitian_pauliStringOp n s) hρ)
  have hpow : (((2 : ℝ) ^ n : ℝ) : ℂ) = (2 : ℂ) ^ n := by
    norm_cast
  rw [pauliCoeff, ← hre, ← hpow]
  norm_cast

/-- Proposition 3.1, reconstruction. A Hermitian matrix is recovered from its
combined Pauli decomposition. Density matrices are the case used by `let`. -/
theorem reconstructed_eq (n : Nat) {ρ : Op n} (hρ : ρ.IsHermitian) :
    reconstructed n ρ = ρ := by
  rw [reconstructed_eq_sum]
  have hgroup :
      ∑ s : Fin n → Pauli, ∑ ls : Fin n → Fin 2,
          ((pauliCoeff (pauliStringOp n s) ρ * eigProdFun n s ls : ℝ) : ℂ) •
            projStringOp n s ls =
        ∑ s : Fin n → Pauli,
          (pauliCoeff (pauliStringOp n s) ρ : ℂ) •
            ∑ ls : Fin n → Fin 2,
              (eigProdFun n s ls : ℂ) • projStringOp n s ls := by
    refine Finset.sum_congr rfl ?_
    intro s _
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl ?_
    intro ls _
    simp [mul_smul, Complex.ofReal_mul]
  rw [hgroup]
  simp_rw [← pauliStringOp_eq_spectral, ← pauliCoeff_eq_complex hρ]
  exact (pauli_expansion n ρ).symm

lemma combinedMatrix_trace_of_mem {n : Nat} {ρ : Op n}
    {p : ℝ × List (Op 1)} (hp : p ∈ combinedDecomposition n ρ) :
    (combinedMatrix n p.2).trace = 1 := by
  simp only [combinedDecomposition, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨s, _hs, ls, _hls, rfl⟩ := hp
  rw [combinedMatrix_factors, trace_projStringOp]

/-- The coefficients of the combined decomposition sum to the trace. -/
lemma combinedDecomposition_coeff_sum_trace (n : Nat) {ρ : Op n}
    (hρ : ρ.IsHermitian) :
    ((combinedDecomposition n ρ).map Prod.fst).sum = ρ.trace.re := by
  have htr :
      (reconstructed n ρ).trace =
        (((combinedDecomposition n ρ).map Prod.fst).sum : ℂ) := by
    unfold reconstructed
    -- trace of a list sum of real multiples
    have :
        ∀ xs : List (ℝ × List (Op 1)),
          (∀ p ∈ xs, (combinedMatrix n p.2).trace = 1) →
            (((xs.map fun p => (p.1 : ℂ) • combinedMatrix n p.2).sum).trace) =
              ((xs.map Prod.fst).sum : ℂ) := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons p ps ih =>
          have hp : (combinedMatrix n p.2).trace = 1 := hxs p (by simp)
          have hps : ∀ q ∈ ps, (combinedMatrix n q.2).trace = 1 :=
            fun q hq => hxs q (by simp [hq])
          simp only [List.map_cons, List.sum_cons, trace_add, trace_smul, hp,
            smul_eq_mul, mul_one]
          rw [ih hps]
          simp
    exact this _ fun p hp => combinedMatrix_trace_of_mem hp
  have htrace : conj ρ.trace = ρ.trace := by
    rw [← Complex.star_def, ← trace_conjTranspose, hρ.eq]
  have hre : ρ.trace = (ρ.trace.re : ℂ) :=
    (Complex.conj_eq_iff_re.mp htrace).symm
  have hρtr : (reconstructed n ρ).trace = ρ.trace := by
    rw [reconstructed_eq n hρ]
  rw [htr, hre] at hρtr
  exact Complex.ofReal_inj.mp hρtr

/-- Proposition 3.1, coefficient sum. The combined coefficients of a density
matrix sum to one. -/
theorem combinedDecomposition_coeff_sum (n : Nat) {ρ : Op n} (hρ : IsDensity ρ) :
    ((combinedDecomposition n ρ).map Prod.fst).sum = 1 := by
  rw [combinedDecomposition_coeff_sum_trace n hρ.1, hρ.2.2]
  simp

end LambdaRhoCirc
