module

public import LambdaRhoCirc.Examples.Correctness

/-!
# Entry computations for the teleportation circuit

Explicit entries of Kronecker products, padded gates and partial traces,
used to evaluate the teleportation example on concrete inputs without
expanding large matrix products by brute force.
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexConjugate

namespace LambdaRhoCirc.Examples

set_option maxHeartbeats 2000000

lemma sum_qubit_one' (g : Qubit 1 → ℂ) : ∑ x, g x = g 0 + g 1 := by
  rw [show (Finset.univ : Finset (Qubit 1)) = {0, 1} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]

lemma sum_qubit_two (g : Qubit 2 → ℂ) : ∑ x, g x = g 0 + g 1 + g 2 + g 3 := by
  rw [show (Finset.univ : Finset (Qubit 2)) = {0, 1, 2, 3} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

lemma sum_qubit_three (g : Qubit 3 → ℂ) :
    ∑ x, g x = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 := by
  rw [show (Finset.univ : Finset (Qubit 3)) = {0, 1, 2, 3, 4, 5, 6, 7} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

/-- The two components of a product index. -/
lemma prod_symm_val (n m : Nat) (k : Qubit (n + m)) :
    ((prodIndexEquiv n m).symm k).1.val = k.val / 2 ^ m ∧
      ((prodIndexEquiv n m).symm k).2.val = k.val % 2 ^ m :=
  ⟨rfl, rfl⟩

lemma kronOp_entry {n m : Nat} (A : Op n) (B : Op m) (i j : Qubit (n + m)) :
    kronOp A B i j =
      A ⟨i.val / 2 ^ m, ((prod_symm_val n m i).1) ▸ ((prodIndexEquiv n m).symm i).1.isLt⟩
        ⟨j.val / 2 ^ m, ((prod_symm_val n m j).1) ▸ ((prodIndexEquiv n m).symm j).1.isLt⟩ *
      B ⟨i.val % 2 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
        ⟨j.val % 2 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
  rw [kronOp_apply]
  congr 2


lemma padRight_entry {m n : Nat} (h : m ≤ n) (U : Op m) (i j : Qubit n) :
    padRight h U i j =
      kronOp U (idOp (n - m)) (i.cast (by rw [Nat.add_sub_of_le h]))
        (j.cast (by rw [Nat.add_sub_of_le h])) := by
  unfold padRight
  rw [castOp_apply]

/-- Alice's state on `|0⟩⟨0|`, entry by entry. -/
noncomputable def aliceKet0 : Op 3 :=
  Matrix.of fun i j =>
    if (i.val = 0 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 7) ∧
        (j.val = 0 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 7) then (1 / 4 : ℂ) else 0

/-- The input tensored with the Bell state, for `|0⟩⟨0|`. -/
noncomputable def inputBell0 : Op 3 := kronOp ket0 bell00

lemma inputBell0_entry (i j : Qubit 3) :
    inputBell0 i j =
      if i.val = 0 ∧ j.val = 0 then (1 / 2 : ℂ)
      else if i.val = 0 ∧ j.val = 3 then (1 / 2 : ℂ)
      else if i.val = 3 ∧ j.val = 0 then (1 / 2 : ℂ)
      else if i.val = 3 ∧ j.val = 3 then (1 / 2 : ℂ)
      else 0 := by
  unfold inputBell0
  rw [kronOp_entry]
  fin_cases i <;> fin_cases j <;> simp [ket0, bell00]


/-- CNOT padded on the third qubit, as a function on basis indices. -/
def cnotPadIdx (k : Nat) : Nat :=
  if k < 4 then k else if (k / 2) % 2 = 0 then k + 2 else k - 2

lemma cnot_pad_entry (i j : Qubit 3) :
    padRight two_le_three cnot i j = if i.val = cnotPadIdx j.val then 1 else 0 := by
  rw [padRight_entry, kronOp_entry]
  fin_cases i <;> fin_cases j <;>
    simp [cnot, permOp, cnotIdx, cnotPadIdx, idOp, Fin.ext_iff, Fin.cast, Matrix.one_apply]

/-- State after the CNOT, for input `|0⟩⟨0|`. -/
noncomputable def afterCnot0 : Op 3 :=
  Matrix.of fun i j => inputBell0 ⟨cnotPadIdx i.val % 8, Nat.mod_lt _ (by decide)⟩
    ⟨cnotPadIdx j.val % 8, Nat.mod_lt _ (by decide)⟩

lemma cnotPadIdx_invol : ∀ k < 8, cnotPadIdx (cnotPadIdx k) = k := by decide

lemma cnotPadIdx_lt : ∀ k < 8, cnotPadIdx k < 8 := by decide

lemma sum_ite_cnot (i : Qubit 3) (g : Qubit 3 → ℂ) :
    ∑ x, (if i.val = cnotPadIdx x.val then g x else 0) =
      g ⟨cnotPadIdx i.val, by have := i.isLt; exact cnotPadIdx_lt _ this⟩ := by
  have hiff : ∀ x : Qubit 3, (i.val = cnotPadIdx x.val) ↔
      x = ⟨cnotPadIdx i.val, by have := i.isLt; exact cnotPadIdx_lt _ this⟩ := by
    intro x
    have hx := x.isLt
    constructor
    · intro h
      apply Fin.ext
      have := cnotPadIdx_invol x.val hx
      simp only
      rw [h, this]
    · intro h
      subst h
      simp only
      rw [cnotPadIdx_invol i.val i.isLt]
  simp_rw [hiff]
  simp

lemma evolve_cnot_entry (ρ : Op 3) (i j : Qubit 3) :
    evolve (padRight two_le_three cnot) ρ i j =
      ρ ⟨cnotPadIdx i.val % 8, Nat.mod_lt _ (by decide)⟩
        ⟨cnotPadIdx j.val % 8, Nat.mod_lt _ (by decide)⟩ := by
  unfold evolve
  simp only [Matrix.mul_apply]
  have hstar : ∀ x y : Qubit 3,
      star (padRight two_le_three cnot x y) = padRight two_le_three cnot y x := by
    intro x y
    rw [cnot_pad_entry, cnot_pad_entry]
    have hiff : (x.val = cnotPadIdx y.val) ↔ (y.val = cnotPadIdx x.val) := by
      have hx := x.isLt
      have hy := y.isLt
      constructor
      · intro h; rw [h, cnotPadIdx_invol _ hy]
      · intro h; rw [h, cnotPadIdx_invol _ hx]
    by_cases h : y.val = cnotPadIdx x.val
    · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]; simp
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mp h'))]; simp
  simp_rw [conjTranspose_apply, hstar, cnot_pad_entry]
  -- inner sum over the middle index
  have inner : ∀ x : Qubit 3,
      (∑ y, (if i.val = cnotPadIdx y.val then (1 : ℂ) else 0) * ρ y x) =
        ρ ⟨cnotPadIdx i.val, by have := i.isLt; exact cnotPadIdx_lt _ this⟩ x := by
    intro x
    have : ∀ y, (if i.val = cnotPadIdx y.val then (1 : ℂ) else 0) * ρ y x =
        if i.val = cnotPadIdx y.val then ρ y x else 0 := by
      intro y; split_ifs <;> simp
    simp_rw [this]
    exact sum_ite_cnot i _
  simp_rw [inner]
  have outer : ∀ x : Qubit 3,
      ρ ⟨cnotPadIdx i.val, by have := i.isLt; exact cnotPadIdx_lt _ this⟩ x *
        (if x.val = cnotPadIdx j.val then (1 : ℂ) else 0) =
      if j.val = cnotPadIdx x.val then
        ρ ⟨cnotPadIdx i.val, by have := i.isLt; exact cnotPadIdx_lt _ this⟩ x else 0 := by
    intro x
    have hiff : (x.val = cnotPadIdx j.val) ↔ (j.val = cnotPadIdx x.val) := by
      have hx := x.isLt
      have hj := j.isLt
      constructor
      · intro h; rw [h, cnotPadIdx_invol _ hj]
      · intro h; rw [h, cnotPadIdx_invol _ hx]
    by_cases h : j.val = cnotPadIdx x.val
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]; simp
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]; simp
  simp_rw [outer]
  rw [sum_ite_cnot j]
  congr 1 <;> apply Fin.ext <;> simp [Nat.mod_eq_of_lt (cnotPadIdx_lt _ (Fin.isLt _))]

lemma afterCnot0_eq : evolve (padRight two_le_three cnot) inputBell0 = afterCnot0 := by
  ext i j
  rw [evolve_cnot_entry]
  rfl


/-- Entry of the padded Hadamard on three qubits. -/
lemma hadamard_pad_entry (i j : Qubit 3) :
    padRight one_le_three Examples.hadamard i j =
      (if i.val % 4 = j.val % 4 then (1 : ℂ) else 0) *
        (if i.val / 4 = 1 ∧ j.val / 4 = 1 then -invSqrt2 else invSqrt2) := by
  rw [padRight_entry, kronOp_entry]
  simp only [idOp, Matrix.one_apply, Examples.hadamard, Matrix.of_apply, Fin.ext_iff]
  fin_cases i <;> fin_cases j <;> norm_num


lemma star_hadamard_pad (i j : Qubit 3) :
    star (padRight one_le_three Examples.hadamard i j) =
      padRight one_le_three Examples.hadamard i j := by
  rw [hadamard_pad_entry]
  split_ifs <;> simp [star_invSqrt2]

/-- The four indices that share the last two bits with `k`, in order of the first bit. -/
def lowIdx (k : Nat) (b : Nat) : Nat := 4 * b + k % 4

lemma evolve_hadamard_entry (ρ : Op 3) (i j : Qubit 3) :
    evolve (padRight one_le_three Examples.hadamard) ρ i j =
      ∑ x : Qubit 3, ∑ y : Qubit 3,
        padRight one_le_three Examples.hadamard i x * ρ x y *
          padRight one_le_three Examples.hadamard y j := by
  unfold evolve
  simp only [Matrix.mul_apply]
  simp_rw [conjTranspose_apply, star_hadamard_pad]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [hadamard_pad_entry j y, hadamard_pad_entry y j]
  have hm : (j.val % 4 = y.val % 4) ↔ (y.val % 4 = j.val % 4) := eq_comm
  have hd : (j.val / 4 = 1 ∧ y.val / 4 = 1) ↔ (y.val / 4 = 1 ∧ j.val / 4 = 1) := and_comm
  simp only [hm, hd]


lemma afterCnot0_entry (i j : Qubit 3) :
    afterCnot0 i j =
      if (i.val = 0 ∧ j.val = 0) ∨ (i.val = 0 ∧ j.val = 3) ∨
          (i.val = 3 ∧ j.val = 0) ∨ (i.val = 3 ∧ j.val = 3) then (1 / 2 : ℂ) else 0 := by
  simp only [afterCnot0, Matrix.of_apply]
  rw [inputBell0_entry]
  fin_cases i <;> fin_cases j <;> simp [cnotPadIdx]

/-- Sign of the Hadamard entry between first bits `a` and `b`. -/
noncomputable def hSign (a b : Nat) : ℂ :=
  if a = 1 ∧ b = 1 then -invSqrt2 else invSqrt2

lemma evolve_hadamard_expand (ρ : Op 3) (i j : Qubit 3) :
    evolve (padRight one_le_three Examples.hadamard) ρ i j =
      ∑ x : Qubit 3, ∑ y : Qubit 3,
        ((if i.val % 4 = x.val % 4 then (1 : ℂ) else 0) * hSign (i.val / 4) (x.val / 4)) *
          ρ x y *
        ((if y.val % 4 = j.val % 4 then (1 : ℂ) else 0) * hSign (y.val / 4) (j.val / 4)) := by
  rw [evolve_hadamard_entry]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [hadamard_pad_entry i x, hadamard_pad_entry y j]
  simp [hSign]


lemma aliceKet0_eq : aliceState ket0 = aliceKet0 := by
  unfold aliceState
  rw [show kronOp ket0 bell00 = inputBell0 from rfl, afterCnot0_eq]
  ext i j
  rw [evolve_hadamard_expand]
  simp_rw [sum_qubit_three]
  simp only [afterCnot0_entry]
  fin_cases i <;> fin_cases j <;>
    simp [aliceKet0, hSign] <;> ring_nf <;>
    linear_combination (1 / 2) * invSqrt2_mul_self


lemma padProj_two_three_entry (k : Fin (2 ^ 2)) (i j : Qubit 3) :
    padProj 2 3 k i j = if i = j ∧ i.val / 2 = k.val then 1 else 0 := by
  unfold padProj
  rw [dite_eq_left (by decide : 2 ≤ 3), padRight_entry, kronOp_entry]
  simp only [basisProj, idOp, Matrix.diagonal_apply, Matrix.one_apply, Fin.ext_iff]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp


lemma padProj_conjTranspose (k : Fin (2 ^ 2)) :
    (padProj 2 3 k).conjTranspose = padProj 2 3 k := by
  ext i j
  rw [Matrix.conjTranspose_apply, padProj_two_three_entry, padProj_two_three_entry]
  by_cases h : i = j
  · subst h; simp
  · rw [ite_eq_right (by simp [Ne.symm h]), ite_eq_right (by simp [h])]
    simp

lemma padProj_mul_self (k : Fin (2 ^ 2)) : padProj 2 3 k * padProj 2 3 k = padProj 2 3 k := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [padProj_two_three_entry]
  simp_rw [sum_qubit_three]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [Fin.ext_iff]

lemma padProj_mul_apply (k : Fin (2 ^ 2)) (ρ : Op 3) (i j : Qubit 3) :
    (padProj 2 3 k * ρ) i j = if i.val / 2 = k.val then ρ i j else 0 := by
  rw [Matrix.mul_apply]
  simp only [padProj_two_three_entry]
  rw [Finset.sum_eq_single i]
  · by_cases h : i.val / 2 = k.val
    · simp [h]
    · simp [h]
  · intro b _ hb
    rw [ite_eq_right (by simp [Ne.symm hb])]
    simp
  · simp

lemma bornProb_padProj (k : Fin (2 ^ 2)) (ρ : Op 3) :
    bornProb (padProj 2 3 k) ρ = (∑ i : Qubit 3, if i.val / 2 = k.val then ρ i i else 0).re := by
  unfold bornProb
  rw [padProj_conjTranspose, padProj_mul_self]
  congr 2
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  exact Finset.sum_congr rfl fun i _ => padProj_mul_apply k ρ i i

lemma proj_conj_apply (k : Fin (2 ^ 2)) (ρ : Op 3) (i j : Qubit 3) :
    (padProj 2 3 k * ρ * padProj 2 3 k) i j =
      if i.val / 2 = k.val ∧ j.val / 2 = k.val then ρ i j else 0 := by
  rw [Matrix.mul_apply]
  simp only [padProj_mul_apply, padProj_two_three_entry]
  rw [Finset.sum_eq_single j]
  · by_cases hi : i.val / 2 = k.val <;> by_cases hj : j.val / 2 = k.val <;> simp [hi, hj]
  · intro b _ hb
    simp [hb]
  · simp


lemma aliceKet0_entry (i j : Qubit 3) :
    aliceKet0 i j =
      if (i.val = 0 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 7) ∧
        (j.val = 0 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 7) then (1 / 4 : ℂ) else 0 := rfl

lemma bornProb_aliceKet0 (k : Fin (2 ^ 2)) : bornProb (padProj 2 3 k) aliceKet0 = 1 / 4 := by
  rw [bornProb_padProj]
  simp_rw [sum_qubit_three, aliceKet0_entry]
  fin_cases k <;> simp

/-- The projected state for Alice's state on the input ket0. -/
noncomputable def projAlice0 (k : Nat) : Op 3 :=
  Matrix.of fun i j =>
    if i.val / 2 = k ∧ j.val / 2 = k ∧
      (i.val = 0 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 7) ∧
      (j.val = 0 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 7) then (1 / 4 : ℂ) else 0

lemma proj_aliceKet0 (k : Fin (2 ^ 2)) :
    padProj 2 3 k * aliceKet0 * padProj 2 3 k = projAlice0 k.val := by
  ext i j
  rw [proj_conj_apply, aliceKet0_entry]
  simp only [projAlice0, Matrix.of_apply]
  by_cases h : i.val / 2 = k.val ∧ j.val / 2 = k.val
  · rw [ite_eq_left h]
    by_cases h2 : (i.val = 0 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 7) ∧
        (j.val = 0 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 7)
    · rw [ite_eq_left h2, ite_eq_left ⟨h.1, h.2, h2⟩]
    · rw [ite_eq_right h2, ite_eq_right (fun e => h2 e.2.2)]
  · rw [ite_eq_right h, ite_eq_right (fun e => h ⟨e.1, e.2.1⟩)]

lemma postMeas_aliceKet0 (k : Fin (2 ^ 2)) :
    postMeas (padProj 2 3 k) aliceKet0 = (4 : ℂ) • projAlice0 k.val := by
  unfold postMeas
  rw [bornProb_aliceKet0]
  norm_num
  rw [padProj_conjTranspose, proj_aliceKet0]




lemma succ_symm_val (n : Nat) (a : Fin 2) (i : Qubit n) :
    ((succIndexEquiv n).symm (a, i)).val = a.val * 2 ^ n + i.val := by
  simp [succIndexEquiv, prodIndexEquiv]

lemma traceTwo_apply (ρ : Op 3) (i j : Qubit 1) :
    traceTwo ρ i j =
      ∑ a : Fin 2, ∑ b : Fin 2,
        ρ ((succIndexEquiv 2).symm (a, (succIndexEquiv 1).symm (b, i)))
          ((succIndexEquiv 2).symm (a, (succIndexEquiv 1).symm (b, j))) := by
  unfold traceTwo
  simp only [partialTrace1_apply]
  rw [Finset.sum_comm]

lemma idx3 (a b : Fin 2) (x : Qubit 1) (v : Nat)
    (h : a.val * 4 + b.val * 2 + x.val = v) (hv : v < 8) :
    (succIndexEquiv 2).symm (a, (succIndexEquiv 1).symm (b, x)) = ⟨v, hv⟩ := by
  apply Fin.ext
  rw [succ_symm_val, succ_symm_val]
  simp
  omega

lemma sum_fin_two' (g : Fin 2 → ℂ) : ∑ x, g x = g 0 + g 1 := by
  rw [Fin.sum_univ_two]


lemma traceTwo_smul' (c : ℂ) (ρ : Op 3) : traceTwo (c • ρ) = c • traceTwo ρ := traceTwo_smul c ρ

lemma projAlice0_entry (k : Nat) (i j : Qubit 3) :
    projAlice0 k i j =
      if i.val / 2 = k ∧ j.val / 2 = k ∧
        (i.val = 0 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 7) ∧
        (j.val = 0 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 7) then (1 / 4 : ℂ) else 0 := rfl

lemma trace_projAlice0_zero : traceTwo (projAlice0 0) = (1 / 4 : ℂ) • ket0 := by
  ext i j
  rw [traceTwo_apply]
  simp only [sum_fin_two', projAlice0_entry, Matrix.smul_apply, smul_eq_mul, ket0, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    simp [idx3 0 0 0 0 (by decide) (by decide), idx3 0 0 1 1 (by decide) (by decide),
      idx3 0 1 0 2 (by decide) (by decide), idx3 0 1 1 3 (by decide) (by decide),
      idx3 1 0 0 4 (by decide) (by decide), idx3 1 0 1 5 (by decide) (by decide),
      idx3 1 1 0 6 (by decide) (by decide), idx3 1 1 1 7 (by decide) (by decide)]


lemma trace_projAlice0_one : traceTwo (projAlice0 1) = (1 / 4 : ℂ) • ket1 := by
  ext i j
  rw [traceTwo_apply]
  simp only [sum_fin_two', projAlice0_entry, Matrix.smul_apply, smul_eq_mul, ket1, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    simp [idx3 0 0 0 0 (by decide) (by decide), idx3 0 0 1 1 (by decide) (by decide),
      idx3 0 1 0 2 (by decide) (by decide), idx3 0 1 1 3 (by decide) (by decide),
      idx3 1 0 0 4 (by decide) (by decide), idx3 1 0 1 5 (by decide) (by decide),
      idx3 1 1 0 6 (by decide) (by decide), idx3 1 1 1 7 (by decide) (by decide)]

lemma trace_projAlice0_two : traceTwo (projAlice0 2) = (1 / 4 : ℂ) • ket0 := by
  ext i j
  rw [traceTwo_apply]
  simp only [sum_fin_two', projAlice0_entry, Matrix.smul_apply, smul_eq_mul, ket0, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    simp [idx3 0 0 0 0 (by decide) (by decide), idx3 0 0 1 1 (by decide) (by decide),
      idx3 0 1 0 2 (by decide) (by decide), idx3 0 1 1 3 (by decide) (by decide),
      idx3 1 0 0 4 (by decide) (by decide), idx3 1 0 1 5 (by decide) (by decide),
      idx3 1 1 0 6 (by decide) (by decide), idx3 1 1 1 7 (by decide) (by decide)]

lemma trace_projAlice0_three : traceTwo (projAlice0 3) = (1 / 4 : ℂ) • ket1 := by
  ext i j
  rw [traceTwo_apply]
  simp only [sum_fin_two', projAlice0_entry, Matrix.smul_apply, smul_eq_mul, ket1, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    simp [idx3 0 0 0 0 (by decide) (by decide), idx3 0 0 1 1 (by decide) (by decide),
      idx3 0 1 0 2 (by decide) (by decide), idx3 0 1 1 3 (by decide) (by decide),
      idx3 1 0 0 4 (by decide) (by decide), idx3 1 0 1 5 (by decide) (by decide),
      idx3 1 1 0 6 (by decide) (by decide), idx3 1 1 1 7 (by decide) (by decide)]


lemma projAlice0_hermitian (k : Nat) : (projAlice0 k).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp only [projAlice0_entry, star_ite, star_zero]
  have : (star (1 / 4 : ℂ)) = 1 / 4 := by norm_num
  rw [this]
  congr 1
  simp only [eq_iff_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h2, h1, h4, h3⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h2, h1, h4, h3⟩

lemma postMeas_aliceKet0_hermitian (k : Fin (2 ^ 2)) :
    (postMeas (padProj 2 3 k) aliceKet0).IsHermitian := by
  rw [postMeas_aliceKet0]
  exact (projAlice0_hermitian _).smul (by simp [IsSelfAdjoint])

lemma hermitian_postMeas_ket0 :
    ∀ i : Fin (2 ^ 2), (postMeas (padProj 2 3 i) (aliceState ket0)).IsHermitian := by
  intro i
  rw [aliceKet0_eq]
  exact postMeas_aliceKet0_hermitian i

lemma trace_postMeas_ket0_zero :
    traceTwo (postMeas (padProj 2 3 ⟨0, by decide⟩) (aliceState ket0)) = ket0 := by
  rw [aliceKet0_eq, postMeas_aliceKet0, traceTwo_smul, trace_projAlice0_zero, smul_smul]
  norm_num

lemma trace_postMeas_ket0_one :
    traceTwo (postMeas (padProj 2 3 ⟨1, by decide⟩) (aliceState ket0)) = ket1 := by
  rw [aliceKet0_eq, postMeas_aliceKet0, traceTwo_smul, trace_projAlice0_one, smul_smul]
  norm_num

lemma trace_postMeas_ket0_two :
    traceTwo (postMeas (padProj 2 3 ⟨2, by decide⟩) (aliceState ket0)) = ket0 := by
  rw [aliceKet0_eq, postMeas_aliceKet0, traceTwo_smul, trace_projAlice0_two, smul_smul]
  norm_num

lemma trace_postMeas_ket0_three :
    traceTwo (postMeas (padProj 2 3 ⟨3, by decide⟩) (aliceState ket0)) = ket1 := by
  rw [aliceKet0_eq, postMeas_aliceKet0, traceTwo_smul, trace_projAlice0_three, smul_smul]
  norm_num


lemma pauliX_conjTranspose : pauliX.conjTranspose = pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliMat, Matrix.conjTranspose_apply]

lemma pauliZ_conjTranspose : pauliZ.conjTranspose = pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, pauliMat, Matrix.conjTranspose_apply]

lemma evolve_one_ket0 : evolve (branchOp none none) ket0 = ket0 := by
  simp [evolve, branchOp]

lemma evolve_X_ket1 : evolve (branchOp none (some pauliX)) ket1 = ket0 := by
  ext i j
  simp only [evolve, branchOp, pauliX_conjTranspose, Matrix.mul_apply, sum_qubit_one']
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliMat, ket0, ket1]

lemma evolve_Z_ket0 : evolve (branchOp none (some pauliZ)) ket0 = ket0 := by
  ext i j
  simp only [evolve, branchOp, pauliZ_conjTranspose, Matrix.mul_apply, sum_qubit_one']
  fin_cases i <;> fin_cases j <;> simp [pauliZ, pauliMat, ket0]

lemma evolve_Z_ket1 : evolve (branchOp none (some pauliZ)) ket1 = ket1 := by
  ext i j
  simp only [evolve, branchOp, pauliZ_conjTranspose, Matrix.mul_apply, sum_qubit_one']
  fin_cases i <;> fin_cases j <;> simp [pauliZ, pauliMat, ket1]

lemma evolve_X_ket0 : evolve (branchOp none (some pauliX)) ket0 = ket1 := by
  ext i j
  simp only [evolve, branchOp, pauliX_conjTranspose, Matrix.mul_apply, sum_qubit_one']
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliMat, ket0, ket1]

lemma branchOp_ZX_conj : (branchOp (some pauliX) (some pauliZ)).conjTranspose = pauliZ * pauliX := by
  simp [branchOp, Matrix.conjTranspose_mul, pauliX_conjTranspose, pauliZ_conjTranspose]

lemma evolve_ZX_ket1 : evolve (branchOp (some pauliX) (some pauliZ)) ket1 = ket0 := by
  ext i j
  unfold evolve
  rw [branchOp_ZX_conj]
  simp only [branchOp, Matrix.mul_apply, sum_qubit_one']
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliZ, pauliMat, ket0, ket1]


/-- The weighted sum of the four Bob branches in the printed order. -/
noncomputable def bobValue (ρ : Op 1) : Op 1 :=
  bornProb (padProj 2 3 ⟨0, by decide⟩) (aliceState ρ) •
      evolve (branchOp none none) (traceTwo (postMeas (padProj 2 3 ⟨0, by decide⟩) (aliceState ρ))) +
  bornProb (padProj 2 3 ⟨1, by decide⟩) (aliceState ρ) •
      evolve (branchOp none (some pauliZ)) (traceTwo (postMeas (padProj 2 3 ⟨1, by decide⟩) (aliceState ρ))) +
  bornProb (padProj 2 3 ⟨2, by decide⟩) (aliceState ρ) •
      evolve (branchOp none (some pauliX)) (traceTwo (postMeas (padProj 2 3 ⟨2, by decide⟩) (aliceState ρ))) +
  bornProb (padProj 2 3 ⟨3, by decide⟩) (aliceState ρ) •
      evolve (branchOp (some pauliX) (some pauliZ))
        (traceTwo (postMeas (padProj 2 3 ⟨3, by decide⟩) (aliceState ρ)))

lemma born_ket0 (k : Fin (2 ^ 2)) : bornProb (padProj 2 3 k) (aliceState ket0) = 1 / 4 := by
  rw [aliceKet0_eq, bornProb_aliceKet0]

theorem bobStdValue_ket0 : bobStdValue ket0 = ket0 := by
  unfold bobStdValue
  rw [born_ket0, born_ket0, born_ket0, born_ket0, trace_postMeas_ket0_zero, trace_postMeas_ket0_one,
    trace_postMeas_ket0_two, trace_postMeas_ket0_three, evolve_one_ket0, evolve_X_ket1, evolve_Z_ket0,
    evolve_ZX_ket1]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
  push_cast
  ring

theorem bobValue_ket0 : bobValue ket0 = (1 / 2 : ℝ) • (ket0 + ket1) := by
  unfold bobValue
  rw [born_ket0, born_ket0, born_ket0, born_ket0, trace_postMeas_ket0_zero, trace_postMeas_ket0_one,
    trace_postMeas_ket0_two, trace_postMeas_ket0_three, evolve_one_ket0, evolve_Z_ket1, evolve_X_ket0,
    evolve_ZX_ket1]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
  push_cast
  ring

theorem bobValue_ket0_ne : bobValue ket0 ≠ ket0 := by
  rw [bobValue_ket0]
  intro h
  have h11 := congrFun (congrFun h 1) 1
  simp [ket0, ket1] at h11


theorem denote_teleport_app (ρ : Op 1)
    (hH : ∀ i : Fin (2 ^ 2), (postMeas (padProj 2 3 i) (aliceState ρ)).IsHermitian) :
    Repaired.denote Repaired.Env.empty (.app teleport (.dens 1 ρ)) =
      ⟨.dens 1, Repaired.letcaseSem Repaired.Env.empty 2 3 (.dens 1)
        (Finsupp.single (aliceState ρ) 1) bobBranches⟩ := by
  have hscr : Repaired.denote Repaired.Env.empty (.meas 2 (.dens 3 (aliceState ρ))) =
      ⟨.meas 2 3, Finsupp.single (aliceState ρ) 1⟩ := Repaired.denote_meas_dens (by decide) _
  have hlc := Repaired.denote_letcase_of_meas (θ := Repaired.Env.empty) (m := 2) (n := 3)
    (branches := bobBranches) hscr (branchTy_bob _ _ none none _ rfl)
  rw [← hlc]
  simp [teleport, bob, Repaired.denote, Repaired.Val.apply, Repaired.Val.proj,
    Repaired.Val.asDens, Repaired.Env.cons_zero, alice, beta00, aliceState]
  have hb := branchTy_bob (Repaired.Env.cons
      (⟨.meas 2 3, Finsupp.single (aliceState ρ) 1⟩ : Repaired.Val)
      (Repaired.Env.cons ⟨.dens 1, ρ⟩ Repaired.Env.empty)) bobBranches none none _ rfl
  have hb0 := branchTy_bob Repaired.Env.empty bobBranches none none _ rfl
  simp only [bobBranches] at hb hb0 ⊢
  rw [hb0]
  simp only [aliceState] at hb
  refine And.intro rfl ?_
  apply heq_of_eq
  let θ' := Repaired.Env.cons (⟨.meas 2 3, Finsupp.single (aliceState ρ) 1⟩ : Repaired.Val)
      (Repaired.Env.cons ⟨.dens 1, ρ⟩ Repaired.Env.empty)
  have hb' : Repaired.branchTy θ' 3 bobBranches = .dens 1 := hb
  show (if h : Repaired.branchTy θ' 3 bobBranches = .dens 1 then
      Repaired.semSum (Repaired.branchTy θ' 3 bobBranches)
        (Repaired.letcaseBranchVals θ' 2 3 (Repaired.branchTy θ' 3 bobBranches) (aliceState ρ) 0
          bobBranches)
    else Repaired.semZero _) = _
  rw [dite_eq_left hb']
  have key : ∀ (bt : Ty) (h : bt = .dens 1)
      (L : (A : Ty) → List (ℝ × Repaired.Sem A)),
      HEq (Repaired.semSum bt (L bt)) (Repaired.semSum (.dens 1) (L (.dens 1))) := by
    intro bt h L
    subst h
    rfl
  have := key _ hb' (fun A => Repaired.letcaseBranchVals θ' 2 3 A (aliceState ρ) 0 bobBranches)
  apply eq_of_heq
  refine this.trans ?_
  apply heq_of_eq
  refine congrArg (Repaired.semSum (.dens 1)) ?_
  simp only [bobBranches, Repaired.letcaseBranchVals]
  have hbden : ∀ (θ : Repaired.Env) (σ : Op 3) (pre U : Option (Op 1)), σ.IsHermitian →
      (Repaired.denote (θ.cons ⟨.dens 3, σ⟩) (bobBranch pre U)).proj (.dens 1) =
        evolve (branchOp pre U) (traceTwo σ) := by
    intro θ σ pre U hσ
    rw [denote_bobBranch θ σ hσ]
    simp [Repaired.Val.proj]
  have hpost : ∀ i : Fin (2 ^ 2),
      (postMeas (padProj 2 3 i) (aliceState ρ)).IsHermitian := hH
  rw [hbden θ' _ none none (hpost _), hbden θ' _ none (some pauliX) (hpost _),
    hbden θ' _ none (some pauliZ) (hpost _),
    hbden θ' _ (some pauliX) (some pauliZ) (hpost _),
    ]
  rw [show evolve (padRight one_le_three hadamard) (evolve (padRight two_le_three cnot) (kronOp ρ bell00)) = aliceState ρ from rfl]
  rw [hbden Repaired.Env.empty _ none none (hpost _),
    hbden Repaired.Env.empty _ none (some pauliX) (hpost _),
    hbden Repaired.Env.empty _ none (some pauliZ) (hpost _),
    hbden Repaired.Env.empty _ (some pauliX) (some pauliZ) (hpost _)]

theorem teleport_value (ρ : Op 1)
    (hH : ∀ i : Fin (2 ^ 2), (postMeas (padProj 2 3 i) (aliceState ρ)).IsHermitian) :
    Repaired.denote Repaired.Env.empty (.app teleport (.dens 1 ρ)) =
      ⟨.dens 1, bobValue ρ⟩ := by
  rw [denote_teleport_app ρ hH]
  congr 1
  unfold Repaired.letcaseSem
  rw [Finsupp.sum_single_index]
  · unfold Repaired.clause
    rw [one_smul]
    rw [Repaired.semSum_eq_sum]
    simp only [bobBranches, Repaired.letcaseBranchVals]
    have hbden : ∀ (θ : Repaired.Env) (σ : Op 3) (pre U : Option (Op 1)), σ.IsHermitian →
        (Repaired.denote (θ.cons ⟨.dens 3, σ⟩) (bobBranch pre U)).proj (.dens 1) =
          evolve (branchOp pre U) (traceTwo σ) := by
      intro θ σ pre U hσ
      rw [denote_bobBranch θ σ hσ]
      simp [Repaired.Val.proj]
    rw [hbden Repaired.Env.empty _ none none (hH _), hbden Repaired.Env.empty _ none (some pauliX) (hH _),
      hbden Repaired.Env.empty _ none (some pauliZ) (hH _),
      hbden Repaired.Env.empty _ (some pauliX) (some pauliZ) (hH _)]
    simp [bobValue, List.map]
    abel
  · simp [Repaired.clause]


/-- On the input ket0, the teleportation term with the standard branch
order returns the input. -/
theorem teleportStd_ket0 :
    Repaired.denote Repaired.Env.empty (.app teleportStd (.dens 1 ket0)) = ⟨.dens 1, ket0⟩ := by
  rw [teleportStd_value ket0 hermitian_postMeas_ket0, bobStdValue_ket0]

/-- On the input ket0, the teleportation term as printed, with branch
order q3, Z q3, X q3, Z (X q3), returns the maximally mixed state. -/
theorem teleport_ket0 :
    Repaired.denote Repaired.Env.empty (.app teleport (.dens 1 ket0)) =
      ⟨.dens 1, (1 / 2 : ℝ) • (ket0 + ket1)⟩ := by
  rw [teleport_value ket0 hermitian_postMeas_ket0, bobValue_ket0]

/-- Counterexample: the teleportation term as printed does not return its
input on ket0. -/
theorem teleport_ket0_ne :
    Repaired.denote Repaired.Env.empty (.app teleport (.dens 1 ket0)) ≠ ⟨.dens 1, ket0⟩ := by
  rw [teleport_ket0]
  intro h
  have h1 := (Repaired.Val.mk.inj h).2
  exact bobValue_ket0_ne (by rw [bobValue_ket0]; exact eq_of_heq h1)

end LambdaRhoCirc.Examples
