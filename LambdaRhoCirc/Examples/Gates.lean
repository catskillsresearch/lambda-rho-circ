module

public import LambdaRhoCirc.Quantum.PartialTrace
public import LambdaRhoCirc.Quantum.PauliLemmas
public import LambdaRhoCirc.Quantum.MatrixLemmas

/-!
# Gates for the Section 6 examples

Concrete matrices for the teleportation circuit of Section 6.1 and the
three-qubit bit-flip code of Section 6.2 of arXiv:2608.29380.

Qubits are ordered left to right, most significant bit first, as in the
Kronecker product `kronOp`. A gate written with a subscript in the paper,
such as `H_1` or `Cnot_2`, acts on the leading qubits and is padded on the
right by identities through `padRight`, so the subscript counts the qubits
the gate acts on.

The paper leaves `Enc_3` and `Synd_5` unspecified. They are chosen as the
standard circuits of Nielsen and Chuang, *Quantum Computation and Quantum
Information*, Section 10.1.1:

* `Enc_3` maps `|x, a, b⟩` to `|x, a ⊕ x, b ⊕ x⟩`, so `|x, 0, 0⟩` becomes
  `|x, x, x⟩`. It is the product of CNOT from qubit 1 to qubit 2 and CNOT
  from qubit 1 to qubit 3.
* `Synd_5` acts on two ancillas followed by the three code qubits and maps
  `|a_1, a_2, c_1, c_2, c_3⟩` to `|a_1 ⊕ c_1 ⊕ c_2, a_2 ⊕ c_2 ⊕ c_3, c_1, c_2, c_3⟩`.
  It is the product of CNOTs from code qubits 1 and 2 into ancilla 1 and
  from code qubits 2 and 3 into ancilla 2.
* `Dec_3 = Enc_3† = Enc_3`.
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexConjugate ComplexOrder

namespace LambdaRhoCirc.Examples

/-- The computational-basis state `|0⟩⟨0|`, the ancilla `β` of Section 6.2. -/
def ket0 : Op 1 :=
  Matrix.of fun i j => if i.val = 0 ∧ j.val = 0 then 1 else 0

/-- The computational-basis state `|1⟩⟨1|`. -/
def ket1 : Op 1 :=
  Matrix.of fun i j => if i.val = 1 ∧ j.val = 1 then 1 else 0

/-- The constant `1 / √2`. -/
noncomputable def invSqrt2 : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

lemma sqrt2_mul_self : Real.sqrt 2 * Real.sqrt 2 = 2 :=
  Real.mul_self_sqrt (by norm_num)

lemma invSqrt2_mul_self : invSqrt2 * invSqrt2 = 1 / 2 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  unfold invSqrt2
  rw [← Complex.ofReal_mul]
  rw [show ((1 : ℂ) / 2) = (((1 / 2 : ℝ)) : ℂ) by norm_num]
  congr 1
  field_simp
  linarith [sqrt2_mul_self]

lemma star_invSqrt2 : star invSqrt2 = invSqrt2 := by
  simp [invSqrt2]

/-- The Hadamard gate. -/
noncomputable def hadamard : Op 1 :=
  Matrix.of fun i j => if i.val = 1 ∧ j.val = 1 then -invSqrt2 else invSqrt2

/-- The Pauli `X` gate. -/
noncomputable def pauliX : Op 1 := pauliMat .X

/-- The Pauli `Z` gate. -/
noncomputable def pauliZ : Op 1 := pauliMat .Z

/-- Permutation matrix of a function on basis indices: column `j` has a
single `1` in row `f j`. -/
def permOp {n : Nat} (f : Qubit n → Qubit n) : Op n :=
  Matrix.of fun i j => if i = f j then 1 else 0

/-- An involutive permutation matrix is unitary. -/
lemma isUnitary_permOp {n : Nat} {f : Qubit n → Qubit n}
    (hf : ∀ j, f (f j) = j) : IsUnitary (permOp f) := by
  have hinj : Function.Injective f := fun a b h => by
    have := congrArg f h
    rwa [hf, hf] at this
  unfold IsUnitary
  ext j k
  simp only [Matrix.mul_apply, conjTranspose_apply, permOp, Matrix.of_apply,
    Matrix.one_apply]
  have hterm : ∀ i : Qubit n,
      star (if i = f j then (1 : ℂ) else 0) * (if i = f k then (1 : ℂ) else 0) =
        if i = f j then (if f j = f k then 1 else 0) else 0 := by
    intro i
    by_cases h1 : i = f j
    · subst h1
      by_cases h2 : f j = f k <;> simp [h2]
    · simp [h1]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [Finset.sum_ite_eq' Finset.univ (f j)]
  simp only [Finset.mem_univ, ite_true]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hne : f j ≠ f k := fun h => hjk (hinj h)
    simp [hne, hjk]

/-- The bit of a basis index at position `k`, counted from the left. -/
def bit (n : Nat) (k : Nat) (i : Qubit n) : Nat :=
  i.val / 2 ^ (n - 1 - k) % 2

/-- Basis index from a list of bits, most significant first. -/
def ofBits (bs : List Nat) : Nat :=
  bs.foldl (fun acc b => 2 * acc + b) 0

/-- Controlled-NOT on basis indices: flip the second bit when the first is set. -/
def cnotIdx (j : Qubit 2) : Qubit 2 :=
  ⟨if j.val < 2 then j.val else 5 - j.val, by
    have := j.isLt
    split_ifs <;> omega⟩

/-- The controlled-NOT gate, control on the first qubit. -/
def cnot : Op 2 := permOp cnotIdx

/-- Encoding permutation `|x, a, b⟩ ↦ |x, a ⊕ x, b ⊕ x⟩`. -/
def enc3Idx (j : Qubit 3) : Qubit 3 :=
  let x := bit 3 0 j
  let a := bit 3 1 j
  let b := bit 3 2 j
  ⟨ofBits [x, (a + x) % 2, (b + x) % 2] % 8, Nat.mod_lt _ (by decide)⟩

/-- The encoding circuit `Enc_3`. -/
def enc3 : Op 3 := permOp enc3Idx

/-- The decoding circuit `Dec_3 = Enc_3†`. -/
def dec3 : Op 3 := enc3.conjTranspose

/-- Syndrome permutation
`|a₁, a₂, c₁, c₂, c₃⟩ ↦ |a₁ ⊕ c₁ ⊕ c₂, a₂ ⊕ c₂ ⊕ c₃, c₁, c₂, c₃⟩`. -/
def synd5Idx (j : Qubit 5) : Qubit 5 :=
  let a1 := bit 5 0 j
  let a2 := bit 5 1 j
  let c1 := bit 5 2 j
  let c2 := bit 5 3 j
  let c3 := bit 5 4 j
  ⟨ofBits [(a1 + c1 + c2) % 2, (a2 + c2 + c3) % 2, c1, c2, c3] % 32,
    Nat.mod_lt _ (by decide)⟩

/-- The syndrome circuit `Synd_5`. -/
def synd5 : Op 5 := permOp synd5Idx

lemma isDensity_ket0 : IsDensity ket0 := by
  refine ⟨?_, ?_, ?_⟩
  · refine IsHermitian.ext ?_
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ket0]
  · have hdiag : ket0 = diagonal fun i : Qubit 1 => if i.val = 0 then (1 : ℂ) else 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ket0, diagonal]
    rw [hdiag]
    exact PosSemidef.diagonal fun i => by
      by_cases h : i.val = 0 <;> simp [h]
  · simp [trace, diag, ket0]

lemma isDensity_ket1 : IsDensity ket1 := by
  refine ⟨?_, ?_, ?_⟩
  · refine IsHermitian.ext ?_
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ket1]
  · have hdiag : ket1 = diagonal fun i : Qubit 1 => if i.val = 1 then (1 : ℂ) else 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ket1, diagonal]
    rw [hdiag]
    exact PosSemidef.diagonal fun i => by
      by_cases h : i.val = 1 <;> simp [h]
  · simp [trace, diag, ket1]
    decide

lemma sum_qubit_one (g : Qubit 1 → ℂ) : ∑ x, g x = g 0 + g 1 := by
  rw [show (Finset.univ : Finset (Qubit 1)) = {0, 1} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]

lemma isUnitary_hadamard : IsUnitary hadamard := by
  unfold IsUnitary
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, hadamard, Matrix.of_apply,
    Matrix.one_apply, sum_qubit_one, apply_ite star, star_neg, star_invSqrt2]
  fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;>
    linear_combination 2 * invSqrt2_mul_self

lemma isUnitary_pauliX : IsUnitary pauliX := by
  unfold IsUnitary
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, pauliX, pauliMat, Matrix.of_apply,
    Matrix.one_apply, sum_qubit_one]
  fin_cases i <;> fin_cases j <;> simp

lemma isUnitary_pauliZ : IsUnitary pauliZ := by
  unfold IsUnitary
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, pauliZ, pauliMat, Matrix.of_apply,
    Matrix.one_apply, sum_qubit_one]
  fin_cases i <;> fin_cases j <;> simp

lemma cnotIdx_invol : ∀ j, cnotIdx (cnotIdx j) = j := by
  intro j; fin_cases j <;> rfl

lemma enc3Idx_invol : ∀ j, enc3Idx (enc3Idx j) = j := by
  intro j; fin_cases j <;> rfl

lemma synd5Idx_invol : ∀ j, synd5Idx (synd5Idx j) = j := by
  intro j; fin_cases j <;> rfl

lemma isUnitary_cnot : IsUnitary cnot := isUnitary_permOp cnotIdx_invol

lemma isUnitary_enc3 : IsUnitary enc3 := isUnitary_permOp enc3Idx_invol

lemma dec3_eq_enc3 : dec3 = enc3 := by
  ext i j
  simp only [dec3, enc3, permOp, conjTranspose_apply, Matrix.of_apply]
  have key : (j = enc3Idx i) ↔ (i = enc3Idx j) := by
    constructor
    · intro h; rw [h, enc3Idx_invol]
    · intro h; rw [h, enc3Idx_invol]
  by_cases h : i = enc3Idx j
  · rw [ite_eq_left h, ite_eq_left (key.mpr h)]; simp
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (key.mp h'))]; simp

lemma isUnitary_dec3 : IsUnitary dec3 := by
  rw [dec3_eq_enc3]; exact isUnitary_enc3

lemma isUnitary_synd5 : IsUnitary synd5 := isUnitary_permOp synd5Idx_invol

end LambdaRhoCirc.Examples
