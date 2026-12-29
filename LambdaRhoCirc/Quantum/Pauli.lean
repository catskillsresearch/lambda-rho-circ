module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Dedup
public import LambdaRhoCirc.Quantum.Matrices

/-!
# Pauli matrices and the combined decomposition

This module implements the computational content of Sections 3.1–3.3 of
arXiv:2608.29380: the Pauli operator basis (Definition 3.1), the spectral
decomposition of each Pauli matrix (Section 3.2), and the combined
decomposition of Proposition 3.1.

The `let` rewrite rule of Table 4 needs this decomposition. The proofs that
the combination reconstructs a Hermitian matrix and that the coefficients
sum to one are in `PauliProp`. No axiom is introduced: the rewrite rule uses
the explicit list computed here.
-/

@[expose] public section

open Matrix
open scoped ComplexConjugate

namespace LambdaRhoCirc

/-- The four Pauli labels `{I, X, Y, Z}`. -/
inductive Pauli where
  | I | X | Y | Z
  deriving DecidableEq, Repr

/-- The Pauli labels form a finite type, so strings `Fin n → Pauli` can be summed. -/
instance : Fintype Pauli where
  elems := {.I, .X, .Y, .Z}
  complete := fun x => by cases x <;> simp

/-- Single-qubit Pauli matrices, Section 3.1. -/
noncomputable def pauliMat : Pauli → Op 1
  | .I => Matrix.of fun i j => if i = j then 1 else 0
  | .X => Matrix.of fun i j => if i = j then 0 else 1
  | .Y => Matrix.of fun i j =>
      if i = j then 0
      else if i.val = 0 then -Complex.I else Complex.I
  | .Z => Matrix.of fun i j =>
      if i ≠ j then 0 else if i.val = 0 then 1 else -1

/-- Rank-one eigenprojectors of a Pauli matrix, Section 3.2 and Appendix A.
Index `0` is the `+1` eigenspace and index `1` is the `-1` eigenspace, except
for `I`, where both eigenvalues are `+1` and the projectors are `|0⟩⟨0|` and
`|1⟩⟨1|`. -/
noncomputable def pauliProj (P : Pauli) (l : Fin 2) : Op 1 :=
  match P, l.val with
  | .I, 0 | .Z, 0 =>
      Matrix.of fun i j => if i.val = 0 ∧ j.val = 0 then 1 else 0
  | .I, _ | .Z, _ =>
      Matrix.of fun i j => if i.val = 1 ∧ j.val = 1 then 1 else 0
  | .X, 0 =>
      -- |+⟩⟨+|
      Matrix.of fun _ _ => (1 / 2 : ℂ)
  | .X, _ =>
      -- |-⟩⟨-|
      Matrix.of fun i j => if i = j then (1 / 2 : ℂ) else (-1 / 2 : ℂ)
  | .Y, 0 =>
      -- |i⟩⟨i| = 1/2 [[1, -i], [i, 1]]
      Matrix.of fun i j =>
        if i = j then (1 / 2 : ℂ)
        else if i.val = 0 then -Complex.I / 2 else Complex.I / 2
  | .Y, _ =>
      -- |-i⟩⟨-i| = 1/2 [[1, i], [-i, 1]]
      Matrix.of fun i j =>
        if i = j then (1 / 2 : ℂ)
        else if i.val = 0 then Complex.I / 2 else -Complex.I / 2

/-- Eigenvalue of a Pauli matrix for eigenspace index `l`. For `I` both
eigenvalues are `+1`. -/
def pauliEig (P : Pauli) (l : Fin 2) : ℝ :=
  match P with
  | .I => 1
  | _ => if l.val = 0 then 1 else -1

/-- All lists of length `n` with entries in `{I, X, Y, Z}`. -/
def pauliStrings : (n : Nat) → List (List Pauli)
  | 0 => [[]]
  | n + 1 =>
      (pauliStrings n).flatMap fun s =>
        [Pauli.I :: s, Pauli.X :: s, Pauli.Y :: s, Pauli.Z :: s]

/-- All choice vectors `l ∈ {0,1}^n`, representing `{1,2}^n` of
Proposition 3.1. -/
def choiceVectors : (n : Nat) → List (List (Fin 2))
  | 0 => [[]]
  | n + 1 =>
      (choiceVectors n).flatMap fun v =>
        [(0 : Fin 2) :: v, (1 : Fin 2) :: v]

/-- Tensor product of a list of single-qubit operators, in qubit order. -/
noncomputable def kronList : (ops : List (Op 1)) → Op ops.length
  | [] =>
      -- 0-qubit operator: the 1×1 identity.
      (1 : Op 0)
  | A :: As =>
      castOp (Nat.add_comm 1 As.length) (kronOp A (kronList As))

/-- Length of every Pauli string of size `n`. -/
theorem pauliStrings_length : ∀ n : Nat, ∀ s ∈ pauliStrings n, s.length = n
  | 0, s, hs => by
      simp [pauliStrings] at hs
      simp [hs]
  | n + 1, s, hs => by
      simp [pauliStrings] at hs
      obtain ⟨t, ht, hs⟩ := hs
      have ih := pauliStrings_length n t ht
      rcases hs with h | h | h | h <;> simp [h, ih]

/-- Pauli string as an `n`-qubit operator. Strings produced by
`pauliStrings n` have length `n`; otherwise the zero matrix is returned. -/
noncomputable def pauliStringOpN (n : Nat) (s : List Pauli) : Op n :=
  if h : s.length = n then
    have hmap : (s.map pauliMat).length = n := by simp [h]
    castOp hmap (kronList (s.map pauliMat))
  else
    0

/-- Coefficient `α = 2^{-n} tr(P ρ)` of Equation (1). The paper notes that
`α` is real because `ρ` and `P` are Hermitian; we take the real part. -/
noncomputable def pauliCoeff {n : Nat} (P ρ : Op n) : ℝ :=
  ((P * ρ).trace.re) / (2 ^ n : ℝ)

/-- One summand of the combined decomposition: a coefficient and `n`
single-qubit operators. -/
structure CombinedTerm (n : Nat) where
  coeff : ℝ
  factors : List (Op 1)
  length_eq : factors.length = n

/-- Cast an `(1+n)`-qubit operator to an `(n+1)`-qubit operator. -/
def castSuccOp (n : Nat) (A : Op (1 + n)) : Op (n + 1) :=
  castOp (Nat.add_comm 1 n) A

/-- Tensor product of a `Fin n`-indexed family of single-qubit operators.
The leading qubit occupies the high bits, matching `prodIndexEquiv`. -/
noncomputable def kronFun : (n : Nat) → (Fin n → Op 1) → Op n
  | 0, _ => (1 : Op 0)
  | n + 1, f =>
      castSuccOp n (kronOp (f 0) (kronFun n fun i => f i.succ))

/-- Pauli string `P_{s 0} ⊗ ⋯ ⊗ P_{s (n-1)}` as an `n`-qubit operator. -/
noncomputable def pauliStringOp (n : Nat) (s : Fin n → Pauli) : Op n :=
  kronFun n fun k => pauliMat (s k)

/-- Tensor product of the eigenprojectors selected by a Pauli string and a
choice function. -/
noncomputable def projStringOp (n : Nat) (s : Fin n → Pauli) (ls : Fin n → Fin 2) :
    Op n :=
  kronFun n fun k => pauliProj (s k) (ls k)

/-- Product of the selected Pauli eigenvalues. -/
noncomputable def eigProdFun (n : Nat) (s : Fin n → Pauli) (ls : Fin n → Fin 2) : ℝ :=
  ∏ k : Fin n, pauliEig (s k) (ls k)

/-- The single-qubit factors of one combined-decomposition summand. -/
noncomputable def combinedFactors (n : Nat) (s : Fin n → Pauli) (ls : Fin n → Fin 2) :
    List (Op 1) :=
  List.ofFn fun k => pauliProj (s k) (ls k)

/-- Combined decomposition of Proposition 3.1, as an explicit list of
`4^n * 2^n` terms (including those with coefficient zero). Strings and
choice vectors are the functions `Fin n → Pauli` and `Fin n → Fin 2`. -/
noncomputable def combinedDecomposition (n : Nat) (ρ : Op n) :
    List (ℝ × List (Op 1)) :=
  (Finset.univ : Finset (Fin n → Pauli)).toList.flatMap fun s =>
    (Finset.univ : Finset (Fin n → Fin 2)).toList.map fun ls =>
      let α := pauliCoeff (pauliStringOp n s) ρ
      (α * eigProdFun n s ls, combinedFactors n s ls)

end LambdaRhoCirc
