module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import LambdaRhoCirc.Syntax.Types

/-!
# Density matrices, unitaries, and computational-basis measurement

Operators are Mathlib matrices over `ℂ`, indexed by `Fin (2^n)`. This is the
representation of Definition 2.1 of arXiv:2608.29380. The rewrite rules of
Table 2 act on these matrices: unitary conjugation, Kronecker product,
computational-basis projectors padded by identities, and the Born rule.

Timeroot/Lean-QuantumInfo (now largely in Physlib's `QuantumInfo`) packages
mixed states as bundled `MState`s. The extended calculus also forms real
linear combinations whose coefficients may be negative (Section 3.4), so the
syntax stores raw matrices and records the density-matrix predicate
separately.
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexConjugate ComplexOrder

namespace LambdaRhoCirc

/-- Computational-basis indices of an `n`-qubit system. -/
abbrev Qubit (n : Nat) := Fin (2 ^ n)

/-- Square complex matrices of dimension `2^n`. -/
abbrev Op (n : Nat) := Matrix (Qubit n) (Qubit n) ℂ

/-- The predicate of Definition 2.1: Hermitian, positive semidefinite, trace one. -/
def IsDensity {n : Nat} (ρ : Op n) : Prop :=
  ρ.IsHermitian ∧ ρ.PosSemidef ∧ ρ.trace = 1

/-- A matrix is unitary when `U† U = I`. -/
def IsUnitary {n : Nat} (U : Op n) : Prop :=
  U.conjTranspose * U = 1

/-- Maximally mixed `n`-qubit state, used when a Born probability vanishes. -/
noncomputable def maximallyMixed (n : Nat) : Op n :=
  ((((2 : ℕ) : ℂ) ^ n)⁻¹) • (1 : Op n)

/-- Identify `Fin (2^n) × Fin (2^m)` with `Fin (2^{n+m})` by
`i * 2^m + j`. -/
def prodIndexEquiv (n m : Nat) : Qubit n × Qubit m ≃ Qubit (n + m) where
  toFun := fun ⟨i, j⟩ =>
    ⟨i.val * 2 ^ m + j.val, by
      have hi : i.val < 2 ^ n := i.isLt
      have hj : j.val < 2 ^ m := j.isLt
      have hpow : 2 ^ (n + m) = 2 ^ n * 2 ^ m := Nat.pow_add 2 n m
      have h1 : i.val * 2 ^ m + j.val < i.val * 2 ^ m + 2 ^ m :=
        Nat.add_lt_add_left hj _
      have h2 : i.val * 2 ^ m + 2 ^ m = (i.val + 1) * 2 ^ m := by
        rw [Nat.add_mul, Nat.one_mul]
      have h3 : (i.val + 1) * 2 ^ m ≤ 2 ^ n * 2 ^ m :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hi)
      calc
        i.val * 2 ^ m + j.val < (i.val + 1) * 2 ^ m := by
          rwa [← h2]
        _ ≤ 2 ^ n * 2 ^ m := h3
        _ = 2 ^ (n + m) := hpow.symm⟩
  invFun := fun k =>
    let q := 2 ^ m
    (⟨k.val / q, by
        have hk : k.val < 2 ^ (n + m) := k.isLt
        have hpow : 2 ^ (n + m) = 2 ^ n * 2 ^ m := Nat.pow_add 2 n m
        have hq : 0 < q := Nat.pow_pos (by decide : 0 < 2)
        have hk' : k.val < 2 ^ n * q := by
          simpa [q, hpow] using hk
        exact (Nat.div_lt_iff_lt_mul hq).2 hk'⟩,
      ⟨k.val % q, Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))⟩)
  left_inv := by
    intro p
    have hq : 0 < 2 ^ m := Nat.pow_pos Nat.zero_lt_two
    have hj : p.2.val < 2 ^ m := p.2.isLt
    apply Prod.ext
    · apply Fin.ext
      change (p.1.val * 2 ^ m + p.2.val) / 2 ^ m = p.1.val
      rw [Nat.mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt hj, Nat.add_zero]
    · apply Fin.ext
      change (p.1.val * 2 ^ m + p.2.val) % 2 ^ m = p.2.val
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  right_inv := by
    intro k
    apply Fin.ext
    have hq : 0 < 2 ^ m := Nat.pow_pos (by decide : 0 < 2)
    change (k.val / 2 ^ m) * 2 ^ m + k.val % 2 ^ m = k.val
    rw [Nat.mul_comm, Nat.div_add_mod]

/-- Kronecker product of operators, reindexed as an `(n+m)`-qubit operator.
This is the matrix operation `ˆ⊗` of Table 2. -/
noncomputable def kronOp {n m : Nat} (A : Op n) (B : Op m) : Op (n + m) :=
  reindex (prodIndexEquiv n m) (prodIndexEquiv n m) (A ⊗ₖ B)

/-- Cast an operator along an equality of qubit counts. -/
def castOp {n n' : Nat} (h : n = n') (A : Op n) : Op n' :=
  h ▸ A

/-- Identity on `k` qubits. -/
def idOp (k : Nat) : Op k := 1

/-- Pad an `m`-qubit operator on the right by identities, obtaining an
`n`-qubit operator when `m ≤ n`. This is the overline notation of Table 2
and of arXiv:1705.00097, Section 2.1. -/
noncomputable def padRight {m n : Nat} (h : m ≤ n) (U : Op m) : Op n :=
  castOp (Nat.add_sub_of_le h) (kronOp U (idOp (n - m)))

/-- Unitary evolution `U ρ U†` of Table 2. -/
noncomputable def evolve {n : Nat} (U ρ : Op n) : Op n :=
  U * ρ * U.conjTranspose

/-- Computational-basis projector `|i⟩⟨i|` on `m` qubits. -/
def basisProj (m : Nat) (i : Qubit m) : Op m :=
  Matrix.diagonal fun j => if j = i then (1 : ℂ) else 0

/-- Born probability `tr(π† π ρ)`, as a real number. For projectors this is
`tr(π ρ)`. The imaginary part of a density-matrix trace of a projector is
zero; we take the real part so the coefficient lives in `ℝ`. -/
noncomputable def bornProb {n : Nat} (π ρ : Op n) : ℝ :=
  (π.conjTranspose * π * ρ).trace.re

/-- Post-measurement state `π ρ π† / p`. When `p = 0` the paper's formula is
undefined; the rewrite rule still multiplies the branch by `p`, so any
density matrix may stand in. We use the maximally mixed state. -/
noncomputable def postMeas {n : Nat} (π ρ : Op n) : Op n :=
  let p := bornProb π ρ
  if p = 0 then maximallyMixed n
  else ((p : ℂ)⁻¹) • (π * ρ * π.conjTranspose)

/-- Weighted sum of matrices, used by the collapse rule `∑ p_i ρ_i → ρ'`.
The list sum is the same operator as the fold, and is the form used in the
matrix lemmas. -/
noncomputable def weightedSum {n : Nat} (xs : List (ℝ × Op n)) : Op n :=
  (xs.map fun p => (p.1 : ℂ) • p.2).sum

end LambdaRhoCirc
