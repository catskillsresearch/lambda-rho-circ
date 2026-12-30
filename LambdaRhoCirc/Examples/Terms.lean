module

public import LambdaRhoCirc.Examples.Gates
public import LambdaRhoCirc.Semantics.SubstitutionLemma

/-!
# Teleportation and bit-flip terms (Section 6)

The terms of Section 6 of arXiv:2608.29380, written with de Bruijn indices
and annotated abstractions.

## Teleportation (Section 6.1)

```
alice = λx. π² (H₁ (Cnot₂ (x ⊗ β₀₀)))
bob   = λm. letcase∘ y = m in
          { let q^⊗3 = y in q₃,        let q^⊗3 = y in Z₁ q₃,
            let q^⊗3 = y in X₁ q₃,     let q^⊗3 = y in Z₁ (X₁ q₃) }
teleport = λx. bob (alice x)
```

The paper writes the `let` binder as `q^⊗n`; the context of the derivation
in Section 6.1 has three qubit variables, so `n = 3`.

Branch order. The branches of `letcase∘` are indexed by the computational
basis outcome of the two measured qubits, most significant bit first, so
branch `i` is outcome `i`. With the standard circuit of Nielsen and Chuang,
Section 1.3.7, outcome `01` (index 1) needs the correction `X` and outcome
`10` (index 2) needs the correction `Z`. The printed list has `Z` in the
second position and `X` in the third, so `bobStd` below swaps those two
branches. This is recorded as a refinement of the branch order; see
`LambdaRhoCirc.Examples.Correctness`.

## Bit-flip code (Section 6.2)

```
encode  = λx. Enc₃ (x ⊗ β ⊗ β)
correct = λy. letcase∘ z = π² (Synd₅ ((β ⊗ β) ⊗ y)) in {b₀, b₁, b₂, b₃}
decode  = λw. let q^⊗3 = Dec₃ w in q₁
bitflip = λx. decode (correct (encode x))
```

The paper displays only `b₁ = let q^⊗5 = z in (X₁ q₃) ⊗ q₄ ⊗ q₅`. With the
standard syndrome circuit, the syndrome `(a₁, a₂)` is
`(c₁ ⊕ c₂, c₂ ⊕ c₃)`, so the outcome index `2 a₁ + a₂` is 0 for no error,
1 for a flip of the third code qubit, 2 for a flip of the first code qubit
and 3 for a flip of the second. The displayed `b₁` corrects the first code
qubit `q₃`, so it is read as the branch for a flip of code qubit 1, placed
at outcome index 2. The other branches are the matching standard ones:
`b₀` applies no correction, the branch at index 1 corrects `q₅`, and the
branch at index 3 corrects `q₄`.
-/

@[expose] public section

namespace LambdaRhoCirc.Examples

/-- `β₀₀`, the Bell state shared by Alice and Bob. -/
noncomputable def beta00 : Term := .dens 2 bell00

/-- `β = |0⟩⟨0|`. -/
def beta : Term := .dens 1 ket0

/-- Alice's part of teleportation, `alice : 1 ⊸ (2, 3)`. -/
noncomputable def alice : Term :=
  .lam (.dens 1) (.meas 2 3)
    (.meas 2 (.unitary 1 hadamard
      (.unitary 2 cnot (.tensor (.var 0) beta00))))

/-- A Bob branch `let q^⊗3 = y in U q₃`, optionally preceded by `X`.
The `letcase` binder `y` is index 3 under the three `let` binders, and
`q₃` is index 2. -/
noncomputable def bobBranch (pre : Option (Op 1)) (U : Option (Op 1)) : Term :=
  let q3 : Term := .var 2
  let body : Term :=
    match U with
    | none => q3
    | some V => .unitary 1 V q3
  let body : Term :=
    match pre with
    | none => body
    | some V => .unitary 1 V body
  .qlet 3 (.var 0) body

/-- Bob's part as printed in Section 6.1, with branches `I, Z, X, ZX`. -/
noncomputable def bob : Term :=
  .lam (.meas 2 3) (.dens 1)
    (.letcase 2 (.var 0)
      [bobBranch none none, bobBranch none (some pauliZ),
       bobBranch none (some pauliX), bobBranch (some pauliX) (some pauliZ)])

/-- Bob's part with the standard branch order `I, X, Z, ZX`. -/
noncomputable def bobStd : Term :=
  .lam (.meas 2 3) (.dens 1)
    (.letcase 2 (.var 0)
      [bobBranch none none, bobBranch none (some pauliX),
       bobBranch none (some pauliZ), bobBranch (some pauliX) (some pauliZ)])

/-- `teleport = λx. bob (alice x)`, as printed. -/
noncomputable def teleport : Term :=
  .lam (.dens 1) (.dens 1) (.app bob (.app alice (.var 0)))

/-- `teleport` with the standard branch order. -/
noncomputable def teleportStd : Term :=
  .lam (.dens 1) (.dens 1) (.app bobStd (.app alice (.var 0)))

/-- `encode = λx. Enc₃ (x ⊗ β ⊗ β)`. -/
noncomputable def encode : Term :=
  .lam (.dens 1) (.dens 3)
    (.unitary 3 enc3 (.tensor (.tensor (.var 0) beta) beta))

/-- A correction branch `let q^⊗5 = z in c₃ ⊗ c₄ ⊗ c₅`, where the optional
arguments say which of the three code qubits receives `X`. Under the five
`let` binders, `q₃, q₄, q₅` are indices 2, 3, 4. -/
noncomputable def corrBranch (x3 x4 x5 : Bool) : Term :=
  let corr (b : Bool) (i : Nat) : Term :=
    if b then .unitary 1 pauliX (.var i) else .var i
  .qlet 5 (.var 0) (.tensor (.tensor (corr x3 2) (corr x4 3)) (corr x5 4))

/-- `correct`, with the standard syndrome-to-branch assignment. -/
noncomputable def correct : Term :=
  .lam (.dens 3) (.dens 3)
    (.letcase 2
      (.meas 2 (.unitary 5 synd5 (.tensor (.tensor beta beta) (.var 0))))
      [corrBranch false false false, corrBranch false false true,
       corrBranch true false false, corrBranch false true false])

/-- `decode = λw. let q^⊗3 = Dec₃ w in q₁`. -/
noncomputable def decode : Term :=
  .lam (.dens 3) (.dens 1) (.qlet 3 (.unitary 3 dec3 (.var 0)) (.var 0))

/-- `bitflip = λx. decode (correct (encode x))`. -/
noncomputable def bitflip : Term :=
  .lam (.dens 1) (.dens 1)
    (.app decode (.app correct (.app encode (.var 0))))

end LambdaRhoCirc.Examples
