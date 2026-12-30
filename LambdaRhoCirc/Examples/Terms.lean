module

public import LambdaRhoCirc.StatementDefs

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

end LambdaRhoCirc.Examples
