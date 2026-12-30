module

public import LambdaRhoCirc.Examples.Terms

/-!
# Typing of the Section 6 examples

Section 6 of arXiv:2608.29380 claims that `teleport : 1 ⊸ 1` and
`bitflip : 1 ⊸ 1`, with the components `alice`, `bob`, `encode`,
`correct` and `decode` well typed. This module proves those judgements.
Alice's qubits and the ancillas are discarded by unused `let` variables,
which the affine `let` rule permits.
-/

@[expose] public section

namespace LambdaRhoCirc.Examples

/-- A variable whose slot holds type `1` in a context of `n` qubit slots. -/
lemma typing_qubit_var {n i : Nat} (hi : i < n) (Γ : Ctx) :
    Typing (Ctx.consN n (some (.dens 1)) Γ) (.var i) (.dens 1) :=
  Typing.ax (Ctx.consN_of_lt hi)

/-- Split a context by a predicate on slots: the left side keeps the slots
where `p` holds, the right side keeps the others. -/ 
def splitBy (p : Nat → Bool) (Γ : Ctx) : Ctx := fun i => if p i then Γ i else none

lemma split_splitBy (p : Nat → Bool) (Γ : Ctx) :
    Split Γ (splitBy p Γ) (splitBy (fun i => !p i) Γ) := by
  intro i
  unfold splitBy
  by_cases h : p i
  · refine Or.inl ⟨?_, ?_⟩ <;> simp [h]
  · refine Or.inr ⟨?_, ?_⟩ <;> simp [h]

/-- Membership in a context of `n` qubit slots, described slot by slot. -/ 
lemma consN_qubit_eq {n : Nat} (Γ : Ctx) (i : Nat) :
    Ctx.consN n (some (.dens 1)) Γ i = if i < n then some (.dens 1) else Γ (i - n) := by
  by_cases h : i < n
  · rw [ite_eq_left h]; exact Ctx.consN_of_lt h
  · rw [ite_eq_right h]; exact Ctx.consN_of_ge (by omega)

lemma typing_beta00 {Γ : Ctx} : Typing Γ beta00 (.dens 2) :=
  Typing.densAx isDensity_bell00

lemma typing_beta {Γ : Ctx} : Typing Γ beta (.dens 1) :=
  Typing.densAx isDensity_ket0

/-- Alice's part has type `1 ⊸ (2, 3)`. -/
theorem typing_alice : Typing Ctx.empty alice (.lolli (.dens 1) (.meas 2 3)) := by
  refine Typing.lolliI (Typing.meas (by decide) (Typing.unitary (by decide) isUnitary_hadamard
    (Typing.unitary (by decide) isUnitary_cnot ?_)))
  exact Typing.tensor (Split.empty_right _) (Typing.ax rfl) typing_beta00

lemma typing_bobBranch (pre U : Option (Op 1))
    (hpre : ∀ V ∈ pre, IsUnitary V) (hU : ∀ V ∈ U, IsUnitary V) :
    Typing (Ctx.single (.dens 3)) (bobBranch pre U) (.dens 1) := by
  refine Typing.qlet (Split.empty_right _) (Typing.ax rfl) ?_
  have hq : Typing (Ctx.consN 3 (some (.dens 1)) Ctx.empty) (.var 2) (.dens 1) :=
    typing_qubit_var (by decide) _
  have h1 : ∀ V : Option (Op 1), (∀ W ∈ V, IsUnitary W) →
      Typing (Ctx.consN 3 (some (.dens 1)) Ctx.empty)
        (match V with | none => (.var 2 : Term) | some W => .unitary 1 W (.var 2)) (.dens 1) := by
    intro V hV
    cases V with
    | none => exact hq
    | some W => exact Typing.unitary (by decide) (hV W (by simp)) hq
  cases pre <;> cases U <;> dsimp only [bobBranch]
  · exact hq
  · exact Typing.unitary (by decide) (hU _ (by simp)) hq
  · exact Typing.unitary (by decide) (hpre _ (by simp)) hq
  · exact Typing.unitary (by decide) (hpre _ (by simp))
      (Typing.unitary (by decide) (hU _ (by simp)) hq)

/-- Bob's part, as printed, has type `(2, 3) ⊸ 1`. -/
theorem typing_bob : Typing Ctx.empty bob (.lolli (.meas 2 3) (.dens 1)) := by
  refine Typing.lolliI (Typing.letcase (by decide) ?_ (Typing.ax rfl))
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact typing_bobBranch none none (by simp) (by simp)
  · exact typing_bobBranch none (some pauliZ) (by simp) (by intro V hV; cases hV; exact isUnitary_pauliZ)
  · exact typing_bobBranch none (some pauliX) (by simp) (by intro V hV; cases hV; exact isUnitary_pauliX)
  · exact typing_bobBranch (some pauliX) (some pauliZ)
      (by intro V hV; cases hV; exact isUnitary_pauliX)
      (by intro V hV; cases hV; exact isUnitary_pauliZ)

/-- Bob's part with the standard branch order has type `(2, 3) ⊸ 1`. -/
theorem typing_bobStd : Typing Ctx.empty bobStd (.lolli (.meas 2 3) (.dens 1)) := by
  refine Typing.lolliI (Typing.letcase (by decide) ?_ (Typing.ax rfl))
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact typing_bobBranch none none (by simp) (by simp)
  · exact typing_bobBranch none (some pauliX) (by simp) (by intro V hV; cases hV; exact isUnitary_pauliX)
  · exact typing_bobBranch none (some pauliZ) (by simp) (by intro V hV; cases hV; exact isUnitary_pauliZ)
  · exact typing_bobBranch (some pauliX) (some pauliZ)
      (by intro V hV; cases hV; exact isUnitary_pauliX)
      (by intro V hV; cases hV; exact isUnitary_pauliZ)

/-- The teleportation term as printed has type `1 ⊸ 1`. -/
theorem typing_teleport : Typing Ctx.empty teleport (.lolli (.dens 1) (.dens 1)) := by
  refine Typing.lolliI (Typing.lolliE (A := .meas 2 3) (Split.empty_left _) ?_ ?_)
  · exact typing_bob
  · exact Typing.lolliE (Split.empty_left _) typing_alice (Typing.ax rfl)

/-- The teleportation term with the standard branch order has type `1 ⊸ 1`. -/
theorem typing_teleportStd : Typing Ctx.empty teleportStd (.lolli (.dens 1) (.dens 1)) := by
  refine Typing.lolliI (Typing.lolliE (A := .meas 2 3) (Split.empty_left _) ?_ ?_)
  · exact typing_bobStd
  · exact Typing.lolliE (Split.empty_left _) typing_alice (Typing.ax rfl)

/-- `encode` has type `1 ⊸ 3`. -/
theorem typing_encode : Typing Ctx.empty encode (.lolli (.dens 1) (.dens 3)) := by
  refine Typing.lolliI (Typing.unitary (by decide) isUnitary_enc3 ?_)
  exact Typing.tensor (Split.empty_right _)
    (Typing.tensor (Split.empty_right _) (Typing.ax rfl) typing_beta) typing_beta

lemma typing_corrBranch (x3 x4 x5 : Bool) :
    Typing (Ctx.single (.dens 5)) (corrBranch x3 x4 x5) (.dens 3) := by
  refine Typing.qlet (Split.empty_right _) (Typing.ax rfl) ?_
  have hv : ∀ (b : Bool) (i : Nat), i < 5 →
      Typing (Ctx.consN 5 (some (.dens 1)) Ctx.empty)
        (if b then Term.unitary 1 pauliX (.var i) else .var i) (.dens 1) := by
    intro b i hi
    cases b
    · exact typing_qubit_var hi _
    · exact Typing.unitary (by decide) isUnitary_pauliX (typing_qubit_var hi _)
  dsimp only [corrBranch]
  let Δ := Ctx.consN 5 (some (.dens 1)) Ctx.empty
  let L := splitBy (fun i => decide (i ≠ 4)) Δ
  let R := splitBy (fun i => !decide (i ≠ 4)) Δ
  let LL := splitBy (fun i => decide (i = 2)) L
  let LR := splitBy (fun i => !decide (i = 2)) L
  have hL2 : L 2 = some (.dens 1) := by simp [L, Δ, splitBy, consN_qubit_eq]
  have hL3 : L 3 = some (.dens 1) := by simp [L, Δ, splitBy, consN_qubit_eq]
  have hR4 : R 4 = some (.dens 1) := by simp [R, Δ, splitBy, consN_qubit_eq]
  have hLL2 : LL 2 = some (.dens 1) := by simp [LL, splitBy, hL2]
  have hLR3 : LR 3 = some (.dens 1) := by simp [LR, splitBy, hL3]
  have c3 : ∀ b : Bool, Typing LL (if b then Term.unitary 1 pauliX (.var 2) else .var 2)
      (.dens 1) := by
    intro b; cases b
    · exact Typing.ax hLL2
    · exact Typing.unitary (by decide) isUnitary_pauliX (Typing.ax hLL2)
  have c4 : ∀ b : Bool, Typing LR (if b then Term.unitary 1 pauliX (.var 3) else .var 3)
      (.dens 1) := by
    intro b; cases b
    · exact Typing.ax hLR3
    · exact Typing.unitary (by decide) isUnitary_pauliX (Typing.ax hLR3)
  have c5 : ∀ b : Bool, Typing R (if b then Term.unitary 1 pauliX (.var 4) else .var 4)
      (.dens 1) := by
    intro b; cases b
    · exact Typing.ax hR4
    · exact Typing.unitary (by decide) isUnitary_pauliX (Typing.ax hR4)
  exact Typing.tensor (split_splitBy (fun i => decide (i ≠ 4)) Δ)
    (Typing.tensor (split_splitBy (fun i => decide (i = 2)) L) (c3 x3) (c4 x4)) (c5 x5)

/-- `correct` has type `3 ⊸ 3`. -/
theorem typing_correct : Typing Ctx.empty correct (.lolli (.dens 3) (.dens 3)) := by
  refine Typing.lolliI (Typing.letcase (n := 5) (by decide) ?_ (Typing.meas (n := 5) (by decide)
    (Typing.unitary (n := 5) (by decide) isUnitary_synd5 ?_)))
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> exact typing_corrBranch _ _ _
  · exact Typing.tensor (Split.empty_left _)
      (Typing.tensor (Split.empty_right _) typing_beta typing_beta)
      (Typing.ax (Γ := Ctx.cons (some (.dens 3)) Ctx.empty) (i := 0) rfl)

/-- `decode` has type `3 ⊸ 1`. -/
theorem typing_decode : Typing Ctx.empty decode (.lolli (.dens 3) (.dens 1)) := by
  refine Typing.lolliI (Typing.qlet (Split.empty_right _) ?_ (typing_qubit_var (by decide) _))
  exact Typing.unitary (by decide) isUnitary_dec3 (Typing.ax rfl)

/-- The bit-flip term has type `1 ⊸ 1`. -/
theorem typing_bitflip : Typing Ctx.empty bitflip (.lolli (.dens 1) (.dens 1)) := by
  refine Typing.lolliI (Typing.lolliE (Split.empty_left _) typing_decode ?_)
  exact Typing.lolliE (Split.empty_left _) typing_correct
    (Typing.lolliE (Split.empty_left _) typing_encode (Typing.ax rfl))

end LambdaRhoCirc.Examples
