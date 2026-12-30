module

public import LambdaRhoCirc.Examples.Typing
public import LambdaRhoCirc.Semantics.Repaired.Soundness
public import LambdaRhoCirc.Quantum.PauliProp

/-!
# Correctness of the Section 6 examples (addition)

Section 6 of arXiv:2608.29380 states typing claims only. This module adds
correctness statements under the repaired semantics of
`LambdaRhoCirc.Repaired`.
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexConjugate

namespace LambdaRhoCirc.Examples

open LambdaRhoCirc.Repaired

/-- Trace out the first two qubits of a three-qubit operator. -/
noncomputable def traceTwo (ρ : Op 3) : Op 1 :=
  partialTrace1 (partialTrace1 ρ)

/-- The third factor of a three-element factor list. -/
def third (fs : List (Op 1)) : Op 1 := fs.getD 2 0

lemma third_combinedFactors (s : Fin 3 → Pauli) (ls : Fin 3 → Fin 2) :
    third (combinedFactors 3 s ls) = pauliProj (s 2) (ls 2) := by
  simp [third, combinedFactors, List.getD]

lemma traceTwo_projStringOp (s : Fin 3 → Pauli) (ls : Fin 3 → Fin 2) :
    traceTwo (projStringOp 3 s ls) = pauliProj (s 2) (ls 2) := by
  have hs : s = Fin.cons (s 0) (Fin.cons (s 1) (Fin.cons (s 2) Fin.elim0)) := by
    funext k; fin_cases k <;> rfl
  have hl : ls = Fin.cons (ls 0) (Fin.cons (ls 1) (Fin.cons (ls 2) Fin.elim0)) := by
    funext k; fin_cases k <;> rfl
  unfold traceTwo
  conv_lhs => rw [hs, hl]
  rw [partialTrace1_projStringOp, partialTrace1_projStringOp]
  simp only [projStringOp, kronFun, Fin.cons_zero]
  have key : ∀ k : Qubit 1, ((prodIndexEquiv 1 0).symm k).1 = k := by decide
  ext i j
  simp [castSuccOp, castOp, kronOp, Matrix.one_apply, key]
  intro h
  exact absurd (qubit_zero_eq _ _) h


lemma traceTwo_add (A B : Op 3) : traceTwo (A + B) = traceTwo A + traceTwo B := by
  simp [traceTwo, partialTrace1_add]

lemma traceTwo_smul (c : ℂ) (A : Op 3) : traceTwo (c • A) = c • traceTwo A := by
  simp [traceTwo, partialTrace1_smul]

lemma traceTwo_sum {ι : Type*} [Fintype ι] (f : ι → Op 3) :
    traceTwo (∑ x, f x) = ∑ x, traceTwo (f x) := by
  simp [traceTwo, partialTrace1_sum]

lemma traceTwo_list_sum (xs : List (Op 3)) : traceTwo xs.sum = (xs.map traceTwo).sum := by
  induction xs with
  | nil =>
      simp only [List.sum_nil, List.map_nil]
      ext i j
      simp [traceTwo, partialTrace1_apply]
  | cons a as ih => simp [List.sum_cons, traceTwo_add, ih]

/-- Tracing out the first two qubits of the reconstruction recovers the
weighted sum of the third factors. -/
lemma traceTwo_reconstructed (ρ : Op 3) :
    traceTwo (reconstructed 3 ρ) =
      (((combinedDecomposition 3 ρ).map fun p => (p.1 : ℂ) • third p.2).sum) := by
  unfold reconstructed
  rw [traceTwo_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  simp only [Function.comp_apply]
  rw [traceTwo_smul]
  congr 1
  have hmem : p ∈ combinedDecomposition 3 ρ := hp
  simp only [combinedDecomposition, List.mem_flatMap, List.mem_map] at hmem
  obtain ⟨s, _hs, ls, _hls, rfl⟩ := hmem
  simp only
  rw [combinedMatrix_factors, traceTwo_projStringOp, third_combinedFactors]


lemma castOp_rfl {n : Nat} (A : Op n) : castOp (rfl : n = n) A = A := rfl

/-- Looking up index `2` in an environment extended by three qubit values. -/ 
lemma consList_three_two (θ : Repaired.Env) (a b c : Op 1) :
    Repaired.Env.consList [⟨.dens 1, a⟩, ⟨.dens 1, b⟩, ⟨.dens 1, c⟩] θ 2 = ⟨.dens 1, c⟩ := by
  rw [Repaired.Env.consList_lt (by simp)]
  rfl

lemma combinedFactors_three (s : Fin 3 → Pauli) (ls : Fin 3 → Fin 2) :
    combinedFactors 3 s ls =
      [pauliProj (s 0) (ls 0), pauliProj (s 1) (ls 1), pauliProj (s 2) (ls 2)] := by
  simp [combinedFactors, List.ofFn_succ]

lemma mem_combinedDecomposition_three {ρ : Op 3} {p : ℝ × List (Op 1)}
    (hp : p ∈ combinedDecomposition 3 ρ) :
    ∃ s ls, p.2 = combinedFactors 3 s ls := by
  simp only [combinedDecomposition, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨s, _, ls, _, rfl⟩ := hp
  exact ⟨s, ls, rfl⟩

/-- `let q^⊗3 = ρ in q₃` denotes the trace of `ρ` over the first two qubits. -/
theorem denote_qlet_third (θ : Repaired.Env) (ρ : Op 3) (hρ : ρ.IsHermitian) :
    Repaired.denote θ (.qlet 3 (.dens 3 ρ) (.var 2)) = ⟨.dens 1, traceTwo ρ⟩ := by
  simp only [Repaired.denote, Repaired.Val.asDens, dite_true, castOp_rfl]
  have hty : (Repaired.Env.consList (List.replicate 3 (⟨.dens 1, (0 : Op 1)⟩ : Repaired.Val)) θ 2).ty
      = .dens 1 := by
    rw [Repaired.Env.consList_lt (by simp)]
    rfl
  rw [hty]
  congr 1
  unfold Repaired.qletSem
  rw [Repaired.semSum_eq_sum]
  have hsum : (List.map (fun p => p.1 • p.2)
        (List.map
          (fun p =>
            (p.1,
              (fun fs =>
                  Repaired.Val.proj (Ty.dens 1)
                    (Repaired.Env.consList (List.map (fun σ => { ty := Ty.dens 1, val := σ }) fs) θ 2))
                p.2))
          (combinedDecomposition 3 ρ))).sum =
      ((combinedDecomposition 3 ρ).map fun p => (p.1 : ℂ) • third p.2).sum := by
    simp only [List.map_map]
    refine congrArg List.sum (List.map_congr_left ?_)
    intro p hp

    obtain ⟨s, ls, hfs⟩ := mem_combinedDecomposition_three hp
    simp only [Function.comp_apply, hfs, combinedFactors_three, List.map_cons, List.map_nil]
    erw [consList_three_two]
    simp only [Repaired.Val.proj, dite_true, third]
    rfl
  exact hsum.trans (by rw [← traceTwo_reconstructed, reconstructed_eq 3 hρ])

lemma padRight_one {U : Op 1} (h : 1 ≤ 1) : padRight h U = U := by
  have key : ∀ k : Qubit 1, ((prodIndexEquiv 1 0).symm k).1 = k := by decide
  ext i j
  simp [padRight, castOp, kronOp, idOp, Matrix.one_apply, key]
  intro hne
  exact absurd (qubit_zero_eq _ _) hne

/-- The correction applied by a Bob branch to the third qubit. -/
noncomputable def branchOp : Option (Op 1) → Option (Op 1) → Op 1
  | none, none => 1
  | none, some U => U
  | some V, none => V
  | some V, some U => V * U

lemma denote_branch_body (θ : Repaired.Env) (a b c : Op 1) (pre U : Option (Op 1)) :
    Repaired.denote (Repaired.Env.consList [⟨.dens 1, a⟩, ⟨.dens 1, b⟩, ⟨.dens 1, c⟩] θ)
      (match pre, U with
        | none, none => (.var 2 : Term)
        | none, some W => .unitary 1 W (.var 2)
        | some V, none => .unitary 1 V (.var 2)
        | some V, some W => .unitary 1 V (.unitary 1 W (.var 2))) =
      ⟨.dens 1, evolve (branchOp pre U) c⟩ := by
  have hget := consList_three_two θ a b c
  cases pre <;> cases U <;>
    simp [Repaired.denote, Repaired.Val.asDens, hget, padRight_one, branchOp, evolve,
      Matrix.mul_assoc, Matrix.conjTranspose_mul]


lemma evolve_add (U A B : Op 1) : evolve U (A + B) = evolve U A + evolve U B := by
  simp [evolve, Matrix.mul_add, Matrix.add_mul]

lemma evolve_smul (U : Op 1) (c : ℂ) (A : Op 1) : evolve U (c • A) = c • evolve U A := by
  simp [evolve]

lemma evolve_list_sum (U : Op 1) (xs : List (Op 1)) :
    evolve U xs.sum = (xs.map (evolve U)).sum := by
  induction xs with
  | nil => simp [evolve]
  | cons a as ih => simp [List.sum_cons, evolve_add, ih]

lemma bobBranch_eq (pre U : Option (Op 1)) :
    bobBranch pre U =
      .qlet 3 (.var 0)
        (match pre, U with
        | none, none => (.var 2 : Term)
        | none, some W => .unitary 1 W (.var 2)
        | some V, none => .unitary 1 V (.var 2)
        | some V, some W => .unitary 1 V (.unitary 1 W (.var 2))) := by
  cases pre <;> cases U <;> rfl

/-- A Bob branch denotes the corrected trace of its bound variable over the
first two qubits. -/
theorem denote_bobBranch (θ : Repaired.Env) (ρ : Op 3) (hρ : ρ.IsHermitian)
    (pre U : Option (Op 1)) :
    Repaired.denote (θ.cons ⟨.dens 3, ρ⟩) (bobBranch pre U) =
      ⟨.dens 1, evolve (branchOp pre U) (traceTwo ρ)⟩ := by
  rw [bobBranch_eq]
  simp only [Repaired.denote, Repaired.Val.asDens, dite_true, castOp_rfl,
    Repaired.Env.cons_zero]
  have hty : (Repaired.denote
      (Repaired.Env.consList (List.replicate 3 (⟨.dens 1, (0 : Op 1)⟩ : Repaired.Val))
        (θ.cons ⟨.dens 3, ρ⟩))
      (match pre, U with
        | none, none => (.var 2 : Term)
        | none, some W => .unitary 1 W (.var 2)
        | some V, none => .unitary 1 V (.var 2)
        | some V, some W => .unitary 1 V (.unitary 1 W (.var 2)))).ty = .dens 1 := by
    have h0 : Repaired.Env.consList (List.replicate 3 (⟨.dens 1, (0 : Op 1)⟩ : Repaired.Val))
        (θ.cons ⟨.dens 3, ρ⟩) =
        Repaired.Env.consList [⟨.dens 1, 0⟩, ⟨.dens 1, 0⟩, ⟨.dens 1, 0⟩] (θ.cons ⟨.dens 3, ρ⟩) := rfl
    rw [h0, denote_branch_body]
  rw [hty]
  congr 1
  unfold Repaired.qletSem
  rw [Repaired.semSum_eq_sum]
  have hsum : (List.map (fun p => p.1 • p.2)
      (List.map (fun p => (p.1, Repaired.Val.proj (Ty.dens 1)
        (Repaired.denote
          (Repaired.Env.consList (List.map (fun σ => (⟨.dens 1, σ⟩ : Repaired.Val)) p.2)
            (θ.cons ⟨.dens 3, ρ⟩))
          (match pre, U with
            | none, none => (.var 2 : Term)
            | none, some W => .unitary 1 W (.var 2)
            | some V, none => .unitary 1 V (.var 2)
            | some V, some W => .unitary 1 V (.unitary 1 W (.var 2))))))
        (combinedDecomposition 3 ρ))).sum =
      evolve (branchOp pre U) (((combinedDecomposition 3 ρ).map fun p => (p.1 : ℂ) • third p.2).sum) := by
    rw [evolve_list_sum]
    simp only [List.map_map]
    refine congrArg List.sum (List.map_congr_left ?_)
    intro p hp
    obtain ⟨s, ls, hfs⟩ := mem_combinedDecomposition_three hp
    simp only [Function.comp_apply, hfs, combinedFactors_three, List.map_cons, List.map_nil]
    rw [denote_branch_body]
    simp only [Repaired.Val.proj, dite_true]
    rw [real_smul_op, evolve_smul]
    simp [third]
  rw [hsum, ← traceTwo_reconstructed, reconstructed_eq 3 hρ]


/-- The state prepared by Alice on input `ρ`, before the measurement. -/
lemma one_le_three : 1 ≤ 3 := by decide
lemma two_le_three : 2 ≤ 3 := by decide

noncomputable def aliceState (ρ : Op 1) : Op 3 :=
  evolve (padRight one_le_three hadamard)
    (evolve (padRight two_le_three cnot) (kronOp ρ bell00))

lemma branchTy_bob (θ : Repaired.Env) (bs : List Term) (pre U : Option (Op 1))
    (rest : List Term) (hb : bs = bobBranch pre U :: rest) :
    Repaired.branchTy θ 3 bs = .dens 1 := by
  subst hb
  simp only [Repaired.branchTy]
  rw [denote_bobBranch _ _ (by simp)]

/-- The branches of `bobStd`. -/
noncomputable def bobStdBranches : List Term :=
  [bobBranch none none, bobBranch none (some pauliX),
   bobBranch none (some pauliZ), bobBranch (some pauliX) (some pauliZ)]

/-- The branches of `bob`, as printed. -/
noncomputable def bobBranches : List Term :=
  [bobBranch none none, bobBranch none (some pauliZ),
   bobBranch none (some pauliX), bobBranch (some pauliX) (some pauliZ)]

theorem denote_teleportStd_app (ρ : Op 1)
    (hH : ∀ i : Fin (2 ^ 2), (postMeas (padProj 2 3 i) (aliceState ρ)).IsHermitian) :
    Repaired.denote Repaired.Env.empty (.app teleportStd (.dens 1 ρ)) =
      ⟨.dens 1, Repaired.letcaseSem Repaired.Env.empty 2 3 (.dens 1)
        (Finsupp.single (aliceState ρ) 1) bobStdBranches⟩ := by
  have hscr : Repaired.denote Repaired.Env.empty (.meas 2 (.dens 3 (aliceState ρ))) =
      ⟨.meas 2 3, Finsupp.single (aliceState ρ) 1⟩ := Repaired.denote_meas_dens (by decide) _
  have hlc := Repaired.denote_letcase_of_meas (θ := Repaired.Env.empty) (m := 2) (n := 3)
    (branches := bobStdBranches) hscr (branchTy_bob _ _ none none _ rfl)
  rw [← hlc]
  simp [teleportStd, bobStd, Repaired.denote, Repaired.Val.apply, Repaired.Val.proj,
    Repaired.Val.asDens, Repaired.Env.cons_zero, alice, beta00, aliceState]
  have hb := branchTy_bob (Repaired.Env.cons
      (⟨.meas 2 3, Finsupp.single (aliceState ρ) 1⟩ : Repaired.Val)
      (Repaired.Env.cons ⟨.dens 1, ρ⟩ Repaired.Env.empty)) bobStdBranches none none _ rfl
  have hb0 := branchTy_bob Repaired.Env.empty bobStdBranches none none _ rfl
  simp only [bobStdBranches] at hb hb0 ⊢
  rw [hb0]
  simp only [aliceState] at hb
  refine And.intro rfl ?_
  apply heq_of_eq
  let θ' := Repaired.Env.cons (⟨.meas 2 3, Finsupp.single (aliceState ρ) 1⟩ : Repaired.Val)
      (Repaired.Env.cons ⟨.dens 1, ρ⟩ Repaired.Env.empty)
  have hb' : Repaired.branchTy θ' 3 bobStdBranches = .dens 1 := hb
  show (if h : Repaired.branchTy θ' 3 bobStdBranches = .dens 1 then
      Repaired.semSum (Repaired.branchTy θ' 3 bobStdBranches)
        (Repaired.letcaseBranchVals θ' 2 3 (Repaired.branchTy θ' 3 bobStdBranches) (aliceState ρ) 0
          bobStdBranches)
    else Repaired.semZero _) = _
  rw [dite_eq_left hb']
  have key : ∀ (bt : Ty) (h : bt = .dens 1)
      (L : (A : Ty) → List (ℝ × Repaired.Sem A)),
      HEq (Repaired.semSum bt (L bt)) (Repaired.semSum (.dens 1) (L (.dens 1))) := by
    intro bt h L
    subst h
    rfl
  have := key _ hb' (fun A => Repaired.letcaseBranchVals θ' 2 3 A (aliceState ρ) 0 bobStdBranches)
  apply eq_of_heq
  refine this.trans ?_
  apply heq_of_eq
  refine congrArg (Repaired.semSum (.dens 1)) ?_
  simp only [bobStdBranches, Repaired.letcaseBranchVals]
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

/-- The weighted sum of the four corrected Bob branches. -/
noncomputable def bobStdValue (ρ : Op 1) : Op 1 :=
  bornProb (padProj 2 3 ⟨0, by decide⟩) (aliceState ρ) •
      evolve (branchOp none none) (traceTwo (postMeas (padProj 2 3 ⟨0, by decide⟩) (aliceState ρ))) +
  bornProb (padProj 2 3 ⟨1, by decide⟩) (aliceState ρ) •
      evolve (branchOp none (some pauliX)) (traceTwo (postMeas (padProj 2 3 ⟨1, by decide⟩) (aliceState ρ))) +
  bornProb (padProj 2 3 ⟨2, by decide⟩) (aliceState ρ) •
      evolve (branchOp none (some pauliZ)) (traceTwo (postMeas (padProj 2 3 ⟨2, by decide⟩) (aliceState ρ))) +
  bornProb (padProj 2 3 ⟨3, by decide⟩) (aliceState ρ) •
      evolve (branchOp (some pauliX) (some pauliZ))
        (traceTwo (postMeas (padProj 2 3 ⟨3, by decide⟩) (aliceState ρ)))


theorem teleportStd_value (ρ : Op 1)
    (hH : ∀ i : Fin (2 ^ 2), (postMeas (padProj 2 3 i) (aliceState ρ)).IsHermitian) :
    Repaired.denote Repaired.Env.empty (.app teleportStd (.dens 1 ρ)) =
      ⟨.dens 1, bobStdValue ρ⟩ := by
  rw [denote_teleportStd_app ρ hH]
  congr 1
  unfold Repaired.letcaseSem
  rw [Finsupp.sum_single_index]
  · unfold Repaired.clause
    rw [one_smul]
    rw [Repaired.semSum_eq_sum]
    simp only [bobStdBranches, Repaired.letcaseBranchVals]
    have hbden : ∀ (θ : Repaired.Env) (σ : Op 3) (pre U : Option (Op 1)), σ.IsHermitian →
        (Repaired.denote (θ.cons ⟨.dens 3, σ⟩) (bobBranch pre U)).proj (.dens 1) =
          evolve (branchOp pre U) (traceTwo σ) := by
      intro θ σ pre U hσ
      rw [denote_bobBranch θ σ hσ]
      simp [Repaired.Val.proj]
    rw [hbden Repaired.Env.empty _ none none (hH _), hbden Repaired.Env.empty _ none (some pauliX) (hH _),
      hbden Repaired.Env.empty _ none (some pauliZ) (hH _),
      hbden Repaired.Env.empty _ (some pauliX) (some pauliZ) (hH _)]
    simp [bobStdValue, List.map]
    abel
  · simp [Repaired.clause]

end LambdaRhoCirc.Examples
