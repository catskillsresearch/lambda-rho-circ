module

public import LambdaRhoCirc.Semantics.Circuit.Basic

/-!
# Translation from circuits to λρ∘ terms

The translation `ofCircuit` sends a dynamic circuit back to a λρ∘ term.
It is an addition beyond the paper, as is the translation `toCircuit`:
the circuit target comes from the blueprint.
-/

@[expose] public section

open Matrix
open scoped Kronecker Classical

namespace LambdaRhoCirc.Circuit

mutual
  /-- Translation from circuits to λρ∘ terms. -/
  def ofCircuit : Circ → Term
    | .var i => .var i
    | .prep n ρ => .dens n ρ
    | .gate m U c => .unitary m U (ofCircuit c)
    | .tensor c d => .tensor (ofCircuit c) (ofCircuit d)
    | .mix xs => .sum (ofCircuitSum xs)
    | .measureCase m c bs => .letcase m (ofCircuit c) (ofCircuitList bs)
    | .measureTag m c => .meas m (ofCircuit c)
    | .split n c b => .qlet n (ofCircuit c) (ofCircuit b)

  def ofCircuitList : List Circ → List Term
    | [] => []
    | c :: cs => ofCircuit c :: ofCircuitList cs

  def ofCircuitSum : List (ℝ × Circ) → List (ℝ × Term)
    | [] => []
    | p :: ps => (p.1, ofCircuit p.2) :: ofCircuitSum ps
end

/-- Well-formed circuits, with the type of their result. Gate side
conditions match the typing rules of λρ∘; the physical side conditions
on constants are not imposed, as in `WTyping false`. -/
inductive CTyping : Ctx → Circ → Ty → Prop where
  | var {Γ : Ctx} {i : Nat} {A : Ty} : Γ i = some A → CTyping Γ (.var i) A
  | prep {Γ : Ctx} {n : Nat} {ρ : Op n} : CTyping Γ (.prep n ρ) (.dens n)
  | gate {Γ : Ctx} {m n : Nat} {U : Op m} {c : Circ} :
      m ≤ n → IsUnitary U → CTyping Γ c (.dens n) → CTyping Γ (.gate m U c) (.dens n)
  | tensor {Γ : Ctx} {c d : Circ} {n m : Nat} :
      CTyping Γ c (.dens n) → CTyping Γ d (.dens m) → CTyping Γ (.tensor c d) (.dens (n + m))
  | mix {Γ : Ctx} {A : Ty} {xs : List (ℝ × Circ)} :
      xs ≠ [] → (∀ p ∈ xs, CTyping Γ p.2 A) → CTyping Γ (.mix xs) A
  | measureTag {Γ : Ctx} {m n : Nat} {c : Circ} :
      m ≤ n → CTyping Γ c (.dens n) → CTyping Γ (.measureTag m c) (.meas m n)
  | measureCase {Γ : Ctx} {m n : Nat} {c : Circ} {bs : List Circ} {A : Ty} :
      bs.length = 2 ^ m → CTyping Γ c (.meas m n) →
      (∀ d ∈ bs, CTyping (Ctx.single (.dens n)) d A) → CTyping Γ (.measureCase m c bs) A
  | split {Γ : Ctx} {n : Nat} {c b : Circ} {A : Ty} :
      CTyping Γ c (.dens n) → CTyping (Ctx.consN n (some (.dens 1)) Γ) b A →
      CTyping Γ (.split n c b) A

lemma ofCircuitList_length : ∀ bs : List Circ, (ofCircuitList bs).length = bs.length
  | [] => rfl
  | c :: cs => by simp [ofCircuitList, ofCircuitList_length cs]

lemma ofCircuitSum_ne_nil : ∀ {xs : List (ℝ × Circ)}, xs ≠ [] → ofCircuitSum xs ≠ []
  | [], h => (h rfl).elim
  | _ :: _, _ => by simp [ofCircuitSum]

lemma ofCircuitList_mem : ∀ {bs : List Circ} {t : Term}, t ∈ ofCircuitList bs →
    ∃ c ∈ bs, ofCircuit c = t
  | [], _, h => by simp [ofCircuitList] at h
  | c :: cs, t, h => by
    simp only [ofCircuitList, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨c, by simp, rfl⟩
    · obtain ⟨d, hd, rfl⟩ := ofCircuitList_mem h
      exact ⟨d, by simp [hd], rfl⟩

lemma ofCircuitSum_mem : ∀ {xs : List (ℝ × Circ)} {p : ℝ × Term}, p ∈ ofCircuitSum xs →
    ∃ q ∈ xs, (q.1, ofCircuit q.2) = p
  | [], _, h => by simp [ofCircuitSum] at h
  | q :: qs, p, h => by
    simp only [ofCircuitSum, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨q, by simp, rfl⟩
    · obtain ⟨r, hr, rfl⟩ := ofCircuitSum_mem h
      exact ⟨r, by simp [hr], rfl⟩

theorem ofCircuit_typed {Γ : Ctx} {c : Circ} {A : Ty} (h : CTyping Γ c A) :
    Repaired.WTyping false Γ (ofCircuit c) A := by
  induction h with
  | var hi => exact .ax hi
  | prep => exact .densAx (by simp)
  | gate hle hU hc ih => exact .unitary hle hU ih
  | tensor hc hd ihc ihd => exact .tensor ihc ihd
  | mix hne hxs ih =>
      refine .sum (ofCircuitSum_ne_nil hne) (by simp) ?_
      intro p hp
      obtain ⟨q, hq, rfl⟩ := ofCircuitSum_mem hp
      exact Repaired.wtyping_mono (by simp) (ih q hq)
  | measureTag hle hc ih => exact .meas hle ih
  | measureCase hlen hc hbs ihc ihbs =>
      refine .letcase ?_ ?_ ihc
      · rw [ofCircuitList_length]; exact hlen
      · intro t ht
        obtain ⟨d, hd, rfl⟩ := ofCircuitList_mem ht
        exact ihbs d hd
  | split hc hb ihc ihb => exact .qlet ihc ihb


lemma runMix_cons_cons (θ : Repaired.Env) (p q : ℝ × Circ) (qs : List (ℝ × Circ)) :
    Circ.runMix θ (p :: q :: qs) =
      addVal (scaleVal p.1 (Circ.run θ p.2)) (Circ.runMix θ (q :: qs)) := by
  conv_lhs => unfold Circ.runMix

lemma runMix_eq_valMix (θ : Repaired.Env) : ∀ xs : List (ℝ × Circ), xs ≠ [] →
    Circ.runMix θ xs = (valMix (xs.map fun p => (p.1, Circ.run θ p.2))).getD Repaired.defaultVal
  | [], h => (h rfl).elim
  | p :: ps, _ => by
    cases ps with
    | nil => simp [Circ.runMix, valMix]
    | cons q qs =>
      rw [runMix_cons_cons, runMix_eq_valMix θ (q :: qs) (by simp)]
      have hne : (q :: qs).map (fun p => (p.1, Circ.run θ p.2)) ≠ [] := by simp
      cases hv : valMix ((q :: qs).map fun p => (p.1, Circ.run θ p.2)) with
      | none =>
        exfalso
        -- nonempty lists have a mixture
        clear hne
        cases qqs : (q :: qs) with
        | nil => simp at qqs
        | cons r rs =>
          rw [qqs] at hv
          simp only [List.map_cons] at hv
          cases rs with
          | nil => simp [valMix] at hv
          | cons s ss =>
            simp only [List.map_cons] at hv; rw [valMix_cons_cons] at hv
            simp at hv
      | some w =>
        simp only [Option.getD_some]
        simp only [List.map_cons]
        rw [valMix_cons_cons]
        simp only [List.map_cons] at hv; rw [hv]; rfl


lemma summandSem_ofCircuit (θ : Repaired.Env) (A : Ty) : ∀ ys : List (ℝ × Circ),
    Repaired.summandSem θ A (ofCircuitSum ys) =
      ys.map fun p => (p.1, Repaired.Val.proj A (Repaired.denote θ (ofCircuit p.2)))
  | [] => rfl
  | p :: ps => by simp [ofCircuitSum, Repaired.summandSem, summandSem_ofCircuit θ A ps]

lemma denoteSum_eq_valMix {A : Ty} (hA : IsGround A) (θ : Repaired.Env) :
    ∀ xs : List (ℝ × Circ), xs ≠ [] →
    (∀ p ∈ xs, (Repaired.denote θ (ofCircuit p.2)).ty = A) →
    Repaired.denoteSum θ (ofCircuitSum xs) =
      (valMix (xs.map fun p => (p.1, Repaired.denote θ (ofCircuit p.2)))).getD Repaired.defaultVal
  | [], h, _ => (h rfl).elim
  | p :: ps, _, hty => by
    have hp : (Repaired.denote θ (ofCircuit p.2)).ty = A := hty p (by simp)
    have hsameAll : ∀ ys : List (ℝ × Circ),
        (∀ r ∈ ys, (Repaired.denote θ (ofCircuit r.2)).ty = A) →
        Repaired.sameTy θ A (ofCircuitSum ys) = true := by
      intro ys
      induction ys with
      | nil => intro _; rfl
      | cons r rs ihr =>
        intro hy
        simp only [ofCircuitSum, Repaired.sameTy, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hy r (by simp), ihr (fun x hx => hy x (by simp [hx]))⟩
    have hsame := hsameAll ps (fun r hr => hty r (by simp [hr]))
    have hvm := valMix_mk hA ((p :: ps).map fun p => (p.1, Repaired.denote θ (ofCircuit p.2)))
      (by simp) (by
        intro r hr
        simp only [List.mem_map] at hr
        obtain ⟨q, hq, rfl⟩ := hr
        exact hty q hq)
    rw [hvm]
    simp only [Option.getD_some]
    cases ps with
    | nil =>
      simp only [ofCircuitSum, Repaired.denoteSum, Repaired.sameTy, ↓reduceIte]
      rw [hp]
      refine congrArg (Repaired.Val.mk _) ?_
      simp [Repaired.semSum, Repaired.semAdd, Repaired.semZero, Repaired.summandSem]
    | cons q qs =>
      simp only [ofCircuitSum, Repaired.denoteSum]
      rw [hp]
      simp only [ofCircuitSum] at hsame
      rw [hsame]
      simp only [↓reduceIte]
      refine congrArg (Repaired.Val.mk _) ?_
      simp only [List.map_cons, List.map_map, Function.comp_def]
      congr 1
      rw [← ofCircuitSum]
      rw [summandSem_ofCircuit]
      simp


/-- Contexts whose declared types are ground. -/
def CtxGround (Γ : Ctx) : Prop := ∀ i B, Γ i = some B → IsGround B

lemma CtxGround.single (n : Nat) : CtxGround (Ctx.single (.dens n)) := by
  intro i B h
  by_cases hi : i = 0
  · subst hi
    simp [Ctx.single] at h
    subst h
    trivial
  · cases i with
    | zero => exact (hi rfl).elim
    | succ i => simp [Ctx.single, Ctx.cons_succ, Ctx.empty] at h

lemma CtxGround.consN {Γ : Ctx} (h : CtxGround Γ) (n : Nat) :
    CtxGround (Ctx.consN n (some (.dens 1)) Γ) := by
  intro i B hB
  by_cases hi : i < n
  · rw [Ctx.consN_of_lt hi] at hB
    cases hB
    trivial
  · rw [Ctx.consN_of_ge (Nat.le_of_not_lt hi)] at hB
    exact h _ _ hB

/-- The translated term denotes the circuit semantics. -/
theorem ofCircuit_denote {Γ : Ctx} {c : Circ} {A : Ty} (h : CTyping Γ c A)
    (hΓ : CtxGround Γ) (hA : IsGround A) :
    ∀ θ : Repaired.Env, Repaired.Models θ Γ →
    Repaired.denote θ (ofCircuit c) = Circ.run θ c := by
  induction h with
  | var hi => intro θ hθ; rfl
  | prep => intro θ hθ; rfl
  | gate hle hU hc ih =>
      intro θ hθ
      have ht := Repaired.wtyping_denote_typed hθ (ofCircuit_typed hc)
      rw [ih hΓ trivial θ hθ] at ht
      simp only [ofCircuit, Repaired.denote, Circ.run, ih hΓ trivial θ hθ]
      cases hd : Circ.run θ _ with
      | mk ty val =>
        rw [hd] at ht
        simp only at ht
        subst ht
        simp [Repaired.Val.asDens, hle]
  | tensor hc hd ihc ihd =>
      intro θ hθ
      have h1 := Repaired.wtyping_denote_typed hθ (ofCircuit_typed hc)
      have h2 := Repaired.wtyping_denote_typed hθ (ofCircuit_typed hd)
      rw [ihc hΓ trivial θ hθ] at h1
      rw [ihd hΓ trivial θ hθ] at h2
      simp only [ofCircuit, Repaired.denote, Circ.run, ihc hΓ trivial θ hθ, ihd hΓ trivial θ hθ]
      cases e1 : Circ.run θ _ with
      | mk ty1 v1 =>
        cases e2 : Circ.run θ _ with
        | mk ty2 v2 =>
          rw [e1] at h1; rw [e2] at h2
          simp only at h1 h2
          subst h1; subst h2
          simp [Repaired.Val.asDens]
  | @mix Γ A xs hne hxs ih =>
      intro θ hθ
      simp only [ofCircuit, Circ.run]
      have heq : ∀ p ∈ xs, Repaired.denote θ (ofCircuit p.2) = Circ.run θ p.2 :=
        fun p hp => ih p hp hΓ hA θ hθ
      have hty : ∀ p ∈ xs, (Repaired.denote θ (ofCircuit p.2)).ty = A := by
        intro p hp
        rw [heq p hp]
        have := Repaired.wtyping_denote_typed hθ (ofCircuit_typed (hxs p hp))
        rw [heq p hp] at this
        exact this
      rw [show Repaired.denote θ (Term.sum (ofCircuitSum xs)) = Repaired.denoteSum θ (ofCircuitSum xs) from rfl]
      rw [denoteSum_eq_valMix hA θ xs hne hty, runMix_eq_valMix θ xs hne]
      congr 1
      congr 1
      apply List.map_congr_left
      intro p hp
      simp [heq p hp]
  | measureTag hle hc ih =>
      intro θ hθ
      have ht := Repaired.wtyping_denote_typed hθ (ofCircuit_typed hc)
      rw [ih hΓ trivial θ hθ] at ht
      simp only [ofCircuit, Repaired.denote, Circ.run, ih hΓ trivial θ hθ]
      cases hd : Circ.run θ _ with
      | mk ty val =>
        rw [hd] at ht
        simp only at ht
        subst ht
        simp [Repaired.Val.asDens, hle]
  | @measureCase Γ m n c bs A hlen hc hbs ihc ihbs =>
      intro θ hθ
      have hscr := ihc hΓ trivial θ hθ
      have hmodel : ∀ ρ' : Op n,
          Repaired.Models (θ.cons ⟨.dens n, ρ'⟩) (Ctx.single (.dens n)) := fun ρ' =>
        Repaired.Models.cons (fun i C hC => by simp [Ctx.empty] at hC) rfl
      have hswap : List.Forall₂ (fun b c => ∀ ρ' : Op n,
          Circ.run (θ.cons ⟨.dens n, ρ'⟩) c =
            Repaired.denote (θ.cons ⟨.dens n, ρ'⟩) b) (ofCircuitList bs) bs := by
        have key : ∀ ds : List Circ, (∀ e ∈ ds, CTyping (Ctx.single (.dens n)) e A) →
            (∀ e ∈ ds, CtxGround (Ctx.single (.dens n)) → IsGround A →
              ∀ θ' : Repaired.Env, Repaired.Models θ' (Ctx.single (.dens n)) →
              Repaired.denote θ' (ofCircuit e) = Circ.run θ' e) →
            List.Forall₂ (fun b c => ∀ ρ' : Op n,
              Circ.run (θ.cons ⟨.dens n, ρ'⟩) c =
                Repaired.denote (θ.cons ⟨.dens n, ρ'⟩) b) (ofCircuitList ds) ds := by
          intro ds
          induction ds with
          | nil => intro _ _; exact List.Forall₂.nil
          | cons d ds ihd =>
            intro h1 h2
            simp only [ofCircuitList]
            refine List.Forall₂.cons ?_ (ihd (fun e he => h1 e (by simp [he])) (fun e he => h2 e (by simp [he])))
            intro ρ'
            exact (h2 d (by simp) (CtxGround.single n) hA _ (hmodel ρ')).symm
        exact key bs hbs ihbs
      have hne : bs ≠ [] := by
        intro hb; subst hb
        exact (pow_ne_zero m (by decide)) hlen.symm
      have htyb : ∀ bb ∈ ofCircuitList bs, ∀ ρ' : Op n,
          (Repaired.denote (θ.cons ⟨.dens n, ρ'⟩) bb).ty = A := by
        intro bb hbb ρ'
        obtain ⟨d, hd, rfl⟩ := ofCircuitList_mem hbb
        exact Repaired.wtyping_denote_typed (hmodel ρ') (ofCircuit_typed (hbs d hd))
      have hfold : ∀ ρ' : Op n, (branchFold θ m n ρ' bs 0).getD Repaired.defaultVal =
          ⟨A, Repaired.semSum A (Repaired.letcaseBranchVals θ m n A ρ' 0 (ofCircuitList bs))⟩ := by
        intro ρ'
        rw [branchFold_eq hA θ m n ρ' (ofCircuitList bs) bs 0 (by intro h; apply hne; cases bs <;> simp_all [ofCircuitList]) hswap htyb]
        rfl
      have hscrTy := Repaired.wtyping_denote_typed hθ (ofCircuit_typed hc)
      rw [hscr] at hscrTy
      have hbranch : Repaired.branchTy θ n (ofCircuitList bs) = A := by
        cases bs with
        | nil => exact (hne rfl).elim
        | cons d ds =>
          simp only [ofCircuitList, Repaired.branchTy]
          exact Repaired.wtyping_denote_typed (hmodel 0) (ofCircuit_typed (hbs d (by simp)))
      simp only [ofCircuit, Circ.run, Repaired.denote, hscr]
      cases hd : Circ.run θ c with
      | mk ty val =>
        rw [hd] at hscrTy
        simp only at hscrTy
        subst hscrTy
        dsimp only; rw [hbranch]
        cases hs : val.support.toList with
        | nil =>
          have hval : val = 0 := Finsupp.support_eq_empty.mp (by
            simpa using congrArg List.toFinset hs)
          subst hval
          rw [hfold]
          rw [scaleVal_mk hA]
          simp
        | cons ρ ρs =>
          simp only [List.map_cons]
          rw [valMix_mk hA]
          · simp only [Option.getD_some]
            refine congrArg (Repaired.Val.mk A) ?_
            rw [Repaired.semSum_eq_sum]
            simp only [List.map_map, Function.comp_def, hfold, proj_mk_self]
            rw [Finsupp.sum]
            have hnd : (ρ :: ρs).Nodup := hs ▸ Finset.nodup_toList _
            symm
            simp only [List.map_cons, List.map_map, Function.comp_def, proj_mk_self]
            rw [← List.map_cons (f := fun x => val x • Repaired.semSum A (Repaired.letcaseBranchVals θ m n A x 0 (ofCircuitList bs)))]
            rw [← List.sum_toFinset _ hnd, ← hs, Finset.toList_toFinset]
          · simp
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · rw [hfold]
            · obtain ⟨ρ', _, rfl⟩ := List.mem_map.mp hp
              rw [hfold]
  | @split Γ n c b A hc hb ihc ihb =>
      intro θ hθ
      have hs := ihc hΓ trivial θ hθ
      have hsrcTy := Repaired.wtyping_denote_typed hθ (ofCircuit_typed hc)
      rw [hs] at hsrcTy
      simp only [ofCircuit, Repaired.denote, Circ.run, hs]
      cases hd : Circ.run θ c with
      | mk ty val =>
        rw [hd] at hsrcTy
        simp only at hsrcTy
        subst hsrcTy
        simp only [Repaired.Val.asDens, dite_eq_left trivial]
        have hzeros : (List.replicate n (⟨.dens 1, (0 : Op 1)⟩ : Repaired.Val)).length = n := by simp
        have hzty : ∀ v ∈ List.replicate n (⟨.dens 1, (0 : Op 1)⟩ : Repaired.Val), v.ty = .dens 1 := by
          intro v hv; simp at hv; simp [hv]
        have hbodyTyA := Repaired.wtyping_denote_typed (Repaired.Models.consN hθ hzeros hzty) (ofCircuit_typed hb)
        have hmodelF : ∀ p ∈ combinedDecomposition n (castOp (rfl : n = n) val),
            Repaired.Models (θ.consList (p.2.map fun σ => ⟨.dens 1, σ⟩))
              (Ctx.consN n (some (.dens 1)) Γ) := by
          intro p hp
          refine Repaired.Models.consN hθ ?_ ?_
          · simpa using combinedDecomposition_factors_length hp
          · intro v hv
            obtain ⟨σ, _, rfl⟩ := List.mem_map.mp hv
            rfl
        have hrun : ∀ p ∈ combinedDecomposition n (castOp (rfl : n = n) val),
            Repaired.denote (θ.consList (p.2.map fun σ => ⟨.dens 1, σ⟩)) (ofCircuit b) =
              Circ.run (θ.consList (p.2.map fun σ => ⟨.dens 1, σ⟩)) b :=
          fun p hp => ihb (CtxGround.consN hΓ n) hA _ (hmodelF p hp)
        have htyF : ∀ p ∈ combinedDecomposition n (castOp (rfl : n = n) val),
            (Repaired.denote (θ.consList (p.2.map fun σ => ⟨.dens 1, σ⟩)) (ofCircuit b)).ty = A :=
          fun p hp => Repaired.wtyping_denote_typed (hmodelF p hp) (ofCircuit_typed hb)
        rw [hbodyTyA]
        simp only [densMix]
        rw [valMix_mk hA]
        · simp only [Option.getD_some]
          refine congrArg (Repaired.Val.mk A) ?_
          simp only [Repaired.qletSem]
          congr 1
          simp only [List.map_map, Function.comp_def]
          apply List.map_congr_left
          intro p hp
          simp only [← hrun p hp]
        · simpa using combinedDecomposition_ne_nil n (castOp (rfl : n = n) val)
        · intro q hq
          simp only [List.mem_map] at hq
          obtain ⟨p, hp, rfl⟩ := hq
          rw [← hrun p hp]
          exact htyF p hp


mutual
  /-- Structural depth of a circuit. -/
  def Circ.depth : Circ → Nat
    | .var _ => 1
    | .prep _ _ => 1
    | .gate _ _ c => c.depth + 1
    | .tensor c d => max c.depth d.depth + 1
    | .mix xs => Circ.depthSum xs + 1
    | .measureCase _ c bs => max c.depth (Circ.depthList bs) + 1
    | .measureTag _ c => c.depth + 1
    | .split _ c b => max c.depth b.depth + 1
  def Circ.depthList : List Circ → Nat
    | [] => 0
    | c :: cs => max c.depth (Circ.depthList cs) + 1
  def Circ.depthSum : List (ℝ × Circ) → Nat
    | [] => 0
    | p :: ps => max p.2.depth (Circ.depthSum ps) + 1
end

lemma depth_pos (c : Circ) : 1 ≤ c.depth := by
  cases c <;> simp [Circ.depth]


mutual
  /-- Terms produced by `ofCircuit`: no application and no lambda. -/
  def NoHost : Term → Prop
    | .var _ => True
    | .lam _ _ _ => False
    | .app _ _ => False
    | .dens _ _ => True
    | .unitary _ _ t => NoHost t
    | .meas _ t => NoHost t
    | .tensor t r => NoHost t ∧ NoHost r
    | .sum xs => NoHostSum xs
    | .letcase _ s bs => NoHost s ∧ NoHostList bs
    | .qlet _ s b => NoHost s ∧ NoHost b
  def NoHostList : List Term → Prop
    | [] => True
    | t :: ts => NoHost t ∧ NoHostList ts
  def NoHostSum : List (ℝ × Term) → Prop
    | [] => True
    | p :: ps => NoHost p.2 ∧ NoHostSum ps
end

lemma noHost_lists : (∀ bs : List Circ, (∀ c ∈ bs, NoHost (ofCircuit c)) → NoHostList (ofCircuitList bs)) ∧
    (∀ xs : List (ℝ × Circ), (∀ p ∈ xs, NoHost (ofCircuit p.2)) → NoHostSum (ofCircuitSum xs)) := by
  constructor
  · intro bs
    induction bs with
    | nil => intro _; trivial
    | cons c cs ih => intro h; exact ⟨h c (by simp), ih (fun d hd => h d (by simp [hd]))⟩
  · intro xs
    induction xs with
    | nil => intro _; trivial
    | cons p ps ih => intro h; exact ⟨h p (by simp), ih (fun q hq => h q (by simp [hq]))⟩

mutual
lemma noHost_ofCircuit : ∀ c : Circ, NoHost (ofCircuit c)
  | .var _ => trivial
  | .prep _ _ => trivial
  | .gate _ _ c => noHost_ofCircuit c
  | .tensor c d => ⟨noHost_ofCircuit c, noHost_ofCircuit d⟩
  | .mix xs => noHost_ofCircuitSum xs
  | .measureCase _ c bs => ⟨noHost_ofCircuit c, noHost_ofCircuitList bs⟩
  | .measureTag _ c => noHost_ofCircuit c
  | .split _ c b => ⟨noHost_ofCircuit c, noHost_ofCircuit b⟩
lemma noHost_ofCircuitList : ∀ bs : List Circ, NoHostList (ofCircuitList bs)
  | [] => trivial
  | c :: cs => ⟨noHost_ofCircuit c, noHost_ofCircuitList cs⟩
lemma noHost_ofCircuitSum : ∀ xs : List (ℝ × Circ), NoHostSum (ofCircuitSum xs)
  | [] => trivial
  | p :: ps => ⟨noHost_ofCircuit p.2, noHost_ofCircuitSum ps⟩
end


mutual
theorem toCircuit_mono : ∀ fuel fuel', fuel ≤ fuel' →
    ∀ t c, NoHost t → toCircuit fuel t = some c → toCircuit fuel' t = some c := by
  intro fuel
  induction fuel with
  | zero =>
    intro fuel' _ t c _ h
    simp [toCircuit] at h
  | succ fuel ih =>
    intro fuel' hle t c hnh h
    obtain ⟨f', rfl⟩ : ∃ f', fuel' = f' + 1 := by
      cases fuel' with
      | zero => omega
      | succ f' => exact ⟨f', rfl⟩
    have hle' : fuel ≤ f' := by omega
    cases t with
    | var i => simpa [toCircuit] using h
    | lam A B b => exact hnh.elim
    | app f a => exact hnh.elim
    | dens n ρ => simpa [toCircuit] using h
    | unitary m U u =>
      simp only [toCircuit] at h ⊢
      obtain ⟨c0, hc0, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [ih f' hle' u c0 hnh hc0]
    | meas m u =>
      simp only [toCircuit] at h ⊢
      obtain ⟨c0, hc0, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [ih f' hle' u c0 hnh hc0]
    | tensor u r =>
      simp only [toCircuit] at h ⊢
      cases hu : toCircuit fuel u with
      | none => simp [hu] at h
      | some c1 =>
        cases hr : toCircuit fuel r with
        | none => simp [hu, hr] at h
        | some c2 =>
          simp [hu, hr] at h
          subst h
          rw [ih f' hle' u c1 hnh.1 hu, ih f' hle' r c2 hnh.2 hr]
    | sum xs =>
      simp only [toCircuit] at h ⊢
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [toCircuitSum_mono fuel f' hle' xs cs hnh hcs]
    | letcase m s bs =>
      simp only [toCircuit] at h ⊢
      cases hs : toCircuit fuel s with
      | none => simp [hs] at h
      | some c1 =>
        cases hb : toCircuitBranches fuel bs with
        | none => simp [hs, hb] at h
        | some cs =>
          simp [hs, hb] at h
          subst h
          rw [ih f' hle' s c1 hnh.1 hs, toCircuitBranches_mono fuel f' hle' bs cs hnh.2 hb]
    | qlet n s b =>
      simp only [toCircuit] at h ⊢
      cases hs : toCircuit fuel s with
      | none => simp [hs] at h
      | some c1 =>
        cases hb : toCircuit fuel b with
        | none => simp [hs, hb] at h
        | some c2 =>
          simp [hs, hb] at h
          subst h
          rw [ih f' hle' s c1 hnh.1 hs, ih f' hle' b c2 hnh.2 hb]

theorem toCircuitSum_mono : ∀ fuel fuel', fuel ≤ fuel' →
    ∀ xs cs, NoHostSum xs → toCircuitSum fuel xs = some cs → toCircuitSum fuel' xs = some cs := by
  intro fuel
  induction fuel with
  | zero =>
    intro fuel' hle xs cs hnh h
    cases xs with
    | nil => simpa [toCircuitSum] using h
    | cons p ps => simp [toCircuitSum] at h
  | succ fuel ih =>
    intro fuel' hle xs cs hnh h
    cases xs with
    | nil => simpa [toCircuitSum] using h
    | cons p ps =>
      obtain ⟨f', rfl⟩ : ∃ f', fuel' = f' + 1 := by
        cases fuel' with
        | zero => omega
        | succ f' => exact ⟨f', rfl⟩
      have hle' : fuel ≤ f' := by omega
      simp only [toCircuitSum] at h ⊢
      cases hc : toCircuit fuel p.2 with
      | none => simp [hc] at h
      | some c =>
        cases hs : toCircuitSum fuel ps with
        | none => simp [hc, hs] at h
        | some cs' =>
          simp [hc, hs] at h
          subst h
          rw [toCircuit_mono fuel f' hle' p.2 c hnh.1 hc, ih f' hle' ps cs' hnh.2 hs]

theorem toCircuitBranches_mono : ∀ fuel fuel', fuel ≤ fuel' →
    ∀ bs cs, NoHostList bs → toCircuitBranches fuel bs = some cs → toCircuitBranches fuel' bs = some cs := by
  intro fuel
  induction fuel with
  | zero =>
    intro fuel' hle bs cs hnh h
    cases bs with
    | nil => simpa [toCircuitBranches] using h
    | cons b bs => simp [toCircuitBranches] at h
  | succ fuel ih =>
    intro fuel' hle bs cs hnh h
    cases bs with
    | nil => simpa [toCircuitBranches] using h
    | cons b bs =>
      obtain ⟨f', rfl⟩ : ∃ f', fuel' = f' + 1 := by
        cases fuel' with
        | zero => omega
        | succ f' => exact ⟨f', rfl⟩
      have hle' : fuel ≤ f' := by omega
      simp only [toCircuitBranches] at h ⊢
      cases hc : toCircuit fuel b with
      | none => simp [hc] at h
      | some c =>
        cases hs : toCircuitBranches fuel bs with
        | none => simp [hc, hs] at h
        | some cs' =>
          simp [hc, hs] at h
          subst h
          rw [toCircuit_mono fuel f' hle' b c hnh.1 hc, ih f' hle' bs cs' hnh.2 hs]
end

/-- Translating a well-formed circuit to a term and back returns a circuit
with the same semantics, given enough fuel. -/
theorem toCircuit_ofCircuit : ∀ (fuel : Nat) (c : Circ), c.depth < fuel →
    ∀ Γ A, CTyping Γ c A →
    ∃ c', toCircuit fuel (ofCircuit c) = some c' ∧ ∀ θ, Circ.run θ c' = Circ.run θ c := by
  intro fuel
  induction fuel with
  | zero =>
    intro c hf
    have := depth_pos c
    omega
  | succ fuel ih =>
    intro c hf Γ A ht
    cases c with
    | var i => exact ⟨.var i, by simp [ofCircuit, toCircuit], fun θ => rfl⟩
    | prep n ρ => exact ⟨.prep n ρ, by simp [ofCircuit, toCircuit], fun θ => rfl⟩
    | gate m U c =>
      cases ht with
      | gate hle hU hc =>
        obtain ⟨c', hc', hrun⟩ := ih c (by simp [Circ.depth] at hf; omega) _ _ hc
        refine ⟨.gate m U c', ?_, ?_⟩
        · simp [ofCircuit, toCircuit, hc']
        · intro θ; simp only [Circ.run, hrun θ]
    | tensor c d =>
      cases ht with
      | tensor hc hd =>
        obtain ⟨c', hc', hrc⟩ := ih c (by simp [Circ.depth] at hf; omega) _ _ hc
        obtain ⟨d', hd', hrd⟩ := ih d (by simp [Circ.depth] at hf; omega) _ _ hd
        refine ⟨.tensor c' d', ?_, ?_⟩
        · simp [ofCircuit, toCircuit, hc', hd']
        · intro θ; simp only [Circ.run, hrc θ, hrd θ]
    | measureTag m c =>
      cases ht with
      | measureTag hle hc =>
        obtain ⟨c', hc', hrun⟩ := ih c (by simp [Circ.depth] at hf; omega) _ _ hc
        refine ⟨.measureTag m c', ?_, ?_⟩
        · simp [ofCircuit, toCircuit, hc']
        · intro θ; simp only [Circ.run, hrun θ]
    | split n c b =>
      cases ht with
      | split hc hb =>
        obtain ⟨c', hc', hrc⟩ := ih c (by simp [Circ.depth] at hf; omega) _ _ hc
        obtain ⟨b', hb', hrb⟩ := ih b (by simp [Circ.depth] at hf; omega) _ _ hb
        refine ⟨.split n c' b', ?_, ?_⟩
        · simp [ofCircuit, toCircuit, hc', hb']
        · intro θ
          simp only [Circ.run, hrc θ]
          congr 1
          funext n' ρ
          split_ifs with h1 h2
          · simp only [densMix]
            congr 1
            congr 1; apply List.map_congr_left
            intro p hp
            simp [hrb]
          · rfl
    | mix xs =>
      cases ht with
      | mix hne hxs =>
        have hsum : ∀ ys : List (ℝ × Circ), Circ.depthSum ys < fuel + 1 →
            (∀ p ∈ ys, ∃ Γ A, CTyping Γ p.2 A) →
            ∃ cs, toCircuitSum (fuel + 1) (ofCircuitSum ys) = some cs ∧
              List.Forall₂ (fun p q => p.1 = q.1 ∧ ∀ θ, Circ.run θ p.2 = Circ.run θ q.2) cs ys := by
          intro ys
          induction ys with
          | nil =>
            intro _ _
            exact ⟨[], by simp [ofCircuitSum, toCircuitSum], List.Forall₂.nil⟩
          | cons p ps ihps =>
            intro hd hty
            obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := by
              rcases fuel with _ | f
              · have : 1 ≤ Circ.depthSum (p :: ps) := by
                  simp only [Circ.depthSum]
                  exact le_trans (depth_pos p.2) (le_max_left _ _)
                omega
              · exact ⟨f, rfl⟩
            obtain ⟨Γp, Ap, htp⟩ := hty p (by simp)
            obtain ⟨c', hc', hrc⟩ := ih p.2 (by
              simp [Circ.depthSum] at hd; omega) _ _ htp
            obtain ⟨cs, hcs, hrel⟩ := ihps (by
              simp [Circ.depthSum] at hd; omega) (fun q hq => hty q (by simp [hq]))
            refine ⟨(p.1, c') :: cs, ?_, ?_⟩
            · simp [ofCircuitSum, toCircuitSum, hc']
              convert hcs
            · exact List.Forall₂.cons ⟨rfl, hrc⟩ hrel
        obtain ⟨cs, hcs, hrel⟩ := hsum xs (by simp [Circ.depth] at hf; omega)
          (fun p hp => ⟨Γ, A, hxs p hp⟩)
        refine ⟨.mix cs, ?_, ?_⟩
        · simp [ofCircuit, toCircuit, hcs]
        · intro θ
          simp only [Circ.run]
          apply runMix_congr
          exact hrel.imp (fun p q hpq => ⟨hpq.1, hpq.2 θ⟩)
    | measureCase m c bs => sorry

end LambdaRhoCirc.Circuit
