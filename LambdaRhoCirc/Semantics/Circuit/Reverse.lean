module

public import LambdaRhoCirc.Semantics.Circuit.Basic
public import LambdaRhoCirc.Semantics.SubjectReduction
public import LambdaRhoCirc.Semantics.Repaired.Soundness

/-!
# Translation from circuits to λρ∘ terms

The translation `ofCircuit` sends a dynamic circuit back to a λρ∘ term.
It is an addition beyond the paper, as is the translation `toCircuit`:
the circuit target comes from the blueprint.
-/

@[expose] public section

open Matrix
open scoped Kronecker Classical ComplexOrder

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


def MonoC (fuel : Nat) : Prop :=
  ∀ fuel', fuel ≤ fuel' → ∀ t c, NoHost t → toCircuit fuel t = some c → toCircuit fuel' t = some c

def MonoS (fuel : Nat) : Prop :=
  ∀ fuel', fuel ≤ fuel' → ∀ xs cs, NoHostSum xs → toCircuitSum fuel xs = some cs →
    toCircuitSum fuel' xs = some cs

def MonoB (fuel : Nat) : Prop :=
  ∀ fuel', fuel ≤ fuel' → ∀ bs cs, NoHostList bs → toCircuitBranches fuel bs = some cs →
    toCircuitBranches fuel' bs = some cs

theorem mono_bundle : ∀ fuel, MonoC fuel ∧ MonoS fuel ∧ MonoB fuel := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro fuel' _ t c _ h; simp [toCircuit] at h
    · intro fuel' _ xs cs _ h
      cases xs with
      | nil => simpa [toCircuitSum] using h
      | cons p ps => simp [toCircuitSum] at h
    · intro fuel' _ bs cs _ h
      cases bs with
      | nil => simpa [toCircuitBranches] using h
      | cons b bs => simp [toCircuitBranches] at h
  | succ fuel ih =>
    obtain ⟨ihC, ihS, ihB⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro fuel' hle t c hnh h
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
        rw [ihC f' hle' u c0 hnh hc0]
        rfl
      | meas m u =>
        simp only [toCircuit] at h ⊢
        obtain ⟨c0, hc0, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [ihC f' hle' u c0 hnh hc0]
        rfl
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
            rw [ihC f' hle' u c1 hnh.1 hu, ihC f' hle' r c2 hnh.2 hr]
      | sum xs =>
        simp only [toCircuit] at h ⊢
        obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [ihS f' hle' xs cs hnh hcs]
        rfl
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
            rw [ihC f' hle' s c1 hnh.1 hs, ihB f' hle' bs cs hnh.2 hb]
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
            rw [ihC f' hle' s c1 hnh.1 hs, ihC f' hle' b c2 hnh.2 hb]
    · intro fuel' hle xs cs hnh h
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
            rw [ihC f' hle' p.2 c hnh.1 hc, ihS f' hle' ps cs' hnh.2 hs]
    · intro fuel' hle bs cs hnh h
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
            rw [ihC f' hle' b c hnh.1 hc, ihB f' hle' bs cs' hnh.2 hs]

theorem toCircuit_mono (fuel : Nat) : MonoC fuel := (mono_bundle fuel).1
theorem toCircuitSum_mono (fuel : Nat) : MonoS fuel := (mono_bundle fuel).2.1
theorem toCircuitBranches_mono (fuel : Nat) : MonoB fuel := (mono_bundle fuel).2.2


lemma runMix_cons_cons' (θ : Repaired.Env) (p q : ℝ × Circ) (qs : List (ℝ × Circ)) :
    Circ.runMix θ (p :: q :: qs) =
      addVal (scaleVal p.1 (Circ.run θ p.2)) (Circ.runMix θ (q :: qs)) := runMix_cons_cons θ p q qs

lemma runMix_congr (θ : Repaired.Env) : ∀ (xs ys : List (ℝ × Circ)),
    List.Forall₂ (fun p q => p.1 = q.1 ∧ Circ.run θ p.2 = Circ.run θ q.2) xs ys →
    Circ.runMix θ xs = Circ.runMix θ ys
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | p :: ps, q :: qs, h => by
    cases h with
    | cons hpq htl =>
      cases ps with
      | nil =>
        cases qs with
        | nil => simp [Circ.runMix, hpq.1, hpq.2]
        | cons _ _ => cases htl
      | cons r rs =>
        cases qs with
        | nil => cases htl
        | cons s ss =>
          rw [runMix_cons_cons, runMix_cons_cons, hpq.1, hpq.2]
          rw [runMix_congr θ (r :: rs) (s :: ss) htl]


lemma branchFold_congr (θ : Repaired.Env) (m n : Nat) (ρ : Op n) :
    ∀ (cs ds : List Circ) (i : Nat),
    List.Forall₂ (fun d e => ∀ θ', Circ.run θ' d = Circ.run θ' e) cs ds →
    branchFold θ m n ρ cs i = branchFold θ m n ρ ds i
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | c :: cs, d :: ds, i, h => by
    cases h with
    | cons hcd htl =>
      cases cs with
      | nil =>
        cases ds with
        | nil => simp [branchFold, hcd]
        | cons _ _ => cases htl
      | cons c' cs' =>
        cases ds with
        | nil => cases htl
        | cons d' ds' =>
          rw [branchFold_cons_cons, branchFold_cons_cons, hcd]
          rw [branchFold_congr θ m n ρ (c' :: cs') (d' :: ds') (i + 1) htl]

/-- Translating a well-formed circuit to a term and back returns a circuit
with the same semantics, given enough fuel. -/
theorem toCircuit_ofCircuit : ∀ (fuel : Nat) (k : Nat), k ≤ fuel → ∀ (c : Circ), c.depth < k →
    ∀ Γ A, CTyping Γ c A →
    ∃ c', toCircuit k (ofCircuit c) = some c' ∧ ∀ θ, Circ.run θ c' = Circ.run θ c := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk c hf
    have hk0 : k = 0 := by omega
    subst hk0
    have := depth_pos c
    omega
  | succ fuel ih =>
    intro k hk c hf Γ A ht
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
      cases k with
      | zero => have := depth_pos c; omega
      | succ k' => exact ⟨k', rfl⟩
    have hk' : k' ≤ fuel := by omega
    cases c with
    | var i => exact ⟨.var i, by simp [ofCircuit, toCircuit], fun θ => rfl⟩
    | prep n ρ => exact ⟨.prep n ρ, by simp [ofCircuit, toCircuit], fun θ => rfl⟩
    | gate m U c =>
      cases ht with
      | gate hle hU hc =>
        obtain ⟨c', hc', hrun⟩ := ih k' hk' c (by simp [Circ.depth] at hf; omega) _ _ hc
        refine ⟨.gate m U c', ?_, ?_⟩
        · simp [ofCircuit, toCircuit, hc']
        · intro θ; simp only [Circ.run, hrun θ]
    | tensor c d =>
      cases ht with
      | tensor hc hd =>
        obtain ⟨c', hc', hrc⟩ := ih k' hk' c (by simp [Circ.depth] at hf; omega) _ _ hc
        obtain ⟨d', hd', hrd⟩ := ih k' hk' d (by simp [Circ.depth] at hf; omega) _ _ hd
        refine ⟨.tensor c' d', ?_, ?_⟩
        · simp [ofCircuit, toCircuit, hc', hd']
        · intro θ; simp only [Circ.run, hrc θ, hrd θ]
    | measureTag m c =>
      cases ht with
      | measureTag hle hc =>
        obtain ⟨c', hc', hrun⟩ := ih k' hk' c (by simp [Circ.depth] at hf; omega) _ _ hc
        refine ⟨.measureTag m c', ?_, ?_⟩
        · simp [ofCircuit, toCircuit, hc']
        · intro θ; simp only [Circ.run, hrun θ]
    | split n c b =>
      cases ht with
      | split hc hb =>
        obtain ⟨c', hc', hrc⟩ := ih k' hk' c (by simp [Circ.depth] at hf; omega) _ _ hc
        obtain ⟨b', hb', hrb⟩ := ih k' hk' b (by simp [Circ.depth] at hf; omega) _ _ hb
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
        have hsum : ∀ (g : Nat) (ys : List (ℝ × Circ)), g ≤ k' → Circ.depthSum ys < g →
            (∀ p ∈ ys, ∃ Γ A, CTyping Γ p.2 A) →
            ∃ cs, toCircuitSum g (ofCircuitSum ys) = some cs ∧
              List.Forall₂ (fun p q => p.1 = q.1 ∧ ∀ θ, Circ.run θ p.2 = Circ.run θ q.2) cs ys := by
          intro g ys
          induction ys generalizing g with
          | nil =>
            intro _ _ _
            exact ⟨[], by cases g <;> simp [ofCircuitSum, toCircuitSum], List.Forall₂.nil⟩
          | cons p ps ihps =>
            intro hg hd hty
            obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := by
              rcases g with _ | g'
              · simp [Circ.depthSum] at hd
              · exact ⟨g', rfl⟩
            obtain ⟨Γp, Ap, htp⟩ := hty p (by simp)
            obtain ⟨c', hc', hrc⟩ := ih g' (by omega) p.2 (by
              simp [Circ.depthSum] at hd; omega) _ _ htp
            obtain ⟨cs, hcs, hrel⟩ := ihps g' (by omega) (by
              simp [Circ.depthSum] at hd; omega) (fun q hq => hty q (by simp [hq]))
            refine ⟨(p.1, c') :: cs, ?_, ?_⟩
            · simp [ofCircuitSum, toCircuitSum, hc', hcs]
            · exact List.Forall₂.cons ⟨rfl, hrc⟩ hrel
        obtain ⟨cs, hcs, hrel⟩ := hsum k' xs (le_refl _) (by simp [Circ.depth] at hf; omega)
          (fun p hp => ⟨Γ, A, hxs p hp⟩)
        refine ⟨.mix cs, ?_, ?_⟩
        · simp [ofCircuit, toCircuit, hcs]
        · intro θ
          simp only [Circ.run]
          apply runMix_congr
          exact hrel.imp (fun p q hpq => ⟨hpq.1, hpq.2 θ⟩)
    | measureCase m c bs =>
      cases ht with
      | measureCase hlen hc hbs =>
        obtain ⟨c', hc', hrc⟩ := ih k' hk' c (by simp [Circ.depth] at hf; omega) _ _ hc
        have hbr : ∀ (g : Nat) (ds : List Circ), g ≤ k' → Circ.depthList ds < g →
            (∀ d ∈ ds, ∃ Γ A, CTyping Γ d A) →
            ∃ cs, toCircuitBranches g (ofCircuitList ds) = some cs ∧
              List.Forall₂ (fun d e => ∀ θ, Circ.run θ d = Circ.run θ e) cs ds := by
          intro g ds
          induction ds generalizing g with
          | nil =>
            intro _ _ _
            exact ⟨[], by cases g <;> simp [ofCircuitList, toCircuitBranches], List.Forall₂.nil⟩
          | cons d ds ihds =>
            intro hg hd hty
            obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := by
              rcases g with _ | g'
              · simp [Circ.depthList] at hd
              · exact ⟨g', rfl⟩
            obtain ⟨Γd, Ad, htd⟩ := hty d (by simp)
            obtain ⟨e', he', hre⟩ := ih g' (by omega) d (by
              simp [Circ.depthList] at hd; omega) _ _ htd
            obtain ⟨es, hes, hrel⟩ := ihds g' (by omega) (by
              simp [Circ.depthList] at hd; omega) (fun e he => hty e (by simp [he]))
            refine ⟨e' :: es, ?_, ?_⟩
            · simp [ofCircuitList, toCircuitBranches, he', hes]
            · exact List.Forall₂.cons hre hrel
        obtain ⟨cs, hcs, hrel⟩ := hbr k' bs (le_refl _) (by simp [Circ.depth] at hf; omega)
          (fun d hd => ⟨_, _, hbs d hd⟩)
        refine ⟨.measureCase m c' cs, ?_, ?_⟩
        · simp [ofCircuit, toCircuit, hc', hcs]
        · intro θ
          simp only [Circ.run, hrc θ]
          cases hv : Circ.run θ c with
          | mk ty val =>
            cases ty <;> simp [branchFold_congr θ m _ _ cs bs _ hrel]



lemma toCircuitBranches_length : ∀ fuel bs cs, toCircuitBranches fuel bs = some cs → cs.length = bs.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro bs cs h
    cases bs with
    | nil => simp [toCircuitBranches] at h; subst h; rfl
    | cons b bs => simp [toCircuitBranches] at h
  | succ fuel ih =>
    intro bs cs h
    cases bs with
    | nil => simp [toCircuitBranches] at h; subst h; rfl
    | cons b bs =>
      simp only [toCircuitBranches] at h
      cases hc : toCircuit fuel b with
      | none => simp [hc] at h
      | some c =>
        cases hs : toCircuitBranches fuel bs with
        | none => simp [hc, hs] at h
        | some cs' =>
          simp [hc, hs] at h; subst h
          simp [ih bs cs' hs]

/-- A successful translation produces a well-formed circuit of the same type. -/
theorem toCircuit_typed : ∀ fuel,
    (∀ t c Γ A, toCircuit fuel t = some c → ∀ b, Repaired.WTyping b Γ t A → CTyping Γ c A) ∧
    (∀ xs cs Γ A, toCircuitSum fuel xs = some cs →
      ∀ b, (∀ p ∈ xs, Repaired.WTyping b Γ p.2 A) → ∀ p ∈ cs, CTyping Γ p.2 A) ∧
    (∀ bs cs n A, toCircuitBranches fuel bs = some cs →
      ∀ b, (∀ t ∈ bs, Repaired.WTyping b (Ctx.single (.dens n)) t A) → ∀ c ∈ cs, CTyping (Ctx.single (.dens n)) c A) := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro t c Γ A h; simp [toCircuit] at h
    · intro xs cs Γ A h
      cases xs with
      | nil => simp [toCircuitSum] at h; subst h; intro _ _ p hp; simp at hp
      | cons p ps => simp [toCircuitSum] at h
    · intro bs cs n A h
      cases bs with
      | nil => simp [toCircuitBranches] at h; subst h; intro _ _ c hc; simp at hc
      | cons b bs => simp [toCircuitBranches] at h
  | succ fuel ih =>
    obtain ⟨ihC, ihS, ihB⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro t c Γ A h b ht
      cases t with
      | var i =>
        simp [toCircuit] at h; subst h
        cases ht with
        | ax hi => exact .var hi
      | lam A0 B body => simp [toCircuit] at h
      | app f a =>
        simp only [toCircuit] at h
        cases ht with
        | lolliE hfn harg =>
          cases f with
          | lam A0 B0 body =>
            have ht' := Repaired.wtyping_subject_reduction (.lolliE hfn harg) (Step.beta _ _ _ _)
            exact ihC _ _ _ _ h b ht'
          | sum xs =>
            have ht' := Repaired.wtyping_subject_reduction (.lolliE hfn harg) (Step.sumApp _ _)
            exact ihC _ _ _ _ h b ht'
          | var i =>
            simp only at h
            cases hs : hostStep fuel (Term.var i) with
            | none => simp [hs] at h
            | some f' =>
              simp [hs] at h
              have := hostStep_step fuel _ _ hs
              exact ihC _ _ _ _ h b (Repaired.wtyping_subject_reduction (.lolliE hfn harg) (Step.appL this))
          | app f1 a1 =>
            simp only at h
            cases hs : hostStep fuel (.app f1 a1) with
            | none => simp [hs] at h
            | some f' =>
              simp [hs] at h
              have := hostStep_step fuel _ _ hs
              exact ihC _ _ _ _ h b (Repaired.wtyping_subject_reduction (.lolliE hfn harg) (Step.appL this))
          | dens n ρ =>
            simp only at h
            cases hs : hostStep fuel (.dens n ρ) with
            | none => simp [hs] at h
            | some f' =>
              simp [hs] at h
              have := hostStep_step fuel _ _ hs
              exact ihC _ _ _ _ h b (Repaired.wtyping_subject_reduction (.lolliE hfn harg) (Step.appL this))
          | unitary m U u =>
            simp only at h
            cases hs : hostStep fuel (.unitary m U u) with
            | none => simp [hs] at h
            | some f' =>
              simp [hs] at h
              have := hostStep_step fuel _ _ hs
              exact ihC _ _ _ _ h b (Repaired.wtyping_subject_reduction (.lolliE hfn harg) (Step.appL this))
          | meas m u =>
            simp only at h
            cases hs : hostStep fuel (.meas m u) with
            | none => simp [hs] at h
            | some f' =>
              simp [hs] at h
              have := hostStep_step fuel _ _ hs
              exact ihC _ _ _ _ h b (Repaired.wtyping_subject_reduction (.lolliE hfn harg) (Step.appL this))
          | tensor u r =>
            simp only at h
            cases hs : hostStep fuel (.tensor u r) with
            | none => simp [hs] at h
            | some f' =>
              simp [hs] at h
              have := hostStep_step fuel _ _ hs
              exact ihC _ _ _ _ h b (Repaired.wtyping_subject_reduction (.lolliE hfn harg) (Step.appL this))
          | letcase m s bs =>
            simp only at h
            cases hs : hostStep fuel (.letcase m s bs) with
            | none => simp [hs] at h
            | some f' =>
              simp [hs] at h
              have := hostStep_step fuel _ _ hs
              exact ihC _ _ _ _ h b (Repaired.wtyping_subject_reduction (.lolliE hfn harg) (Step.appL this))
          | qlet n s body =>
            simp only at h
            cases hs : hostStep fuel (.qlet n s body) with
            | none => simp [hs] at h
            | some f' =>
              simp [hs] at h
              have := hostStep_step fuel _ _ hs
              exact ihC _ _ _ _ h b (Repaired.wtyping_subject_reduction (.lolliE hfn harg) (Step.appL this))
      | dens n ρ =>
        simp [toCircuit] at h; subst h
        cases ht with
        | densAx _ => exact .prep
      | unitary m U u =>
        simp only [toCircuit] at h
        obtain ⟨c0, hc0, rfl⟩ := Option.map_eq_some_iff.mp h
        cases ht with
        | unitary hle hU hu => exact .gate hle hU (ihC _ _ _ _ hc0 b hu)
      | meas m u =>
        simp only [toCircuit] at h
        obtain ⟨c0, hc0, rfl⟩ := Option.map_eq_some_iff.mp h
        cases ht with
        | meas hle hu => exact .measureTag hle (ihC _ _ _ _ hc0 b hu)
      | tensor u r =>
        simp only [toCircuit] at h
        cases hu : toCircuit fuel u with
        | none => simp [hu] at h
        | some c1 =>
          cases hr : toCircuit fuel r with
          | none => simp [hu, hr] at h
          | some c2 =>
            simp [hu, hr] at h; subst h
            cases ht with
            | tensor h1 h2 => exact .tensor (ihC _ _ _ _ hu b h1) (ihC _ _ _ _ hr b h2)
      | sum xs =>
        simp only [toCircuit] at h
        obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
        cases ht with
        | sum hne hsum hxs =>
          refine .mix ?_ (ihS xs cs Γ A hcs false ?_)
          · intro hnil
            subst hnil
            cases xs with
            | nil => exact hne rfl
            | cons p ps =>
              cases fuel with
              | zero => simp [toCircuitSum] at hcs
              | succ f =>
                simp only [toCircuitSum] at hcs
                split at hcs <;> simp_all
          · intro p hp
            exact Repaired.wtyping_mono (by simp) (hxs p hp)
      | letcase m scrut bs =>
        simp only [toCircuit] at h
        cases hs : toCircuit fuel scrut with
        | none => simp [hs] at h
        | some c1 =>
          cases hb : toCircuitBranches fuel bs with
          | none => simp [hs, hb] at h
          | some cs =>
            simp [hs, hb] at h; subst h
            cases ht with
            | letcase hlen hbr hscr =>
              exact .measureCase (by
                rw [toCircuitBranches_length _ _ _ hb]
                exact hlen) (ihC _ _ _ _ hs b hscr) (ihB bs cs _ A hb b hbr)
      | qlet n src body =>
        simp only [toCircuit] at h
        cases hs : toCircuit fuel src with
        | none => simp [hs] at h
        | some c1 =>
          cases hb : toCircuit fuel body with
          | none => simp [hs, hb] at h
          | some c2 =>
            simp [hs, hb] at h; subst h
            cases ht with
            | qlet h1 h2 => exact .split (ihC _ _ _ _ hs b h1) (ihC _ _ _ _ hb b h2)
    · intro xs cs Γ A h b hxs
      cases xs with
      | nil =>
        simp [toCircuitSum] at h; subst h; intro p hp; simp at hp
      | cons p ps =>
        simp only [toCircuitSum] at h
        cases hc : toCircuit fuel p.2 with
        | none => simp [hc] at h
        | some c =>
          cases hs : toCircuitSum fuel ps with
          | none => simp [hc, hs] at h
          | some cs' =>
            simp [hc, hs] at h; subst h
            intro q hq
            simp only [List.mem_cons] at hq
            rcases hq with rfl | hq
            · exact ihC _ _ _ _ hc b (hxs p (by simp))
            · exact ihS ps cs' Γ A hs b (fun r hr => hxs r (by simp [hr])) q hq
    · intro bs cs n A h b hbs
      cases bs with
      | nil =>
        simp [toCircuitBranches] at h; subst h; intro c hc; simp at hc
      | cons bb bs =>
        simp only [toCircuitBranches] at h
        cases hc : toCircuit fuel bb with
        | none => simp [hc] at h
        | some c =>
          cases hs : toCircuitBranches fuel bs with
          | none => simp [hc, hs] at h
          | some cs' =>
            simp [hc, hs] at h; subst h
            intro d hd
            simp only [List.mem_cons] at hd
            rcases hd with rfl | hd
            · exact ihC _ _ _ _ hc b (hbs bb (by simp))
            · exact ihB bs cs' n A hs b (fun t ht => hbs t (by simp [ht])) d hd

lemma CtxGround.empty : CtxGround Ctx.empty := by
  intro i B h
  simp [Ctx.empty] at h

/-- Round trip from terms to circuits and back preserves the repaired denotation. -/
theorem ofCircuit_toCircuit_denote {fuel : Nat} {t : Term} {c : Circ} {Γ : Ctx} {A : Ty}
    (hc : toCircuit fuel t = some c) {b : Bool} (ht : Repaired.WTyping b Γ t A)
    (hA : IsGround A) (hΓ : CtxGround Γ) (θ : Repaired.Env) (hθ : Repaired.Models θ Γ) :
    Repaired.denote θ (ofCircuit c) = Repaired.denote θ t := by
  have hct := (toCircuit_typed fuel).1 t c Γ A hc b ht
  rw [ofCircuit_denote hct hΓ hA θ hθ]
  exact toCircuit_correct fuel t c Γ A hc b ht hA θ hθ

/-- Round trip from circuits to terms and back preserves the circuit semantics,
given enough fuel. -/
theorem toCircuit_ofCircuit_run {c : Circ} {Γ : Ctx} {A : Ty} (ht : CTyping Γ c A)
    {fuel : Nat} (hf : c.depth < fuel) :
    ∃ c', toCircuit fuel (ofCircuit c) = some c' ∧ ∀ θ, Circ.run θ c' = Circ.run θ c :=
  toCircuit_ofCircuit fuel fuel (le_refl _) c hf Γ A ht


/-- Closed ground terms that translate to a circuit. -/
structure CTerm where
  term : Term
  ty : Ty
  typed : Repaired.WTyping false Ctx.empty term ty
  ground : IsGround ty
  compiles : ∃ fuel c, toCircuit fuel term = some c

/-- Closed well-formed circuits. -/
structure CCirc where
  circ : Circ
  ty : Ty
  typed : CTyping Ctx.empty circ ty
  ground : IsGround ty

noncomputable def CTerm.toCirc (t : CTerm) : Circ := Classical.choose (Classical.choose_spec t.compiles)

lemma CTerm.toCirc_spec (t : CTerm) : toCircuit (Classical.choose t.compiles) t.term = some t.toCirc :=
  Classical.choose_spec (Classical.choose_spec t.compiles)

lemma models_empty (θ : Repaired.Env) : Repaired.Models θ Ctx.empty := by
  intro i A h
  simp [Ctx.empty] at h

/-- Translation of a term, as a closed well-formed circuit. -/
noncomputable def termToCirc (t : CTerm) : CCirc :=
  ⟨t.toCirc, t.ty, (toCircuit_typed _).1 _ _ _ _ t.toCirc_spec false t.typed, t.ground⟩

/-- Translation of a circuit, as a closed ground term. -/
def circToTerm (c : CCirc) : CTerm :=
  ⟨ofCircuit c.circ, c.ty, ofCircuit_typed c.typed, c.ground,
    let ⟨c', hc', _⟩ := toCircuit_ofCircuit (c.circ.depth + 1) (c.circ.depth + 1) (le_refl _)
      c.circ (Nat.lt_succ_self _) _ _ c.typed
    ⟨_, _, hc'⟩⟩

def TermEq (t u : CTerm) : Prop :=
  ∀ θ, Repaired.denote θ t.term = Repaired.denote θ u.term

def CircEq (c d : CCirc) : Prop :=
  ∀ θ, Circ.run θ c.circ = Circ.run θ d.circ

lemma termEq_equiv : Equivalence TermEq where
  refl _ _ := rfl
  symm h θ := (h θ).symm
  trans h1 h2 θ := (h1 θ).trans (h2 θ)

lemma circEq_equiv : Equivalence CircEq where
  refl _ _ := rfl
  symm h θ := (h θ).symm
  trans h1 h2 θ := (h1 θ).trans (h2 θ)

instance : Setoid CTerm := ⟨TermEq, termEq_equiv⟩
instance : Setoid CCirc := ⟨CircEq, circEq_equiv⟩

lemma termToCirc_respects {t u : CTerm} (h : t ≈ u) : termToCirc t ≈ termToCirc u := by
  intro θ
  have h1 := toCircuit_correct _ t.term t.toCirc _ _ t.toCirc_spec false t.typed t.ground θ (models_empty θ)
  have h2 := toCircuit_correct _ u.term u.toCirc _ _ u.toCirc_spec false u.typed u.ground θ (models_empty θ)
  exact h1.trans ((h θ).trans h2.symm)

lemma circToTerm_respects {c d : CCirc} (h : c ≈ d) : circToTerm c ≈ circToTerm d := by
  intro θ
  have h1 := ofCircuit_denote c.typed CtxGround.empty c.ground θ (models_empty θ)
  have h2 := ofCircuit_denote d.typed CtxGround.empty d.ground θ (models_empty θ)
  exact h1.trans ((h θ).trans h2.symm)

/-- The two translations are mutually inverse up to semantic equality. -/
noncomputable def circuit_term_equiv_ground : Quotient (inferInstance : Setoid CTerm) ≃
    Quotient (inferInstance : Setoid CCirc) where
  toFun := Quotient.map termToCirc (fun _ _ h => termToCirc_respects h)
  invFun := Quotient.map circToTerm (fun _ _ h => circToTerm_respects h)
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | h t =>
      apply Quotient.sound
      intro θ
      exact ofCircuit_toCircuit_denote t.toCirc_spec t.typed t.ground CtxGround.empty θ (models_empty θ)
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | h c =>
      apply Quotient.sound
      intro θ
      obtain ⟨c', hc', hrun⟩ := toCircuit_ofCircuit_run c.typed (Nat.lt_succ_self c.circ.depth)
      -- the chosen compilation has the same semantics as any successful one
      have hchosen := toCircuit_correct _ (ofCircuit c.circ) (termToCirc (circToTerm c)).circ _ _
        (CTerm.toCirc_spec (circToTerm c)) false (ofCircuit_typed c.typed) c.ground θ (models_empty θ)
      have hc'run := toCircuit_correct _ (ofCircuit c.circ) c' _ _ hc' false (ofCircuit_typed c.typed)
        c.ground θ (models_empty θ)
      have hden := ofCircuit_denote c.typed CtxGround.empty c.ground θ (models_empty θ)
      show Circ.run θ (termToCirc (circToTerm c)).circ = Circ.run θ c.circ
      rw [hchosen, ← hc'run, hrun]


mutual
  /-- A circuit is physical when every preparation is positive semidefinite
  and every mixture coefficient is nonnegative. -/
  def Circ.Physical : Circ → Prop
    | .var _ => True
    | .prep _ ρ => Matrix.PosSemidef ρ
    | .gate _ _ c => c.Physical
    | .tensor c d => c.Physical ∧ d.Physical
    | .mix xs => (∀ p ∈ xs, 0 ≤ p.1) ∧ Circ.PhysicalSum xs
    | .measureCase _ c bs => c.Physical ∧ Circ.PhysicalList bs
    | .measureTag _ c => c.Physical
    | .split _ c b => c.Physical ∧ b.Physical
  def Circ.PhysicalList : List Circ → Prop
    | [] => True
    | c :: cs => c.Physical ∧ Circ.PhysicalList cs
  def Circ.PhysicalSum : List (ℝ × Circ) → Prop
    | [] => True
    | p :: ps => p.2.Physical ∧ Circ.PhysicalSum ps
end


/-! ## The physical fragment -/

/-- A semantic value is physical when it is a positive semidefinite matrix,
or a measurement combination with nonnegative coefficients on positive
semidefinite matrices. -/
def PhysicalVal : Repaired.Val → Prop
  | ⟨.dens _, ρ⟩ => Matrix.PosSemidef ρ
  | ⟨.meas _ _, μ⟩ => ∀ ρ, 0 ≤ μ ρ ∧ (μ ρ ≠ 0 → Matrix.PosSemidef ρ)
  | ⟨.lolli _ _, _⟩ => False

/-- Closed ground terms of the physical fragment: they translate to a circuit
and denote a physical value in every environment. -/
structure PTerm where
  base : CTerm
  physical : ∀ θ, PhysicalVal (Repaired.denote θ base.term)

/-- Closed well-formed circuits of the physical fragment: the circuit
semantics is a physical value in every environment. -/
structure PCirc where
  base : CCirc
  physical : ∀ θ, PhysicalVal (Circ.run θ base.circ)

noncomputable def ptermToCirc (t : PTerm) : PCirc :=
  ⟨termToCirc t.base, fun θ => by
    have h := toCircuit_correct _ t.base.term t.base.toCirc _ _ t.base.toCirc_spec false
      t.base.typed t.base.ground θ (models_empty θ)
    show PhysicalVal (Circ.run θ t.base.toCirc)
    rw [h]
    exact t.physical θ⟩

def pcircToTerm (c : PCirc) : PTerm :=
  ⟨circToTerm c.base, fun θ => by
    have h := ofCircuit_denote c.base.typed CtxGround.empty c.base.ground θ (models_empty θ)
    show PhysicalVal (Repaired.denote θ (ofCircuit c.base.circ))
    rw [h]
    exact c.physical θ⟩

def PTermEq (t u : PTerm) : Prop := TermEq t.base u.base
def PCircEq (c d : PCirc) : Prop := CircEq c.base d.base

instance : Setoid PTerm := ⟨PTermEq, ⟨fun _ _ => rfl, fun h θ => (h θ).symm,
  fun h1 h2 θ => (h1 θ).trans (h2 θ)⟩⟩
instance : Setoid PCirc := ⟨PCircEq, ⟨fun _ _ => rfl, fun h θ => (h θ).symm,
  fun h1 h2 θ => (h1 θ).trans (h2 θ)⟩⟩

/-- On the physical fragment, `toCircuit` and `ofCircuit` are mutually inverse
up to semantic equality: an equivalence between physical terms modulo equal
repaired denotation and physical circuits modulo equal circuit semantics. -/
noncomputable def circuit_term_equiv : Quotient (inferInstance : Setoid PTerm) ≃
    Quotient (inferInstance : Setoid PCirc) where
  toFun := Quotient.map ptermToCirc (fun _ _ h => termToCirc_respects (t := _) (u := _) h)
  invFun := Quotient.map pcircToTerm (fun _ _ h => circToTerm_respects (c := _) (d := _) h)
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | h t =>
      apply Quotient.sound
      intro θ
      exact ofCircuit_toCircuit_denote t.base.toCirc_spec t.base.typed t.base.ground
        CtxGround.empty θ (models_empty θ)
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | h c =>
      apply Quotient.sound
      intro θ
      obtain ⟨c', hc', hrun⟩ := toCircuit_ofCircuit_run c.base.typed (Nat.lt_succ_self c.base.circ.depth)
      have hchosen := toCircuit_correct _ (ofCircuit c.base.circ)
        (termToCirc (circToTerm c.base)).circ _ _
        (CTerm.toCirc_spec (circToTerm c.base)) false (ofCircuit_typed c.base.typed) c.base.ground θ
        (models_empty θ)
      have hc'run := toCircuit_correct _ (ofCircuit c.base.circ) c' _ _ hc' false
        (ofCircuit_typed c.base.typed) c.base.ground θ (models_empty θ)
      show Circ.run θ (termToCirc (circToTerm c.base)).circ = Circ.run θ c.base.circ
      rw [hchosen, ← hc'run, hrun]


/-! ## Why the correspondence is only almost an isomorphism on raw syntax

Two features of the raw syntax keep `toCircuit` and `ofCircuit` from being
inverse on the nose.

* The translation is many-to-one. Host-side computation, such as beta
  reduction, disappears, and a lambda abstraction has no circuit at all.
* Negative weights. A closed well-typed term may carry a negative
  coefficient and denote a matrix that is not positive semidefinite. Such a
  term lies outside the physical fragment, and no circuit of the physical
  fragment has the same semantics. -/

/-- The term `2 |0⟩⟨0| + (-1) |1⟩⟨1|` is closed, well typed and translates to a
circuit, but its denotation is not positive semidefinite. -/
theorem negative_weight_term_not_physical :
    Repaired.WTyping false Ctx.empty subjectReductionCounterTerm (.dens 1) ∧
    (∃ c, toCircuit 10 subjectReductionCounterTerm = some c) ∧
    ∀ θ, ¬ PhysicalVal (Repaired.denote θ subjectReductionCounterTerm) := by
  refine ⟨Repaired.wtyping_mono (fun _ => rfl) (Repaired.wtyping_of_typing subjectReductionCounterTerm_typed),
    ⟨_, rfl⟩, fun θ h => ?_⟩
  have hd : Repaired.denote θ subjectReductionCounterTerm =
      ⟨.dens 1, subjectReductionCounterMatrix⟩ := by
    rw [Repaired.soundness (Γ := Ctx.empty) (fun i A h => by simp [Ctx.empty] at h)
      subjectReductionCounterTerm_typed subjectReductionCounterTerm_step]
    rfl
  rw [hd] at h
  exact not_posSemidef_subjectReductionCounterMatrix h

/-- No circuit of the physical fragment has the semantics of
`2 |0⟩⟨0| + (-1) |1⟩⟨1|`. -/
theorem negative_weight_term_no_physical_circuit (c : PCirc) (θ : Repaired.Env) :
    Circ.run θ c.base.circ ≠ Repaired.denote θ subjectReductionCounterTerm := by
  intro h
  have hp := c.physical θ
  rw [h] at hp
  exact negative_weight_term_not_physical.2.2 θ hp

/-- Many-to-one: the beta redex `(λ x. x) |0⟩⟨0|` and its reduct `|0⟩⟨0|`
are syntactically different, yet both translate to the same circuit. -/
theorem beta_redex_same_circuit :
    Term.app (.lam (.dens 1) (.dens 1) (.var 0)) (.dens 1 proj0) ≠ .dens 1 proj0 ∧
    toCircuit 5 (.app (.lam (.dens 1) (.dens 1) (.var 0)) (.dens 1 proj0)) =
      toCircuit 5 (.dens 1 proj0) := by
  constructor
  · intro h; cases h
  · simp [toCircuit, Term.subst, Term.subst0]

end LambdaRhoCirc.Circuit



