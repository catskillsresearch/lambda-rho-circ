module

public import LambdaRhoCirc.Semantics.Repaired.Adequacy
public import LambdaRhoCirc.Examples.Terms

/-!
# Compilation to dynamic circuits (README row 24)

The paper arXiv:2608.29380 does not describe a compilation to Qiskit or
OpenQASM. The compilation target comes from the blueprint
(`lambda-rho-circ-blueprint-mpe.md`, "Compiling to Qiskit"): closed
ground-type programs toCircuit to dynamic circuits with state preparation,
unitary gates, mid-circuit measurement and classical branching, and the
density-matrix semantics of the toCircuitd circuit agrees with the
denotation of the term.

This module formalizes that core.
-/

@[expose] public section

open Matrix
open scoped Kronecker Classical

namespace LambdaRhoCirc.Circuit

/-- Dynamic circuits. `measureCase m c bs` measures the leading `m` qubits
of `c` and selects branch `bs[i]` on outcome `i`; `split n c b` binds the
`n` single-qubit factors of the combined decomposition of `c` in `b`. -/
inductive Circ where
  | var (i : Nat) : Circ
  | prep (n : Nat) (ρ : Op n) : Circ
  | gate (m : Nat) (U : Op m) (c : Circ) : Circ
  | tensor (c d : Circ) : Circ
  | mix (xs : List (ℝ × Circ)) : Circ
  | measureCase (m : Nat) (c : Circ) (branches : List Circ) : Circ
  | measureTag (m : Nat) (c : Circ) : Circ
  | split (n : Nat) (c body : Circ) : Circ

/-! ## Lifting and substitution on circuits -/

def Circ.liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => ρ i + 1

def Circ.liftRenN : Nat → (Nat → Nat) → Nat → Nat
  | 0, ρ => ρ
  | n + 1, ρ => Circ.liftRen (Circ.liftRenN n ρ)

mutual
  def Circ.rename (ρ : Nat → Nat) : Circ → Circ
    | .var i => .var (ρ i)
    | .prep n σ => .prep n σ
    | .measureTag m c => .measureTag m (Circ.rename ρ c)
    | .gate m U c => .gate m U (Circ.rename ρ c)
    | .tensor c d => .tensor (Circ.rename ρ c) (Circ.rename ρ d)
    | .mix xs => .mix (Circ.renameSum ρ xs)
    | .measureCase m c bs =>
        .measureCase m (Circ.rename ρ c) (Circ.renameList (Circ.liftRen ρ) bs)
    | .split n c b => .split n (Circ.rename ρ c) (Circ.rename (Circ.liftRenN n ρ) b)

  def Circ.renameList (ρ : Nat → Nat) : List Circ → List Circ
    | [] => []
    | c :: cs => Circ.rename ρ c :: Circ.renameList ρ cs

  def Circ.renameSum (ρ : Nat → Nat) : List (ℝ × Circ) → List (ℝ × Circ)
    | [] => []
    | p :: ps => (p.1, Circ.rename ρ p.2) :: Circ.renameSum ρ ps
end

def Circ.lift (c : Circ) : Circ := Circ.rename Nat.succ c

def Circ.liftN (n : Nat) (c : Circ) : Circ := Circ.rename (· + n) c

def Circ.liftSubst (σ : Nat → Circ) : Nat → Circ
  | 0 => .var 0
  | i + 1 => Circ.lift (σ i)

def Circ.liftSubstN : Nat → (Nat → Circ) → Nat → Circ
  | 0, σ => σ
  | n + 1, σ => Circ.liftSubst (Circ.liftSubstN n σ)

mutual
  def Circ.subst (σ : Nat → Circ) : Circ → Circ
    | .var i => σ i
    | .prep n ρ => .prep n ρ
    | .measureTag m c => .measureTag m (Circ.subst σ c)
    | .gate m U c => .gate m U (Circ.subst σ c)
    | .tensor c d => .tensor (Circ.subst σ c) (Circ.subst σ d)
    | .mix xs => .mix (Circ.substSum σ xs)
    | .measureCase m c bs =>
        .measureCase m (Circ.subst σ c) (Circ.substList (Circ.liftSubst σ) bs)
    | .split n c b => .split n (Circ.subst σ c) (Circ.subst (Circ.liftSubstN n σ) b)

  def Circ.substList (σ : Nat → Circ) : List Circ → List Circ
    | [] => []
    | c :: cs => Circ.subst σ c :: Circ.substList σ cs

  def Circ.substSum (σ : Nat → Circ) : List (ℝ × Circ) → List (ℝ × Circ)
    | [] => []
    | p :: ps => (p.1, Circ.subst σ p.2) :: Circ.substSum σ ps
end

/-- Substitute `r` for index `0`. -/
def Circ.subst0 (r : Circ) : Nat → Circ
  | 0 => r
  | i + 1 => .var i

/-- Substitute `rs` for indices `0, …, rs.length - 1`. -/
def Circ.substMany (rs : List Circ) (i : Nat) : Circ :=
  if h : i < rs.length then rs[i] else .var (i - rs.length)

/-! ## Circuit semantics -/

/-- Scale a semantic value by a real coefficient. -/
noncomputable def scaleVal (p : ℝ) : Repaired.Val → Repaired.Val
  | ⟨.dens n, ρ⟩ => ⟨.dens n, (p : ℂ) • ρ⟩
  | ⟨.meas m n, μ⟩ => ⟨.meas m n, p • μ⟩
  | v => v

/-- Add two semantic values of the same kind. -/
noncomputable def addVal : Repaired.Val → Repaired.Val → Repaired.Val
  | ⟨.dens n, ρ⟩, ⟨.dens k, σ⟩ =>
      if h : k = n then ⟨.dens n, ρ + castOp h σ⟩ else ⟨.dens n, ρ⟩
  | ⟨.meas m n, μ⟩, ⟨.meas _ k, ν⟩ =>
      if h : k = n then ⟨.meas m n, μ + Finsupp.mapDomain (castOp h) ν⟩
      else ⟨.meas m n, μ⟩
  | v, _ => v

/-- Weighted sum of semantic values, `none` for the empty sum. -/
noncomputable def valMix : List (ℝ × Repaired.Val) → Option Repaired.Val
  | [] => none
  | (p, v) :: rest =>
      match valMix rest with
      | none => some (scaleVal p v)
      | some w => some (addVal (scaleVal p v) w)

/-- Weighted sum of density-matrix values. -/
noncomputable def densMix (xs : List (ℝ × Repaired.Val)) : Repaired.Val :=
  (valMix xs).getD Repaired.defaultVal

mutual
  /-- Born-weighted sum of the branches, starting at outcome index `i`. -/
  noncomputable def branchFold (θ : Repaired.Env) (m n : Nat) (ρ : Op n) :
      List Circ → Nat → Option Repaired.Val
    | [], _ => none
    | b :: bs, i =>
        let π := padProj m n ⟨i % (2 ^ m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
        let p := bornProb π ρ
        let v := Circ.run (θ.cons ⟨.dens n, postMeas π ρ⟩) b
        match branchFold θ m n ρ bs (i + 1) with
        | none => some (scaleVal p v)
        | some w => some (addVal (scaleVal p v) w)

  /-- Semantics of a circuit, as a repaired semantic value. -/
  noncomputable def Circ.run (θ : Repaired.Env) : Circ → Repaired.Val
    | .var i => θ i
    | .prep n ρ => ⟨.dens n, ρ⟩
    | .measureTag m c =>
        match (Circ.run θ c).asDens with
        | some ⟨n, ρ⟩ =>
            if m ≤ n then ⟨.meas m n, Finsupp.single ρ (1 : ℝ)⟩ else Repaired.defaultVal
        | none => Repaired.defaultVal
    | .gate m U c =>
        match (Circ.run θ c).asDens with
        | some ⟨n, ρ⟩ =>
            if h : m ≤ n then ⟨.dens n, evolve (padRight h U) ρ⟩ else Repaired.defaultVal
        | none => Repaired.defaultVal
    | .tensor c d =>
        match (Circ.run θ c).asDens, (Circ.run θ d).asDens with
        | some ⟨n, ρ⟩, some ⟨k, σ⟩ => ⟨.dens (n + k), kronOp ρ σ⟩
        | _, _ => Repaired.defaultVal
    | .mix xs => Circ.runMix θ xs
    | .measureCase m c bs =>
        match Circ.run θ c with
        | ⟨.meas m' n, μ⟩ =>
            if m' = m then
              match μ.support.toList with
              | [] =>
                  -- The zero combination: read the result type off the branches.
                  scaleVal 0 ((branchFold θ m n 0 bs 0).getD Repaired.defaultVal)
              | ρ :: ρs =>
                  (valMix ((ρ :: ρs).map fun ρ =>
                    (μ ρ, (branchFold θ m n ρ bs 0).getD Repaired.defaultVal))).getD
                    Repaired.defaultVal
            else Repaired.defaultVal
        | ⟨.dens n, ρ⟩ =>
            (branchFold θ m n ρ bs 0).getD Repaired.defaultVal
        | ⟨.lolli _ _, _⟩ => Repaired.defaultVal
    | .split n c b =>
        match (Circ.run θ c).asDens with
        | some ⟨n', ρ⟩ =>
            if h : n' = n then
              let ρn := castOp h ρ
              densMix ((combinedDecomposition n ρn).map fun p =>
                (p.1, Circ.run (θ.consList (p.2.map fun σ => ⟨.dens 1, σ⟩)) b))
            else Repaired.defaultVal
        | none => Repaired.defaultVal

  noncomputable def Circ.runMix (θ : Repaired.Env) : List (ℝ × Circ) → Repaired.Val
    | [] => Repaired.defaultVal
    | p :: ps =>
        match ps with
        | [] => scaleVal p.1 (Circ.run θ p.2)
        | _ :: _ => addVal (scaleVal p.1 (Circ.run θ p.2)) (Circ.runMix θ ps)
end

/-! ## Compilation -/

/-- One step of host-side evaluation in function position. The result is a
one-step reduct of the input, so the host follows the operational rules of
the calculus: beta, distributivity of application over sums, the
`letcase` and `let` rules, and congruence in function position. -/
noncomputable def hostStep (fuel : Nat) (t : Term) : Option Term :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match t with
    | .app g b =>
        match g with
        | .lam _ _ body => some (Term.subst (Term.subst0 b) body)
        | .sum xs => some (.sum (xs.map fun p => (p.1, .app p.2 b)))
        | _ => (hostStep fuel' g).map fun g' => .app g' b
    | .unitary m U u =>
        match u with
        | .dens n ρ =>
            if h : m ≤ n then some (.dens n (evolve (padRight h U) ρ))
            else (hostStep fuel' u).map fun u' => .unitary m U u'
        | _ => (hostStep fuel' u).map fun u' => .unitary m U u'
    | .meas m u => (hostStep fuel' u).map fun u' => .meas m u'
    | .tensor u r =>
        match u, r with
        | .dens n ρ, .dens k σ => some (.dens (n + k) (kronOp ρ σ))
        | _, _ =>
          match hostStep fuel' u with
          | some u' => some (.tensor u' r)
          | none => (hostStep fuel' r).map fun r' => .tensor u r'
    | .letcase m scrut bs =>
        match scrut with
        | .meas m₂ (.dens n ρ) =>
            if m₂ = m then
              if h : m ≤ n then
                if bs.length = 2 ^ m then
                  some (.sum ((List.finRange (2 ^ m)).map fun i =>
                    let π := padRight h (basisProj m i)
                    let p := bornProb π ρ
                    let ρi := postMeas π ρ
                    (p, Term.subst (Term.subst0 (.dens n ρi))
                      (bs.getD i.val (.dens n ρi)))))
                else none
              else none
            else (hostStep fuel' scrut).map fun s' => .letcase m s' bs
        | .sum xs =>
            if xs ≠ [] ∧ (xs.map Prod.snd).Nodup ∧ ∀ p ∈ xs, HatValue p.2 then
              some (.sum (xs.map fun p => (p.1, .letcase m p.2 bs)))
            else (hostStep fuel' scrut).map fun s' => .letcase m s' bs
        | _ => (hostStep fuel' scrut).map fun s' => .letcase m s' bs
    | .qlet n src body =>
        match src with
        | .dens n' ρ =>
            if h : n' = n then
              some (.sum ((combinedDecomposition n (castOp h ρ)).map fun p =>
                (p.1, Term.subst (Term.substMany (p.2.map fun σ => .dens 1 σ)) body)))
            else (hostStep fuel' src).map fun s' => .qlet n s' body
        | _ => (hostStep fuel' src).map fun s' => .qlet n s' body
    | _ => none

mutual
  /-- Compile a term to a circuit. Beta redexes and function-position
  redexes are evaluated on the classical host, following the blueprint;
  the remaining constructs are translated structurally. Bound variables of
  `letcase` and `let` become circuit variables. `none` means the host
  evaluation ran out of fuel or reached a term outside the toCircuitd
  fragment. -/
  noncomputable def toCircuit (fuel : Nat) : Term → Option Circ :=
    match fuel with
    | 0 => fun _ => none
    | fuel' + 1 => fun t =>
      match t with
      | .var i => some (.var i)
      | .lam _ _ _ => none
      | .app f a =>
          match f with
          | .lam _ _ body => toCircuit fuel' (Term.subst (Term.subst0 a) body)
          | .sum xs => toCircuit fuel' (.sum (xs.map fun p => (p.1, .app p.2 a)))
          | _ =>
            match hostStep fuel' f with
            | some f' => toCircuit fuel' (.app f' a)
            | none => none
      | .dens n ρ => some (.prep n ρ)
      | .unitary m U u => (toCircuit fuel' u).map fun c => .gate m U c
      | .meas m u => (toCircuit fuel' u).map fun c => .measureTag m c
      | .tensor u r =>
          match toCircuit fuel' u, toCircuit fuel' r with
          | some c, some d => some (.tensor c d)
          | _, _ => none
      | .sum xs => (toCircuitSum fuel' xs).map fun cs => .mix cs
      | .letcase m scrut bs =>
          match toCircuit fuel' scrut, toCircuitBranches fuel' bs with
          | some c, some cs => some (.measureCase m c cs)
          | _, _ => none
      | .qlet n src body =>
          match toCircuit fuel' src, toCircuit fuel' body with
          | some c, some b => some (.split n c b)
          | _, _ => none

  noncomputable def toCircuitSum (fuel : Nat) : List (ℝ × Term) → Option (List (ℝ × Circ))
    | [] => some []
    | p :: ps =>
        match fuel with
        | 0 => none
        | fuel' + 1 =>
          match toCircuit fuel' p.2, toCircuitSum fuel' ps with
          | some c, some cs => some ((p.1, c) :: cs)
          | _, _ => none

  noncomputable def toCircuitBranches (fuel : Nat) : List Term → Option (List Circ)
    | [] => some []
    | b :: bs =>
        match fuel with
        | 0 => none
        | fuel' + 1 =>
          match toCircuit fuel' b, toCircuitBranches fuel' bs with
          | some c, some cs => some (c :: cs)
          | _, _ => none
end

/-- Fuel large enough for the host evaluation of any well-typed term: each
application can enter one closure, and strong normalisation bounds the
evaluation. We use a generous structural bound. -/
def toCircuitFuel (t : Term) : Nat := 2 ^ (Term.size t + 1) * (Term.size t + 1)

/-- Compile a closed term with the default fuel. -/
noncomputable def toCircuitClosed (t : Term) : Option Circ := toCircuit (toCircuitFuel t) t

/-! ## Soundness of host evaluation -/

theorem hostStep_step : ∀ (fuel : Nat) (t t' : Term),
    hostStep fuel t = some t' → Step t t' := by
  intro fuel
  induction fuel with
  | zero => intro t t' h; simp [hostStep] at h
  | succ fuel ih =>
    intro t t' h
    simp only [hostStep] at h
    split at h
    · -- application
      split at h
      · cases h; exact Step.beta _ _ _ _
      · cases h; exact Step.sumApp _ _
      · obtain ⟨g', hg, rfl⟩ := Option.map_eq_some_iff.mp h
        exact Step.appL (ih _ _ hg)
    · -- unitary
      split at h
      · split at h
        · cases h; exact Step.unitaryDens _ _ _
        · obtain ⟨u', hu, rfl⟩ := Option.map_eq_some_iff.mp h
          exact Step.unitary (ih _ _ hu)
      · obtain ⟨u', hu, rfl⟩ := Option.map_eq_some_iff.mp h
        exact Step.unitary (ih _ _ hu)
    · -- measurement
      obtain ⟨u', hu, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Step.meas (ih _ _ hu)
    · -- tensor
      split at h
      · cases h; exact Step.tensorDens _ _
      · split at h
        · cases h; rename_i u' hu
          exact Step.tensorL (ih _ _ hu)
        · obtain ⟨r', hr, rfl⟩ := Option.map_eq_some_iff.mp h
          exact Step.tensorR (ih _ _ hr)
    · -- letcase
      split at h
      · split at h
        · split at h
          · split at h
            · cases h; rename_i m₂ n ρ heq hle hlen
              subst heq
              exact Step.letcaseMeas _ _ hle _ _ hlen
            · simp at h
          · simp at h
        · obtain ⟨s', hs, rfl⟩ := Option.map_eq_some_iff.mp h
          exact Step.letcaseScrut (ih _ _ hs)
      · split at h
        · cases h; rename_i xs hcond
          exact Step.letcaseSum _ _ _ hcond.2.2
        · obtain ⟨s', hs, rfl⟩ := Option.map_eq_some_iff.mp h
          exact Step.letcaseScrut (ih _ _ hs)
      · obtain ⟨s', hs, rfl⟩ := Option.map_eq_some_iff.mp h
        exact Step.letcaseScrut (ih _ _ hs)
    · -- let
      split at h
      · split at h
        · cases h; rename_i n' ρ heq
          subst heq
          exact Step.qletDens _ _ _
        · obtain ⟨s', hs, rfl⟩ := Option.map_eq_some_iff.mp h
          exact Step.qletSrc (ih _ _ hs)
      · obtain ⟨s', hs, rfl⟩ := Option.map_eq_some_iff.mp h
        exact Step.qletSrc (ih _ _ hs)
    · simp at h

lemma sameTy_of_wtyping {b : Bool} {Γ : Ctx} {θ : Repaired.Env} {A : Ty}
    (hθ : Repaired.Models θ Γ) : ∀ xs : List (ℝ × Term),
      (∀ p ∈ xs, Repaired.WTyping (b && decide (p.1 ≠ 0)) Γ p.2 A) →
      Repaired.sameTy θ A xs = true
  | [], _ => by simp [Repaired.sameTy]
  | p :: ps, hall => by
      simp [Repaired.sameTy, Repaired.wtyping_denote_typed hθ (hall p (by simp)),
        sameTy_of_wtyping hθ ps (fun q hq => hall q (by simp [hq]))]

lemma proj_mk (A : Ty) (v : Repaired.Sem A) : (⟨A, v⟩ : Repaired.Val).proj A = v := by
  simp [Repaired.Val.proj]

/-- Beta preserves the repaired denotation for either typing flag. -/
theorem beta_denote {Γ : Ctx} {A0 B : Ty} {body a : Term} {A : Ty} {b : Bool}
    {θ : Repaired.Env} (hθ : Repaired.Models θ Γ)
    (ht : Repaired.WTyping b Γ (.app (.lam A0 B body) a) A) :
    Repaired.denote θ (.app (.lam A0 B body) a) =
      Repaired.denote θ (Term.subst (Term.subst0 a) body) := by
  cases ht with
  | lolliE hfn harg =>
      cases hfn with
      | lolliI hbody =>
          have hargTy := Repaired.wtyping_denote_typed hθ harg
          have hbodyTy := Repaired.wtyping_denote_typed (Repaired.Models.cons hθ hargTy) hbody
          rw [Repaired.denote_subst0, Repaired.denote_eq_mk hbodyTy, Repaired.denote_eq_mk hargTy]
          simp [Repaired.denote, Repaired.Val.apply, Repaired.Val.proj, hargTy]

/-- Host evaluation preserves the repaired denotation of a well-typed term,
for either value of the typing flag. -/
theorem hostStep_denote : ∀ (fuel : Nat) (t t' : Term) (Γ : Ctx) (A : Ty) (b : Bool),
    hostStep fuel t = some t' → Repaired.WTyping b Γ t A →
    ∀ θ : Repaired.Env, Repaired.Models θ Γ →
    Repaired.denote θ t = Repaired.denote θ t' := by
  intro fuel
  induction fuel with
  | zero => intro t t' Γ A b h; simp [hostStep] at h
  | succ fuel ih =>
    intro t t' Γ A b h ht θ hθ
    by_cases hb : b = true
    · subst hb
      exact Repaired.wtyping_soundness hθ ht (hostStep_step _ _ _ h)
    · simp only [hostStep] at h
      split at h
      · -- application
        rename_i g a
        split at h
        · rename_i A0 B body
          cases h
          exact beta_denote hθ ht
        · -- sumApp
          rename_i xs
          cases h
          cases ht with
          | @lolliE _ _ _ _ A0 _ hsum harg =>
              obtain ⟨hne, _, hall⟩ := Repaired.wtyping_sum_inv hsum
              have hsameL := sameTy_of_wtyping hθ _ hall
              have hargTy := Repaired.wtyping_denote_typed hθ harg
              have hhtR := Repaired.wtyping_subject_reduction (Repaired.WTyping.lolliE hsum harg) (Step.sumApp xs a)
              have hsameR := sameTy_of_wtyping hθ _ (Repaired.wtyping_sum_inv hhtR).2.2
              rw [Repaired.denote_sum_of_same (by simpa using hne) hsameR]
              have hL : Repaired.denote θ (.app (.sum xs) a) =
                  ⟨A, (Repaired.semSum (.lolli A0 A) (xs.map fun r => (r.1, (Repaired.denote θ r.2).proj (.lolli A0 A))))
                    ((Repaired.denote θ a).proj A0)⟩ := by
                rw [Repaired.denote, Repaired.denote_sum_of_same hne hsameL, Repaired.denote_eq_mk hargTy]
                simp [Repaired.Val.apply, Repaired.Val.proj]
              rw [hL]
              refine congrArg (Repaired.Val.mk A) ?_
              have hlin : ∀ ps : List (ℝ × Term),
                  (∀ q ∈ ps, (Repaired.denote θ q.2).ty = .lolli A0 A) →
                  (Repaired.semSum (.lolli A0 A) (ps.map fun r => (r.1, (Repaired.denote θ r.2).proj (.lolli A0 A))))
                    ((Repaired.denote θ a).proj A0) =
                  Repaired.semSum A ((ps.map fun q => (q.1, Term.app q.2 a)).map
                    fun r => (r.1, (Repaired.denote θ r.2).proj A)) := by
                intro ps
                induction ps with
                | nil => intro _; rfl
                | cons q qs ihq =>
                    intro hty
                    have hq := hty q (by simp)
                    simp only [List.map_cons, Repaired.semSum, Repaired.semAdd, Repaired.semSmul, Pi.add_apply, Pi.smul_apply]
                    rw [ihq (fun s hs => hty s (by simp [hs]))]
                    congr 2
                    cases h1 : Repaired.denote θ q.2 with
                    | mk ty1 v1 =>
                        cases h2 : Repaired.denote θ a with
                        | mk ty2 v2 =>
                            simp [h1] at hq
                            simp [h2] at hargTy
                            subst hq; subst hargTy
                            have hval : Repaired.Val.apply ⟨ty2.lolli A, v1⟩ ⟨ty2, v2⟩ = ⟨A, v1 v2⟩ := by
                              simp [Repaired.Val.apply, Repaired.Val.proj]
                            rw [Repaired.denote, h1, h2, hval]
                            simp [Repaired.Val.proj]
              exact hlin xs fun q hq => Repaired.wtyping_denote_typed hθ (hall q hq)
        · obtain ⟨g', hg, rfl⟩ := Option.map_eq_some_iff.mp h
          cases ht with
          | lolliE hfn _ => have hih := ih _ _ _ _ _ hg hfn θ hθ; simp only [Repaired.denote, ← hih]
      · -- unitary
        rename_i m U u
        split at h
        · split at h
          · rename_i n ρ hle
            cases h
            cases ht with
            | unitary _ _ htρ =>
                have ⟨hden, _⟩ := Repaired.wtyping_dens_inv htρ
                cases hden
                simp [Repaired.denote, Repaired.Val.asDens, hle]
          · obtain ⟨u', hu, rfl⟩ := Option.map_eq_some_iff.mp h
            cases ht with
            | unitary _ _ ht0 => have hih := ih _ _ _ _ _ hu ht0 θ hθ; simp only [Repaired.denote, ← hih]
        · obtain ⟨u', hu, rfl⟩ := Option.map_eq_some_iff.mp h
          cases ht with
          | unitary _ _ ht0 => have hih := ih _ _ _ _ _ hu ht0 θ hθ; simp only [Repaired.denote, ← hih]
      · -- measurement
        obtain ⟨u', hu, rfl⟩ := Option.map_eq_some_iff.mp h
        cases ht with
        | meas _ ht0 => have hih := ih _ _ _ _ _ hu ht0 θ hθ; simp only [Repaired.denote, ← hih]
      · -- tensor
        rename_i u r
        split at h
        · cases h
          cases ht with
          | tensor htρ htσ =>
              have ⟨h1, _⟩ := Repaired.wtyping_dens_inv htρ
              have ⟨h2, _⟩ := Repaired.wtyping_dens_inv htσ
              cases h1; cases h2
              simp [Repaired.denote, Repaired.Val.asDens]
        · split at h
          · rename_i u' hu
            cases h
            cases ht with
            | tensor ht1 _ => have hih := ih _ _ _ _ _ hu ht1 θ hθ; simp only [Repaired.denote, ← hih]
          · obtain ⟨r', hr, rfl⟩ := Option.map_eq_some_iff.mp h
            cases ht with
            | tensor _ ht2 => have hih := ih _ _ _ _ _ hr ht2 θ hθ; simp only [Repaired.denote, ← hih]

      · -- letcase
        rename_i m scrut bs
        cases ht with
        | letcase hlen hbr hscrut =>
          rename_i nTy
          split at h
          · rename_i m₂ n ρ
            split at h
            · rename_i heq
              subst heq
              split at h
              · rename_i hle
                cases h
                cases hscrut with
                  | meas _ htρ =>
                    have ⟨hden, _⟩ := Repaired.wtyping_dens_inv htρ
                    cases hden
                    have hhtR := Repaired.wtyping_subject_reduction
                      (Repaired.WTyping.letcase hlen hbr (Repaired.WTyping.meas hle htρ))
                      (Step.letcaseMeas _ _ hle _ _ hlen)
                    have hsameR := sameTy_of_wtyping hθ _ (Repaired.wtyping_sum_inv hhtR).2.2
                    rw [Repaired.denote_sum_of_same (by simp [List.finRange]) hsameR]
                    have hbranch : Repaired.branchTy θ nTy bs = A := by
                      cases bs with
                      | nil =>
                          have : 2 ^ m₂ ≠ 0 := pow_ne_zero m₂ (by decide)
                          exact (this hlen.symm).elim
                      | cons bb bbs =>
                          have hmodel : Repaired.Models (θ.cons ⟨.dens nTy, (0 : Op nTy)⟩) (Ctx.single (.dens nTy)) :=
                            Repaired.Models.cons (fun i C hC => by simp [Ctx.empty] at hC) rfl
                          simpa [Repaired.branchTy] using Repaired.wtyping_denote_typed hmodel (hbr bb (by simp))
                    have hscrDen : Repaired.denote θ (.meas m₂ (.dens nTy ρ)) =
                        ⟨.meas m₂ nTy, Finsupp.single ρ 1⟩ := by
                      simp [Repaired.denote, Repaired.Val.asDens, hle]
                    have hL := Repaired.denote_letcase_of_meas hscrDen hbranch
                    rw [hL]
                    refine congrArg (Repaired.Val.mk A) ?_
                    simp only [Repaired.letcaseSem, Finsupp.sum_single_index, zero_smul, one_smul, Repaired.clause]
                    congr 1
                    apply List.ext_getElem
                    · simp [Repaired.branchVals_length, hlen]
                    · intro j hj1 hj2
                      have hj : j < 2 ^ m₂ := by simpa using hj2
                      have hjb : j < bs.length := by omega
                      have hmod : j % 2 ^ m₂ = j := Nat.mod_eq_of_lt hj
                      have hget := Repaired.branchVals_get (θ := θ) (m := m₂) (n := nTy) (A := A) (ρ := ρ)
                        bs 0 j hjb
                      simp only [Nat.zero_add, hmod] at hget
                      rw [hget]
                      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk,
                        Repaired.padProj_of_le hle]
                      have hgetD : bs.getD j
                          (.dens nTy (postMeas (padRight hle (basisProj m₂ ⟨j, hj⟩)) ρ)) =
                          bs[j] := by
                        exact Repaired.getD_eq_get _ _ _ hjb
                      rw [hgetD, Repaired.denote_subst0]
                      simp [Repaired.denote]
              · simp at h
            · obtain ⟨s', hs, rfl⟩ := Option.map_eq_some_iff.mp h
              have hih := ih _ _ _ _ _ hs hscrut θ hθ
              simp only [Repaired.denote, ← hih]
          · rename_i xs
            split at h
            · cases h
              rename_i hcond
              obtain ⟨hne, _, hall⟩ := Repaired.wtyping_sum_inv hscrut
              have hsameL := sameTy_of_wtyping hθ _ hall
              have hbranch : Repaired.branchTy θ nTy bs = A := by
                cases bs with
                | nil =>
                    have : 2 ^ m ≠ 0 := pow_ne_zero m (by decide)
                    exact (this hlen.symm).elim
                | cons bb bbs =>
                    have hmodel : Repaired.Models (θ.cons ⟨.dens nTy, (0 : Op nTy)⟩) (Ctx.single (.dens nTy)) :=
                      Repaired.Models.cons (fun i C hC => by simp [Ctx.empty] at hC) rfl
                    simpa [Repaired.branchTy] using Repaired.wtyping_denote_typed hmodel (hbr bb (by simp))
              cases xs with
              | nil => exact (hne rfl).elim
              | cons p ps =>
                  have hsumden := Repaired.denote_sum_of_same (by simp) hsameL
                  have hleft : Repaired.denote θ (.letcase m (.sum (p :: ps)) bs) =
                      ⟨A, Repaired.letcaseSem θ m nTy A
                        (Repaired.semSum (.meas m nTy)
                          ((p :: ps).map fun q => (q.1, (Repaired.denote θ q.2).proj (.meas m nTy))))
                        bs⟩ :=
                    Repaired.denote_letcase_of_meas hsumden hbranch
                  rw [hleft]
                  have hlin : ∀ ys : List (ℝ × Term),
                      (∀ q ∈ ys, (Repaired.denote θ q.2).ty = .meas m nTy) →
                      Repaired.letcaseSem θ m nTy A
                          (Repaired.semSum (.meas m nTy)
                            (ys.map fun q => (q.1, (Repaired.denote θ q.2).proj (.meas m nTy))))
                          bs =
                        Repaired.semSum A (ys.map fun q =>
                          (q.1, Repaired.letcaseSem θ m nTy A
                            ((Repaired.denote θ q.2).proj (.meas m nTy)) bs)) := by
                    intro ys
                    induction ys with
                    | nil => intro _; simp [Repaired.semSum, Repaired.semZero, Repaired.letcaseSem]
                    | cons q qs ihq =>
                        intro hallq
                        simp [Repaired.semSum, Repaired.semAdd, Repaired.semSmul]
                        rw [Repaired.letcaseSem_add, Repaired.letcaseSem_smul, ihq (fun s hs => hallq s (by simp [hs]))]
                  have hallTy : ∀ q ∈ p :: ps, (Repaired.denote θ q.2).ty = .meas m nTy :=
                    fun q hq => Repaired.wtyping_denote_typed hθ (hall q hq)
                  rw [hlin (p :: ps) hallTy]
                  have hred : ∀ q ∈ p :: ps,
                      Repaired.denote θ (.letcase m q.2 bs) =
                        ⟨A, Repaired.letcaseSem θ m nTy A ((Repaired.denote θ q.2).proj (.meas m nTy)) bs⟩ :=
                    fun q hq => Repaired.denote_letcase_of_meas (Repaired.denote_eq_mk (hallTy q hq)) hbranch
                  have hhtR := Repaired.wtyping_subject_reduction
                    (Repaired.WTyping.letcase hlen hbr hscrut) (Step.letcaseSum m (p :: ps) bs hcond.2.2)
                  have hsameR := sameTy_of_wtyping hθ _ (Repaired.wtyping_sum_inv hhtR).2.2
                  rw [Repaired.denote_sum_of_same (by simp) hsameR]
                  refine congrArg (Repaired.Val.mk A) ?_
                  have hmap : ∀ ys : List (ℝ × Term),
                      (∀ q ∈ ys, Repaired.denote θ (.letcase m q.2 bs) =
                        ⟨A, Repaired.letcaseSem θ m nTy A ((Repaired.denote θ q.2).proj (.meas m nTy)) bs⟩) →
                      (ys.map fun q => (q.1, Term.letcase m q.2 bs)).map
                          (fun s => (s.1, (Repaired.denote θ s.2).proj A)) =
                        ys.map fun q =>
                          (q.1, Repaired.letcaseSem θ m nTy A ((Repaired.denote θ q.2).proj (.meas m nTy)) bs) := by
                    intro ys
                    induction ys with
                    | nil => intro _; rfl
                    | cons q qs ihq =>
                        intro hallq
                        have hq := hallq q (by simp)
                        simp only [List.map_cons, hq, proj_mk, ihq (fun s hs => hallq s (by simp [hs]))]
                  rw [hmap (p :: ps) hred]
            · obtain ⟨s', hs, rfl⟩ := Option.map_eq_some_iff.mp h
              have hih := ih _ _ _ _ _ hs hscrut θ hθ
              simp only [Repaired.denote, ← hih]
          · obtain ⟨s', hs, rfl⟩ := Option.map_eq_some_iff.mp h
            have hih := ih _ _ _ _ _ hs hscrut θ hθ
            simp only [Repaired.denote, ← hih]

      · -- let
        rename_i n src body
        cases ht with
        | qlet htρ hbody =>
          split at h
          · rename_i n' ρ
            split at h
            · rename_i heq
              cases h
              subst heq
              have hhtR := Repaired.wtyping_subject_reduction
                (Repaired.WTyping.qlet htρ hbody) (Step.qletDens n' ρ body)
              have hsameR := sameTy_of_wtyping hθ _ (Repaired.wtyping_sum_inv hhtR).2.2
              simp only [castOp]
              rw [Repaired.denote_sum_of_same (by simpa using combinedDecomposition_ne_nil n' ρ) hsameR]
              have hzeros : (List.replicate n' (⟨.dens 1, (0 : Op 1)⟩ : Repaired.Val)).length = n' := by simp
              have hzty : ∀ v ∈ List.replicate n' (⟨.dens 1, (0 : Op 1)⟩ : Repaired.Val), v.ty = .dens 1 := by
                intro v hv; simp at hv; simp [hv]
              have hbodyTy := Repaired.wtyping_denote_typed (Repaired.Models.consN hθ hzeros hzty) hbody
              have hL : Repaired.denote θ (.qlet n' (.dens n' ρ) body) =
                  ⟨A, Repaired.qletSem A n' ρ fun fs =>
                    (Repaired.denote (θ.consList (fs.map fun σ => ⟨.dens 1, σ⟩)) body).proj A⟩ := by
                simp only [Repaired.denote, Repaired.Val.asDens, castOp, dite_true]
                rw [hbodyTy]
              rw [hL]
              refine congrArg (Repaired.Val.mk A) ?_
              simp only [Repaired.qletSem, List.map_map, Function.comp_def]
              congr 1
              apply List.map_congr_left
              intro p _
              rw [Repaired.denote_substMany]
              have hmap : ((p.2.map fun σ => Term.dens 1 σ).map (Repaired.denote θ)) =
                  p.2.map fun σ => (⟨.dens 1, σ⟩ : Repaired.Val) := by
                induction p.2 with
                | nil => rfl
                | cons σ σs ih => simp [Repaired.denote, ih]
              rw [hmap]
            · obtain ⟨s', hs, rfl⟩ := Option.map_eq_some_iff.mp h
              have hih := ih _ _ _ _ _ hs htρ θ hθ
              simp only [Repaired.denote, ← hih]
          · obtain ⟨s', hs, rfl⟩ := Option.map_eq_some_iff.mp h
            have hih := ih _ _ _ _ _ hs htρ θ hθ
            simp only [Repaired.denote, ← hih]
      · simp at h

/-! ## Correctness -/

/-- Ground types: density matrices and measurement combinations. -/
def IsGround : Ty → Prop
  | .dens _ => True
  | .meas _ _ => True
  | .lolli _ _ => False

/-! ## Combination lemmas -/

lemma valMix_cons_cons (p : ℝ) (v : Repaired.Val) (q : ℝ × Repaired.Val) (qs : List (ℝ × Repaired.Val)) :
  valMix ((p, v) :: q :: qs) =
    some ((valMix (q :: qs)).elim (scaleVal p v) (fun w => addVal (scaleVal p v) w)) := by
  conv_lhs => unfold valMix
  cases valMix (q :: qs) <;> rfl

lemma scaleVal_mk {A : Ty} (hA : IsGround A) (p : ℝ) (v : Repaired.Sem A) :
    scaleVal p ⟨A, v⟩ = ⟨A, p • v⟩ := by
  cases A with
  | dens n =>
    simp only [scaleVal]
    congr 1
  | meas m n => simp [scaleVal]
  | lolli A B => exact hA.elim

lemma addVal_mk {A : Ty} (hA : IsGround A) (x y : Repaired.Sem A) :
    addVal ⟨A, x⟩ ⟨A, y⟩ = ⟨A, x + y⟩ := by
  cases A with
  | dens n => simp [addVal, castOp]
  | meas m n =>
    simp only [addVal]
    rw [dite_eq_left trivial]
    congr 1
    congr 1
    have : ∀ {n : Nat} (h : n = n) (μ : Op n →₀ ℝ), Finsupp.mapDomain (castOp h) μ = μ := by
      intro n h μ
      rw [Subsingleton.elim h rfl]
      rw [show castOp (rfl : n = n) = id from rfl, Finsupp.mapDomain_id]
    rw [this]
  | lolli A B => exact hA.elim

lemma proj_mk_self {A : Ty} (v : Repaired.Sem A) : Repaired.Val.proj A ⟨A, v⟩ = v := by
  simp [Repaired.Val.proj]

lemma valMix_mk {A : Ty} (hA : IsGround A) :
    ∀ xs : List (ℝ × Repaired.Val), xs ≠ [] → (∀ p ∈ xs, p.2.ty = A) →
    valMix xs = some ⟨A, Repaired.semSum A (xs.map fun p => (p.1, p.2.proj A))⟩
  | [], h, _ => (h rfl).elim
  | (p, v) :: rest, _, hty => by
    have hv : v.ty = A := hty (p, v) (by simp)
    have hveq : v = ⟨A, v.proj A⟩ := Repaired.val_eq_of_ty hv
    cases rest with
    | nil =>
      simp only [valMix, List.map_cons, List.map_nil, Repaired.semSum, Repaired.semAdd,
        Repaired.semZero, add_zero]
      rw [hveq, scaleVal_mk hA]
      simp [Repaired.Val.proj, Repaired.semSmul]
    | cons q qs =>
      have ih := valMix_mk hA (q :: qs) (by simp) (fun r hr => hty r (by simp [hr]))
      rw [valMix_cons_cons, ih]
      simp only [Option.elim, List.map_cons, Repaired.semSum]
      rw [hveq, scaleVal_mk hA, addVal_mk hA]
      simp [proj_mk_self, Repaired.semSmul, Repaired.semAdd]

lemma branchFold_cons_cons (θ : Repaired.Env) (m n : Nat) (ρ : Op n) (b c : Circ)
    (cs : List Circ) (i : Nat) :
    branchFold θ m n ρ (b :: c :: cs) i =
      some ((branchFold θ m n ρ (c :: cs) (i + 1)).elim
        (scaleVal (bornProb (padProj m n ⟨i % (2 ^ m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ρ)
          (Circ.run (θ.cons ⟨.dens n, postMeas (padProj m n ⟨i % (2 ^ m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ρ⟩) b))
        (fun w => addVal
          (scaleVal (bornProb (padProj m n ⟨i % (2 ^ m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ρ)
            (Circ.run (θ.cons ⟨.dens n, postMeas (padProj m n ⟨i % (2 ^ m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ρ⟩) b)) w)) := by
  conv_lhs => unfold branchFold
  cases branchFold θ m n ρ (c :: cs) (i + 1) <;> rfl



lemma branchFold_eq {A : Ty} (hA : IsGround A) (θ : Repaired.Env) (m n : Nat) (ρ : Op n) :
    ∀ (bs : List Term) (cs : List Circ) (i : Nat), bs ≠ [] →
    List.Forall₂ (fun b c => ∀ ρ' : Op n,
      Circ.run (θ.cons ⟨.dens n, ρ'⟩) c = Repaired.denote (θ.cons ⟨.dens n, ρ'⟩) b) bs cs →
    (∀ b ∈ bs, ∀ ρ' : Op n, (Repaired.denote (θ.cons ⟨.dens n, ρ'⟩) b).ty = A) →
    branchFold θ m n ρ cs i =
      some ⟨A, Repaired.semSum A (Repaired.letcaseBranchVals θ m n A ρ i bs)⟩
  | [], _, _, h, _, _ => (h rfl).elim
  | b :: bs, cs, i, _, hf, hty => by
    cases hf with
    | cons hbc hrest =>
      rename_i c cs'
      have hb : (Repaired.denote (θ.cons ⟨.dens n,
          postMeas (padProj m n ⟨i % (2 ^ m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ρ⟩) b).ty = A :=
        hty b (by simp) _
      have hbeq := hbc (postMeas (padProj m n ⟨i % (2 ^ m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ρ)
      cases bs with
      | nil =>
        cases hrest
        simp only [branchFold, Repaired.letcaseBranchVals, Repaired.semSum, Repaired.semAdd,
          Repaired.semZero, add_zero]
        rw [hbeq, Repaired.val_eq_of_ty hb, scaleVal_mk hA]
        simp [Repaired.Val.proj, Repaired.semSmul]
      | cons b' bs' =>
        cases hrest with
        | cons _ _ =>
          rename_i c' cs''
          have ih := branchFold_eq hA θ m n ρ (b' :: bs') _ (i + 1) (by simp)
            (List.Forall₂.cons ‹_› ‹_›) (fun x hx => hty x (by simp [hx]))
          rw [branchFold_cons_cons, ih]
          simp only [Option.elim, Repaired.letcaseBranchVals, Repaired.semSum]
          rw [hbeq, Repaired.val_eq_of_ty hb, scaleVal_mk hA, addVal_mk hA]
          simp [proj_mk_self, Repaired.semSmul, Repaired.semAdd]

lemma forall2_forall {α β γ : Type} {R : γ → α → β → Prop} [Inhabited γ] :
    ∀ {xs : List α} {ys : List β}, (∀ g, List.Forall₂ (R g) xs ys) →
      List.Forall₂ (fun x y => ∀ g, R g x y) xs ys
  | [], [], _ => List.Forall₂.nil
  | [], _ :: _, h => by cases h default
  | _ :: _, [], h => by cases h default
  | x :: xs, y :: ys, h => by
    refine List.Forall₂.cons (fun g => ?_) (forall2_forall fun g => ?_)
    · cases h g with
      | cons hxy _ => exact hxy
    · cases h g with
      | cons _ htl => exact htl

def CorrectC (fuel : Nat) : Prop :=
  ∀ (t : Term) (c : Circ) (Γ : Ctx) (A : Ty),
    toCircuit fuel t = some c → ∀ b : Bool, Repaired.WTyping b Γ t A → IsGround A →
    ∀ θ : Repaired.Env, Repaired.Models θ Γ →
    Circ.run θ c = Repaired.denote θ t

def CorrectS (fuel : Nat) : Prop :=
  ∀ (xs : List (ℝ × Term)) (cs : List (ℝ × Circ)) (Γ : Ctx) (A : Ty),
    toCircuitSum fuel xs = some cs →
    ∀ b : Bool, (∀ p ∈ xs, Repaired.WTyping b Γ p.2 A) → IsGround A →
    ∀ θ : Repaired.Env, Repaired.Models θ Γ →
    Circ.runMix θ cs = Repaired.denoteSum θ xs

def CorrectB (fuel : Nat) : Prop :=
  ∀ (bs : List Term) (cs : List Circ) (n : Nat) (A : Ty),
    toCircuitBranches fuel bs = some cs →
    ∀ bb : Bool, (∀ b ∈ bs, Repaired.WTyping bb (Ctx.single (.dens n)) b A) → IsGround A →
    ∀ θ : Repaired.Env, ∀ ρ : Op n,
    List.Forall₂ (fun b c => Circ.run (θ.cons ⟨.dens n, ρ⟩) c =
      Repaired.denote (θ.cons ⟨.dens n, ρ⟩) b) bs cs

theorem correct_bundle : ∀ fuel, CorrectC fuel ∧ CorrectS fuel ∧ CorrectB fuel := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro t c Γ A h; simp [toCircuit] at h
    · intro xs cs Γ A h
      cases xs with
      | nil =>
        simp [toCircuitSum] at h
        subst h
        intro _ _ _ _ _
        rfl
      | cons p ps => simp [toCircuitSum] at h
    · intro bs cs n A h
      cases bs with
      | nil =>
        simp [toCircuitBranches] at h
        subst h
        intro _ _ _ _ _
        exact List.Forall₂.nil
      | cons b bs => simp [toCircuitBranches] at h
  | succ fuel ih =>
    obtain ⟨ihC, ihS, ihB⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    ·

          intro t c Γ A h b ht hA θ hθ
          simp only [toCircuit] at h
          split at h
          · -- variable
            cases h
            rfl
          · -- lambda
            simp at h
          · -- application
            rename_i f a
            cases ht with
            | lolliE hfn harg =>
              split at h
              · -- beta
                rename_i A0 B0 body
                have hstep : Step (.app (.lam A0 B0 body) a) (Term.subst (Term.subst0 a) body) :=
                  Step.beta _ _ _ _
                have ht' := Repaired.wtyping_subject_reduction (.lolliE hfn harg) hstep
                rw [beta_denote hθ (.lolliE hfn harg)]
                exact ihC _ _ _ _ h b ht' hA θ hθ
              · -- sumApp
                rename_i xs
                have hstep : Step (.app (.sum xs) a) (.sum (xs.map fun p => (p.1, .app p.2 a))) :=
                  Step.sumApp _ _
                have ht' := Repaired.wtyping_subject_reduction (.lolliE hfn harg) hstep
                rw [hostStep_denote (fuel+1) (.app (.sum xs) a) _ Γ A b (by simp [hostStep]; rfl) (.lolliE hfn harg) θ hθ]
                exact ihC _ _ _ _ h b ht' hA θ hθ
              · split at h
                · rename_i f' hf
                  rename_i hnl hns
                  have hstep : Step (.app f a) (.app f' a) :=
                    Step.appL (hostStep_step _ _ _ hf)
                  have ht' := Repaired.wtyping_subject_reduction (.lolliE hfn harg) hstep
                  have hh : hostStep (fuel + 1) (.app f a) = some (.app f' a) := by
                    simp [hostStep, hf]
                  rw [hostStep_denote (fuel+1) (.app f a) _ Γ A b hh (.lolliE hfn harg) θ hθ]
                  exact ihC _ _ _ _ h b ht' hA θ hθ
                · simp at h
          · -- density
            cases h
            rfl
          · -- unitary
            rename_i m U u
            obtain ⟨cu, hcu, rfl⟩ := Option.map_eq_some_iff.mp h
            cases ht with
            | unitary hle hU hu =>
              have hrun := ihC _ _ _ _ hcu b hu trivial θ hθ
              have hty := Repaired.wtyping_denote_typed hθ hu
              simp only [Circ.run, Repaired.denote, hrun]
              cases hd : Repaired.denote θ u with
              | mk ty val =>
                cases ty with
                | dens n =>
                  simp [Repaired.Val.asDens]
                | meas m' n => simp [hd] at hty
                | lolli A B => simp [hd] at hty
          · -- measurement
            rename_i m u
            obtain ⟨cu, hcu, rfl⟩ := Option.map_eq_some_iff.mp h
            cases ht with
            | meas hle hu =>
              have hrun := ihC _ _ _ _ hcu b hu trivial θ hθ
              have hty := Repaired.wtyping_denote_typed hθ hu
              simp only [Circ.run, Repaired.denote, hrun]
              cases hd : Repaired.denote θ u with
              | mk ty val =>
                cases ty with
                | dens n =>
                  simp [Repaired.Val.asDens]
                | meas m' n => simp [hd] at hty
                | lolli A B => simp [hd] at hty
          · -- tensor
            rename_i u r
            split at h
            · rename_i cu cr hcu hcr
              cases h
              cases ht with
              | tensor hu hr =>
                have hru := ihC _ _ _ _ hcu b hu trivial θ hθ
                have hrr := ihC _ _ _ _ hcr b hr trivial θ hθ
                have htu := Repaired.wtyping_denote_typed hθ hu
                have htr := Repaired.wtyping_denote_typed hθ hr
                simp only [Circ.run, Repaired.denote, hru, hrr]
                cases hdu : Repaired.denote θ u with
                | mk tyu vu =>
                  cases hdr : Repaired.denote θ r with
                  | mk tyr vr =>
                    cases tyu with
                    | dens n =>
                      cases tyr with
                      | dens k => simp [Repaired.Val.asDens]
                      | meas m n => simp [hdr] at htr
                      | lolli A B => simp [hdr] at htr
                    | meas m n => simp [hdu] at htu
                    | lolli A B => simp [hdu] at htu
            · simp at h
          · -- sum
            rename_i xs
            obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
            cases ht with
            | sum hne hsum hxs =>
              simp only [Circ.run]
              rw [ihS xs cs Γ A hcs false ?_ hA θ hθ]
              rfl
              intro p hp
              exact Repaired.wtyping_mono (by simp) (hxs p hp)
          · -- letcase
            rename_i m scrut bs
            split at h
            · rename_i c cs hc hcs
              cases h
              cases ht with
              | letcase hlen hbr hscrut =>
                rename_i n
                have hscr := ihC scrut c Γ (.meas m n) hc b hscrut trivial θ hθ
                have hbrs := ihB bs cs n A hcs b hbr hA θ
                have hmodel : ∀ ρ' : Op n,
                    Repaired.Models (θ.cons ⟨.dens n, ρ'⟩) (Ctx.single (.dens n)) := fun ρ' =>
                  Repaired.Models.cons (fun i C hC => by simp [Ctx.empty] at hC) rfl
                have hswap : List.Forall₂ (fun b c => ∀ ρ' : Op n,
                    Circ.run (θ.cons ⟨.dens n, ρ'⟩) c =
                      Repaired.denote (θ.cons ⟨.dens n, ρ'⟩) b) bs cs := by
                  exact forall2_forall hbrs
                have hne : bs ≠ [] := by
                  intro hb; subst hb
                  have : 2 ^ m ≠ 0 := pow_ne_zero m (by decide)
                  exact this hlen.symm
                have htyb : ∀ bb ∈ bs, ∀ ρ' : Op n,
                    (Repaired.denote (θ.cons ⟨.dens n, ρ'⟩) bb).ty = A :=
                  fun bb hbb ρ' => Repaired.wtyping_denote_typed (hmodel ρ') (hbr bb hbb)
                have hfold : ∀ ρ' : Op n, (branchFold θ m n ρ' cs 0).getD Repaired.defaultVal =
                    ⟨A, Repaired.semSum A (Repaired.letcaseBranchVals θ m n A ρ' 0 bs)⟩ := by
                  intro ρ'
                  rw [branchFold_eq hA θ m n ρ' bs cs 0 hne hswap htyb]
                  rfl
                have hscrTy := Repaired.wtyping_denote_typed hθ hscrut
                have hbranch : Repaired.branchTy θ n bs = A := by
                  cases bs with
                  | nil => exact (hne rfl).elim
                  | cons bb bbs =>
                    simpa [Repaired.branchTy] using Repaired.wtyping_denote_typed (hmodel 0) (hbr bb (by simp))
                simp only [Circ.run, hscr]
                cases hd : Repaired.denote θ scrut with
                | mk ty val =>
                  rw [hd] at hscrTy
                  simp only at hscrTy
                  subst hscrTy
                  simp only [Repaired.denote, hd, ↓reduceIte, hbranch]
                  rw [hbranch]
                  cases hs : val.support.toList with
                  | nil =>
                    have hval : val = 0 := Finsupp.support_eq_empty.mp (by
                      simpa using congrArg List.toFinset hs)
                    subst hval
                    rw [hfold]
                    rw [scaleVal_mk hA]
                    simp
                  | cons ρ ρs =>
                    simp only [List.map_cons, List.cons_ne_nil, reduceCtorEq, ↓reduceIte]
                    rw [valMix_mk hA]
                    · simp only [Option.getD_some]
                      refine congrArg (Repaired.Val.mk A) ?_
                      rw [Repaired.semSum_eq_sum]
                      simp only [List.map_map, Function.comp_def, hfold, proj_mk_self]
                      rw [Finsupp.sum]
                      have hnd : (ρ :: ρs).Nodup := hs ▸ Finset.nodup_toList _
                      simp only [List.map_cons, List.map_map, Function.comp_def, proj_mk_self]
                      rw [← List.map_cons (f := fun x => val x • Repaired.semSum A (Repaired.letcaseBranchVals θ m n A x 0 bs))]
                      rw [← List.sum_toFinset _ hnd, ← hs, Finset.toList_toFinset]
                    · simp
                    · intro p hp
                      rcases List.mem_cons.mp hp with rfl | hp
                      · rw [hfold]
                      · obtain ⟨ρ', _, rfl⟩ := List.mem_map.mp hp
                        rw [hfold]
            · simp at h
          · -- let
 
            rename_i n src body
            split at h
            · rename_i csrc cbody hsrc hbody
              cases h
              cases ht with
              | qlet htρ hbodyTy =>
                have hs := ihC src csrc Γ (.dens n) hsrc b htρ trivial θ hθ
                have hsrcTy := Repaired.wtyping_denote_typed hθ htρ
                simp only [Circ.run, hs]
                cases hd : Repaired.denote θ src with
                | mk ty val =>
                  rw [hd] at hsrcTy
                  simp only at hsrcTy
                  subst hsrcTy
                  simp only [Repaired.Val.asDens]
                  rw [dif_pos trivial]
                  have hzeros : (List.replicate n (⟨.dens 1, (0 : Op 1)⟩ : Repaired.Val)).length = n := by simp
                  have hzty : ∀ v ∈ List.replicate n (⟨.dens 1, (0 : Op 1)⟩ : Repaired.Val), v.ty = .dens 1 := by
                    intro v hv; simp at hv; simp [hv]
                  have hbodyTyA := Repaired.wtyping_denote_typed (Repaired.Models.consN hθ hzeros hzty) hbodyTy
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
                      Circ.run (θ.consList (p.2.map fun σ => ⟨.dens 1, σ⟩)) cbody =
                        Repaired.denote (θ.consList (p.2.map fun σ => ⟨.dens 1, σ⟩)) body :=
                    fun p hp => ihC body cbody _ A hbody b hbodyTy hA _ (hmodelF p hp)
                  have htyF : ∀ p ∈ combinedDecomposition n (castOp (rfl : n = n) val),
                      (Repaired.denote (θ.consList (p.2.map fun σ => ⟨.dens 1, σ⟩)) body).ty = A :=
                    fun p hp => Repaired.wtyping_denote_typed (hmodelF p hp) hbodyTy
                  simp only [Repaired.denote, hd, Repaired.Val.asDens, dif_pos trivial]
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
                    simp only [hrun p hp]
                  · simpa using combinedDecomposition_ne_nil n (castOp (rfl : n = n) val)
                  · intro q hq
                    simp only [List.mem_map] at hq
                    obtain ⟨p, hp, rfl⟩ := hq
                    rw [hrun p hp]
                    exact htyF p hp
            · simp at h
    ·

          intro xs cs Γ A h bb hxs hA θ hθ
          cases xs with
          | nil =>
            simp [toCircuitSum] at h
            subst h
            rfl
          | cons p ps =>
            simp only [toCircuitSum] at h
            split at h
            · rename_i c ccs hc hccs
              cases h
              have hp := hxs p (by simp)
              have hpc := ihC p.2 c Γ A hc bb hp hA θ hθ
              have hrest := ihS ps ccs Γ A hccs bb (fun q hq => hxs q (by simp [hq])) hA θ hθ
              have hty := Repaired.wtyping_denote_typed hθ hp
              have hsame := sameTy_of_wtyping (b := bb) hθ ps (fun q hq => Repaired.wtyping_mono (by intro h; simp_all) (hxs q (by simp [hq])))
              cases ps with
              | nil =>
                simp [toCircuitSum] at hccs
                subst hccs
                simp only [Circ.runMix, Repaired.denote, Repaired.denoteSum, hpc]
                cases hd : Repaired.denote θ p.2 with
                | mk ty val =>
                  cases ty <;> simp [scaleVal, Repaired.semSum, Repaired.semAdd, Repaired.semSmul, Repaired.semZero, Repaired.Val.proj, Repaired.sameTy, Repaired.summandSem]
                  · exfalso
                    have := hA
                    rw [← hty, hd] at this
                    exact this
              | cons q qs =>
                simp only [Circ.runMix]
                cases ccs with
                | nil =>
                  unfold toCircuitSum at hccs
                  repeat' split at hccs
                  all_goals simp_all
                | cons c0 cs0 =>
                  simp only [hpc]
                  rw [hrest]
                  have hq := hxs q (by simp)
                  have hsameP : Repaired.sameTy θ A (p :: q :: qs) = true :=
                    sameTy_of_wtyping (b := bb) hθ (p :: q :: qs) (fun r hr => Repaired.wtyping_mono (by intro hh; simp_all) (hxs r hr))
                  have hsameR : Repaired.sameTy θ A (q :: qs) = true :=
                    sameTy_of_wtyping (b := bb) hθ (q :: qs) (fun r hr => Repaired.wtyping_mono (by intro hh; simp_all) (hxs r (by simp [hr])))
                  have htq := Repaired.wtyping_denote_typed hθ hq
                  have htp := Repaired.wtyping_denote_typed hθ hp
                  have hsameTail : Repaired.sameTy θ (Repaired.denote θ q.2).ty qs = true := by
                    have := hsameR
                    simp [Repaired.sameTy, htq, htp] at this ⊢
                    exact this
                  have hsameTail2 : Repaired.sameTy θ (Repaired.denote θ p.2).ty (q :: qs) = true := by
                    rw [htp]; exact hsameR
                  simp only [Repaired.denoteSum, hsameTail, hsameTail2, ↓reduceIte]
                  rw [htp, htq]
                  cases hd : Repaired.denote θ p.2 with
                  | mk ty val =>
                    have hty' : ty = A := by simpa [hd] using htp
                    subst hty'
                    cases ty
                    all_goals try rw [htq]
                    all_goals try simp [scaleVal, addVal, Repaired.semSum, Repaired.semAdd, Repaired.semSmul, Repaired.Val.proj, Repaired.summandSem, htq, castOp]
                    all_goals try (simp [IsGround] at hA)
                    all_goals (
                      have hc : ∀ {n : Nat} (h : n = n) (μ : Op n →₀ ℝ), Finsupp.mapDomain (castOp h) μ = μ := by
                        intro n h μ
                        have hr : h = rfl := Subsingleton.elim _ _
                        rw [hr]
                        rw [show castOp (rfl : n = n) = id from rfl, Finsupp.mapDomain_id]
                      exact hc _ _)
            · simp at h

    ·

          intro bs cs n A h bb hbs hA θ ρ
          cases bs with
          | nil =>
            simp [toCircuitBranches] at h
            subst h
            exact List.Forall₂.nil
          | cons b bs =>
            simp only [toCircuitBranches] at h
            split at h
            · rename_i c ccs hc hccs
              cases h
              refine List.Forall₂.cons ?_ ?_
              · exact ihC b c _ A hc bb (hbs b (by simp)) hA _
                  (Repaired.Models.cons (fun i C hC => by simp [Ctx.empty] at hC) rfl)
              · exact ihB bs ccs n A hccs bb (fun x hx => hbs x (by simp [hx])) hA θ ρ
            · simp at h

theorem toCircuit_correct (fuel : Nat) : CorrectC fuel := (correct_bundle fuel).1
/-- The circuit operational semantics agrees with the repaired denotational
semantics on every closed ground term that translates to a circuit. -/
theorem circuit_semantics_agrees (fuel : Nat) : CorrectC fuel := toCircuit_correct fuel

theorem toCircuitSum_correct (fuel : Nat) : CorrectS fuel := (correct_bundle fuel).2.1
theorem toCircuitBranches_correct (fuel : Nat) : CorrectB fuel := (correct_bundle fuel).2.2

end LambdaRhoCirc.Circuit
