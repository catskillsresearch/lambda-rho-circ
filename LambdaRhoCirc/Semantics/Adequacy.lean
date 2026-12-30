module

public import LambdaRhoCirc.Semantics.Soundness
public import LambdaRhoCirc.Semantics.Progress
public import LambdaRhoCirc.Semantics.Repaired.Soundness
public import LambdaRhoCirc.Semantics.Repaired.Substitution

/-!
# Adequacy (Theorem 5.5)

Definition 5.1 and Theorem 5.5 of arXiv:2608.29380, stated for the original
semantics of Section 4.
-/

@[expose] public section

namespace LambdaRhoCirc

/-- Contexts: terms with a single hole, Definition 5.1. A hole under a binder
is filled without lifting, which is harmless because Definition 5.1 plugs in
closed terms. -/
inductive Ctx' where
  | hole : Ctx'
  | lam (A B : Ty) (body : Ctx') : Ctx'
  | appL (fn : Ctx') (arg : Term) : Ctx'
  | appR (fn : Term) (arg : Ctx') : Ctx'
  | unitary (m : Nat) (U : Op m) (t : Ctx') : Ctx'
  | meas (m : Nat) (t : Ctx') : Ctx'
  | tensorL (t : Ctx') (r : Term) : Ctx'
  | tensorR (t : Term) (r : Ctx') : Ctx'
  | sumAt (pref : List (ℝ × Term)) (p : ℝ) (t : Ctx') (suff : List (ℝ × Term)) : Ctx'
  | letcaseScrut (m : Nat) (scrut : Ctx') (branches : List Term) : Ctx'
  | letcaseBranch (m : Nat) (scrut : Term) (pref : List Term) (b : Ctx') (suff : List Term) : Ctx'
  | qletSrc (n : Nat) (src : Ctx') (body : Term) : Ctx'
  | qletBody (n : Nat) (src : Term) (body : Ctx') : Ctx'

/-- Plug a term into the hole. -/
def Ctx'.plug : Ctx' → Term → Term
  | .hole, t => t
  | .lam A B body, t => .lam A B (body.plug t)
  | .appL fn arg, t => .app (fn.plug t) arg
  | .appR fn arg, t => .app fn (arg.plug t)
  | .unitary m U s, t => .unitary m U (s.plug t)
  | .meas m s, t => .meas m (s.plug t)
  | .tensorL s r, t => .tensor (s.plug t) r
  | .tensorR s r, t => .tensor s (r.plug t)
  | .sumAt pref p s suff, t => .sum (pref ++ (p, s.plug t) :: suff)
  | .letcaseScrut m s bs, t => .letcase m (s.plug t) bs
  | .letcaseBranch m s pref b suff, t => .letcase m s (pref ++ b.plug t :: suff)
  | .qletSrc n s body, t => .qlet n (s.plug t) body
  | .qletBody n s body, t => .qlet n s (body.plug t)

/-- Replace the hole by the variable `k`, lifting under binders. Used to type
the context: `[·] : A ⊢ C : n`. -/
def Ctx'.fillVar : Ctx' → Nat → Term
  | .hole, k => .var k
  | .lam A B body, k => .lam A B (body.fillVar (k + 1))
  | .appL fn arg, k => .app (fn.fillVar k) arg
  | .appR fn arg, k => .app fn (arg.fillVar k)
  | .unitary m U s, k => .unitary m U (s.fillVar k)
  | .meas m s, k => .meas m (s.fillVar k)
  | .tensorL s r, k => .tensor (s.fillVar k) r
  | .tensorR s r, k => .tensor s (r.fillVar k)
  | .sumAt pref p s suff, k => .sum (pref ++ (p, s.fillVar k) :: suff)
  | .letcaseScrut m s bs, k => .letcase m (s.fillVar k) bs
  | .letcaseBranch m s pref b suff, k => .letcase m s (pref ++ b.fillVar (k + 1) :: suff)
  | .qletSrc n s body, k => .qlet n (s.fillVar k) body
  | .qletBody n s body, k => .qlet n s (body.fillVar (k + n))

/-- Observational equivalence, Definition 5.1. -/
def ObsEq (A : Ty) (t r : Term) : Prop :=
  ∀ (C : Ctx') (n : Nat),
    Typing (Ctx.single A) (C.fillVar 0) (.dens n) →
    ∃ (k : Nat) (ρ : Op k), IsDensity ρ ∧
      Steps (C.plug t) (.dens k ρ) ∧ Steps (C.plug r) (.dens k ρ)

/-- Theorem 5.5 (Adequacy), as stated, for the original semantics. -/
def AdequacyStatement : Prop :=
  ∀ (A : Ty) (t r : Term) (θ : Env),
    Typing Ctx.empty t A → Typing Ctx.empty r A →
    denote θ t = denote θ r → ObsEq A t r

namespace AdequacyCE

open SoundnessCE

/-- The branches of the soundness counterexample, both the bound variable. -/
noncomputable abbrev bs : List Term := soundnessBranches

/-- The `letcase` on a single measurement `π¹ ρ`. -/
noncomputable def caseOf (w : Term) : Term := .letcase 1 w bs

/-- Its reduct by the main `letcase` rule. -/
noncomputable def redOf (ρ : Op 2) : Term :=
  .sum ((List.finRange (2 ^ 1)).map fun i =>
    let π := padRight (by decide : 1 ≤ 2) (basisProj 1 i)
    (bornProb π ρ, Term.dens 2 (postMeas π ρ)))

lemma subst0_var0 (d : Term) : Term.subst (Term.subst0 d) (.var 0) = d := rfl

lemma redOf_eq (ρ : Op 2) : redOf ρ = .sum
    (List.map
      (fun i =>
        let π := padRight (by decide : 1 ≤ 2) (basisProj 1 i)
        let p := bornProb π ρ
        let ρi := postMeas π ρ
        (p, Term.subst (Term.subst0 (.dens 2 ρi)) (bs.getD i.val (.dens 2 ρi))))
      (List.finRange (2 ^ 1))) := by
  simp only [redOf]
  congr 1

lemma case_step (ρ : Op 2) : Step (caseOf (.meas 1 (.dens 2 ρ))) (redOf ρ) := by
  have h := Step.letcaseMeas 1 2 (by decide) ρ bs (by simp [bs, soundnessBranches])
  rw [redOf_eq]
  exact h

lemma not_step_dens (n : Nat) (ρ : Op n) : ¬ ∃ r, Step (.dens n ρ) r := by
  intro ⟨_, h⟩; cases h

lemma not_step_measDens (m n : Nat) (ρ : Op n) : ¬ ∃ r, Step (.meas m (.dens n ρ)) r := by
  rintro ⟨_, h⟩
  obtain ⟨t', ht'⟩ := step_meas_inv h
  exact not_step_dens n ρ ⟨t', ht'⟩

/-- A `letcase` on a single measurement reduces only by the main rule. -/
lemma case_step_inv (ρ : Op 2) {u : Term} (h : Step (caseOf (.meas 1 (.dens 2 ρ))) u) :
    u = redOf ρ := by
  generalize hc : caseOf (Term.meas 1 (Term.dens 2 ρ)) = c at h
  cases h
  case letcaseMeas m n hle ρ' branches hlen =>
      simp only [caseOf] at hc
      injection hc with hm hscr hbr
      subst hm
      subst hbr
      injection hscr with _ hd
      cases hd
      rw [redOf_eq]
  case letcaseSum m xs branches hhat =>
      simp [caseOf] at hc
  case letcaseScrut hstep =>
      simp only [caseOf] at hc
      injection hc with _ h1 _
      subst h1
      exact absurd ⟨_, hstep⟩ (not_step_measDens 1 2 ρ)
  all_goals simp [caseOf] at hc

lemma finRange_two : List.finRange (2 ^ 1) = [⟨0, by decide⟩, ⟨1, by decide⟩] := by decide

lemma redOf_explicit (ρ : Op 2) :
    redOf ρ = .sum [(bornProb π0 ρ, .dens 2 (postMeas π0 ρ)),
      (bornProb π1m ρ, .dens 2 (postMeas π1m ρ))] := by
  simp only [redOf, finRange_two, List.map_cons, List.map_nil]
  rfl

lemma post_rhoPlus_one : postMeas π1m rhoPlus = maximallyMixed 2 := by
  simp [postMeas, born1_rhoPlus]

lemma post_rhoMinus_one : postMeas π1m rhoMinus = maximallyMixed 2 := by
  simp [postMeas, born1_rhoMinus]

lemma post_rhoOne_zero : postMeas π0 rhoOne = maximallyMixed 2 := by
  simp [postMeas, born0_rhoOne]

lemma maximallyMixed_apply (n : Nat) (i j : Qubit n) :
    maximallyMixed n i j = if i = j then ((2 ^ n : ℕ) : ℂ)⁻¹ else 0 := by
  simp [maximallyMixed, Matrix.smul_apply, Matrix.one_apply]

lemma rhoPlus_ne_mixed : rhoPlus ≠ maximallyMixed 2 := by
  intro h
  have := congrFun (congrFun h ⟨0, by decide⟩) ⟨1, by decide⟩
  simp [rhoPlus_apply, maximallyMixed_apply] at this

lemma rhoMinus_ne_mixed : rhoMinus ≠ maximallyMixed 2 := by
  intro h
  have := congrFun (congrFun h ⟨0, by decide⟩) ⟨1, by decide⟩
  simp [rhoMinus_apply, maximallyMixed_apply] at this

lemma rhoOne_ne_mixed : rhoOne ≠ maximallyMixed 2 := by
  intro h
  have := congrFun (congrFun h ⟨0, by decide⟩) ⟨0, by decide⟩
  simp [rhoOne_apply, maximallyMixed_apply] at this

lemma dens_inj {n m : Nat} {ρ : Op n} {σ : Op m} (h : Term.dens n ρ = Term.dens m σ) :
    n = m ∧ HEq ρ σ := by
  cases h; exact ⟨rfl, HEq.rfl⟩

/-- Splitting a list `pref ++ a :: mid ++ b :: suff` of length two. -/
lemma two_split {α : Type} {pref mid suff : List α} {a b x y : α}
    (h : pref ++ a :: mid ++ b :: suff = [x, y]) :
    pref = [] ∧ mid = [] ∧ suff = [] ∧ a = x ∧ b = y := by
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have hp : pref = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hm : mid = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hs : suff = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hp; subst hm; subst hs
  simp only [List.nil_append] at h
  injection h with h1 h2
  injection h2 with h3 _
  exact ⟨rfl, rfl, rfl, h1, h3⟩

lemma pair_dens_eq {p q : ℝ} {n m : Nat} {ρ : Op n} {σ : Op m}
    (h : (p, Term.dens n ρ) = (q, Term.dens m σ)) : p = q ∧ n = m ∧ HEq ρ σ := by
  injection h with h1 h2
  exact ⟨h1, (dens_inj h2).1, (dens_inj h2).2⟩

lemma step_sum_inv' {xs : List (ℝ × Term)} {u : Term} (h : Step (.sum xs) u) :
    (∃ pref p t suff t', xs = pref ++ (p, t) :: suff ∧ Step t t' ∧
        u = .sum (pref ++ (p, t') :: suff)) ∨
      (∃ n, ∃ ys : List (ℝ × Op n), xs = ys.map (fun p => (p.1, Term.dens n p.2)) ∧
        u = .dens n (weightedSum ys)) ∨
      (∃ p t, ∃ ps : List ℝ, xs = (p, t) :: ps.map (fun q => (q, t)) ∧ u = t) ∨
      (∃ pref mid suff p q t, xs = pref ++ (p, t) :: mid ++ (q, t) :: suff ∧
        u = .sum (pref ++ (p + q, t) :: mid ++ suff)) := by
  cases h
  case sumDens ys => exact Or.inr (Or.inl ⟨_, ys, rfl, rfl⟩)
  case sumSame =>
      rename_i p ps
      exact Or.inr (Or.inr (Or.inl ⟨p, u, ps, rfl, rfl⟩))
  case sumMerge =>
      rename_i pref mid suff p q t
      exact Or.inr (Or.inr (Or.inr ⟨pref, mid, suff, p, q, t, rfl, rfl⟩))
  case sumAt =>
      rename_i pref p t t' suff hstep
      exact Or.inl ⟨pref, p, t, suff, t', rfl, hstep, rfl⟩

lemma sum_two_dens_inv (p q : ℝ) (ρ σ : Op 2) {u : Term}
    (hne : ρ ≠ σ) (h : Step (.sum [(p, .dens 2 ρ), (q, .dens 2 σ)]) u) :
    u = .dens 2 (weightedSum [(p, ρ), (q, σ)]) := by
  rcases step_sum_inv' h with ⟨pref, p', t, suff, t', hxs, hstep, hu⟩ | ⟨n, ys, hys, hu⟩ |
    ⟨p', t, ps, hsame, hu⟩ | ⟨pref, mid, suff, p', q', t, hmerge, hu⟩
  · exfalso
    have hmem : (p', t) ∈ [(p, Term.dens 2 ρ), (q, Term.dens 2 σ)] := by
      rw [hxs]; simp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h1 | h1
    · have : t = .dens 2 ρ := congrArg Prod.snd h1
      subst this
      exact not_step_dens 2 ρ ⟨_, hstep⟩
    · have : t = .dens 2 σ := congrArg Prod.snd h1
      subst this
      exact not_step_dens 2 σ ⟨_, hstep⟩
  · rcases ys with _ | ⟨⟨a, A⟩, _ | ⟨⟨b, B⟩, tl⟩⟩
    · simp at hys
    · simp at hys
    · rcases tl with _ | ⟨c, tl'⟩
      · simp only [List.map_cons, List.map_nil] at hys
        injection hys with e1 hrest
        injection hrest with e2 _
        obtain ⟨rfl, hn, hA⟩ := pair_dens_eq e1.symm
        obtain ⟨rfl, -, hB⟩ := pair_dens_eq e2.symm
        subst hn
        cases hA; cases hB
        exact hu
      · simp at hys
  · rcases ps with _ | ⟨a, _ | ⟨b, ps'⟩⟩
    · simp at hsame
    · simp only [List.map_cons, List.map_nil] at hsame
      injection hsame with e1 hrest
      injection hrest with e2 _
      exfalso
      refine hne ?_
      have d1 : Term.dens 2 ρ = t := (Prod.mk.inj e1).2
      have d2 : Term.dens 2 σ = t := (Prod.mk.inj e2).2
      have := d1.trans d2.symm
      injection this
    · simp at hsame
  · obtain ⟨-, -, -, ha, hb⟩ := two_split hmerge.symm
    exfalso
    refine hne ?_
    have d1 : t = Term.dens 2 ρ := congrArg Prod.snd ha
    have d2 : t = Term.dens 2 σ := congrArg Prod.snd hb
    injection d1.symm.trans d2

/-- A component of the outer sum: the unreduced case, its reduct, or the
collapsed density. -/
def Comp (ρ : Op 2) (D : Op 2) (t : Term) : Prop :=
  t = caseOf (.meas 1 (.dens 2 ρ)) ∨ t = redOf ρ ∨ t = .dens 2 D

lemma weighted_two (p q : ℝ) (ρ σ : Op 2) :
    weightedSum [(p, ρ), (q, σ)] = (p : ℂ) • ρ + (q : ℂ) • σ := by
  simp [weightedSum]

lemma collapsed_plus : weightedSum [(bornProb π0 rhoPlus, postMeas π0 rhoPlus),
    (bornProb π1m rhoPlus, postMeas π1m rhoPlus)] = rhoPlus := by
  rw [weighted_two, born0_rhoPlus, born1_rhoPlus, post_rhoPlus]
  simp

lemma collapsed_minus : weightedSum [(bornProb π0 rhoMinus, postMeas π0 rhoMinus),
    (bornProb π1m rhoMinus, postMeas π1m rhoMinus)] = rhoMinus := by
  rw [weighted_two, born0_rhoMinus, born1_rhoMinus, post_rhoMinus]
  simp

lemma collapsed_one : weightedSum [(bornProb π0 rhoOne, postMeas π0 rhoOne),
    (bornProb π1m rhoOne, postMeas π1m rhoOne)] = rhoOne := by
  rw [weighted_two, born0_rhoOne, born1_rhoOne, post_rhoOne]
  simp

/-- The reduct of a case reduces only to its collapsed density, when the two
post-measurement states differ. -/
lemma redOf_step_inv (ρ : Op 2) (hne : postMeas π0 ρ ≠ postMeas π1m ρ) {u : Term}
    (h : Step (redOf ρ) u) :
    u = .dens 2 (weightedSum [(bornProb π0 ρ, postMeas π0 ρ), (bornProb π1m ρ, postMeas π1m ρ)]) := by
  rw [redOf_explicit] at h
  exact sum_two_dens_inv _ _ _ _ hne h

lemma plus_posts_ne : postMeas π0 rhoPlus ≠ postMeas π1m rhoPlus := by
  rw [post_rhoPlus, post_rhoPlus_one]; exact rhoPlus_ne_mixed

lemma minus_posts_ne : postMeas π0 rhoMinus ≠ postMeas π1m rhoMinus := by
  rw [post_rhoMinus, post_rhoMinus_one]; exact rhoMinus_ne_mixed

lemma one_posts_ne : postMeas π0 rhoOne ≠ postMeas π1m rhoOne := by
  rw [post_rhoOne_zero, post_rhoOne]; exact Ne.symm rhoOne_ne_mixed

lemma rhoPlus_ne_rhoMinus : rhoPlus ≠ rhoMinus := by
  intro h
  have := congrFun (congrFun h ⟨0, by decide⟩) ⟨1, by decide⟩
  simp [rhoPlus_apply, rhoMinus_apply] at this
  norm_num at this

lemma rhoPlus_ne_rhoOne : rhoPlus ≠ rhoOne := by
  intro h
  have := congrFun (congrFun h ⟨0, by decide⟩) ⟨1, by decide⟩
  simp [rhoPlus_apply, rhoOne_apply] at this

lemma rhoMinus_ne_rhoOne : rhoMinus ≠ rhoOne := by
  intro h
  have := congrFun (congrFun h ⟨0, by decide⟩) ⟨1, by decide⟩
  simp [rhoMinus_apply, rhoOne_apply] at this

lemma block_ne_rhoOne : block ≠ rhoOne := by
  intro h
  have := congrFun (congrFun h ⟨0, by decide⟩) ⟨1, by decide⟩
  rw [block_apply] at this
  simp [rhoPlus_apply, rhoMinus_apply, rhoOne_apply] at this
  norm_num at this

/-- The outer sum with its three components in the given states. -/
def outer (t1 t2 t3 : Term) : Term := .sum [(1, t1), (-1, t2), (1, t3)]

lemma right_eq_outer : soundnessRight = outer (caseOf wPlus) (caseOf wMinus) (caseOf wOne) := rfl

lemma wPlus_eq : wPlus = .meas 1 (.dens 2 rhoPlus) := rfl
lemma wMinus_eq : wMinus = .meas 1 (.dens 2 rhoMinus) := rfl
lemma wOne_eq : wOne = .meas 1 (.dens 2 rhoOne) := rfl

/-- Shape of a component: `0` unreduced case, `1` reduct, `2` collapsed. -/
noncomputable def compShape (ρ : Op 2) (D : Op 2) : Nat → Term
  | 0 => caseOf (.meas 1 (.dens 2 ρ))
  | 1 => redOf ρ
  | _ => .dens 2 D

lemma shape_ne_of_dens {ρ : Op 2} {D : Op 2} {k : Nat} (hk : k < 2) {n : Nat} {σ : Op n} :
    compShape ρ D k ≠ .dens n σ := by
  interval_cases k <;> simp [compShape, caseOf, redOf]

lemma shape_ne_of_sum {ρ : Op 2} {D : Op 2} {xs : List (ℝ × Term)} :
    compShape ρ D 0 ≠ .sum xs := by
  simp [compShape, caseOf]

lemma redOf_head (ρ : Op 2) :
    redOf ρ = .sum ((bornProb π0 ρ, .dens 2 (postMeas π0 ρ)) ::
      [(bornProb π1m ρ, .dens 2 (postMeas π1m ρ))]) := redOf_explicit ρ

/-- Components coming from different measurement states are distinct, unless
both are collapsed and the collapsed matrices agree. -/
lemma comp_ne (ρ ρ' D D' : Op 2) (k k' : Nat) (hk : k ≤ 2) (hk' : k' ≤ 2)
    (hcase : compShape ρ D 0 ≠ compShape ρ' D' 0)
    (hred : compShape ρ D 1 ≠ compShape ρ' D' 1)
    (hdens : D ≠ D') :
    compShape ρ D k ≠ compShape ρ' D' k' := by
  interval_cases k <;> interval_cases k' <;> simp_all [compShape, caseOf, redOf]

lemma case_shape_ne (ρ ρ' D D' : Op 2) (h : ρ ≠ ρ') :
    compShape ρ D 0 ≠ compShape ρ' D' 0 := by
  simp only [compShape, caseOf, ne_eq]
  intro e
  injection e with _ e1 _
  injection e1 with _ e2
  injection e2 with _ e3
  exact h e3

lemma red_shape_ne (ρ ρ' D D' : Op 2)
    (h : postMeas π0 ρ ≠ postMeas π0 ρ') :
    compShape ρ D 1 ≠ compShape ρ' D' 1 := by
  simp only [compShape]
  rw [redOf_head, redOf_head]
  intro e
  apply h
  injection e with e1
  injection e1 with e2 _
  have := (Prod.mk.inj e2).2
  injection this with _ h3

lemma post0_plus_ne_minus : postMeas π0 rhoPlus ≠ postMeas π0 rhoMinus := by
  rw [post_rhoPlus, post_rhoMinus]; exact rhoPlus_ne_rhoMinus

lemma post0_plus_ne_one : postMeas π0 rhoPlus ≠ postMeas π0 rhoOne := by
  rw [post_rhoPlus, post_rhoOne_zero]; exact rhoPlus_ne_mixed

lemma post0_minus_ne_one : postMeas π0 rhoMinus ≠ postMeas π0 rhoOne := by
  rw [post_rhoMinus, post_rhoOne_zero]; exact rhoMinus_ne_mixed

/-- Terms reachable from `soundnessRight`: an outer sum whose components are
in some shape, or the collapsed `block`. -/
def ReachR (t : Term) : Prop :=
  (∃ k1 k2 k3, k1 ≤ 2 ∧ k2 ≤ 2 ∧ k3 ≤ 2 ∧
    t = outer (compShape rhoPlus rhoPlus k1) (compShape rhoMinus rhoMinus k2)
      (compShape rhoOne rhoOne k3)) ∨
  t = .dens 2 block

lemma weighted_three (a b c : ℝ) (A B C : Op 2) :
    weightedSum [(a, A), (b, B), (c, C)] = (a : ℂ) • A + (b : ℂ) • B + (c : ℂ) • C := by
  simp [weightedSum]
  abel

lemma block_weighted : weightedSum [(1, rhoPlus), (-1, rhoMinus), (1, rhoOne)] = block := by
  rw [weighted_three]
  simp [block]
  module

/-- A step inside a component advances its shape. -/
lemma comp_step (ρ D : Op 2) (k : Nat) (hk : k ≤ 2)
    (hne : postMeas π0 ρ ≠ postMeas π1m ρ)
    (hD : weightedSum [(bornProb π0 ρ, postMeas π0 ρ), (bornProb π1m ρ, postMeas π1m ρ)] = D)
    {u : Term} (h : Step (compShape ρ D k) u) :
    ∃ k', k' ≤ 2 ∧ u = compShape ρ D k' := by
  interval_cases k
  · refine ⟨1, by decide, ?_⟩
    simp only [compShape] at h ⊢
    exact case_step_inv ρ h
  · refine ⟨2, by decide, ?_⟩
    simp only [compShape] at h ⊢
    rw [redOf_step_inv ρ hne h, hD]
  · simp only [compShape] at h
    exact absurd ⟨_, h⟩ (not_step_dens 2 D)

lemma three_split {α : Type} {pref mid suff : List α} {a b x y z : α}
    (h : pref ++ a :: mid ++ b :: suff = [x, y, z]) :
    (pref = [] ∧ mid = [] ∧ a = x ∧ b = y) ∨
    (pref = [] ∧ suff = [] ∧ a = x ∧ b = z) ∨
    (mid = [] ∧ suff = [] ∧ a = y ∧ b = z) := by
  rcases pref with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, pref'⟩⟩⟩ <;>
  rcases mid with _ | ⟨m0, _ | ⟨m1, mid'⟩⟩ <;>
  rcases suff with _ | ⟨s0, _ | ⟨s1, suff'⟩⟩ <;>
  simp_all

lemma at_split {α : Type} {pref suff : List α} {a x y z : α}
    (h : pref ++ a :: suff = [x, y, z]) :
    (pref = [] ∧ a = x) ∨ (pref = [x] ∧ a = y) ∨ (pref = [x, y] ∧ a = z) := by
  rcases pref with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, pref'⟩⟩⟩ <;> simp_all

lemma pair_eq {α β : Type} {a c : α} {b d : β} (h : (a, b) = (c, d)) : a = c ∧ b = d :=
  Prod.mk.inj h

/-- Distinctness of components from the three measurement states. -/
lemma comp12_ne (k1 k2 : Nat) (h1 : k1 ≤ 2) (h2 : k2 ≤ 2) :
    compShape rhoPlus rhoPlus k1 ≠ compShape rhoMinus rhoMinus k2 :=
  comp_ne _ _ _ _ _ _ h1 h2 (case_shape_ne _ _ _ _ rhoPlus_ne_rhoMinus)
    (red_shape_ne _ _ _ _ post0_plus_ne_minus) rhoPlus_ne_rhoMinus

lemma comp13_ne (k1 k3 : Nat) (h1 : k1 ≤ 2) (h3 : k3 ≤ 2) :
    compShape rhoPlus rhoPlus k1 ≠ compShape rhoOne rhoOne k3 :=
  comp_ne _ _ _ _ _ _ h1 h3 (case_shape_ne _ _ _ _ rhoPlus_ne_rhoOne)
    (red_shape_ne _ _ _ _ post0_plus_ne_one) rhoPlus_ne_rhoOne

lemma comp23_ne (k2 k3 : Nat) (h2 : k2 ≤ 2) (h3 : k3 ≤ 2) :
    compShape rhoMinus rhoMinus k2 ≠ compShape rhoOne rhoOne k3 :=
  comp_ne _ _ _ _ _ _ h2 h3 (case_shape_ne _ _ _ _ rhoMinus_ne_rhoOne)
    (red_shape_ne _ _ _ _ post0_minus_ne_one) rhoMinus_ne_rhoOne

lemma outer_step (k1 k2 k3 : Nat) (h1 : k1 ≤ 2) (h2 : k2 ≤ 2) (h3 : k3 ≤ 2) {u : Term}
    (h : Step (outer (compShape rhoPlus rhoPlus k1) (compShape rhoMinus rhoMinus k2)
      (compShape rhoOne rhoOne k3)) u) : ReachR u := by
  set t1 := compShape rhoPlus rhoPlus k1
  set t2 := compShape rhoMinus rhoMinus k2
  set t3 := compShape rhoOne rhoOne k3
  have h12 : t1 ≠ t2 := comp12_ne k1 k2 h1 h2
  have h13 : t1 ≠ t3 := comp13_ne k1 k3 h1 h3
  have h23 : t2 ≠ t3 := comp23_ne k2 k3 h2 h3
  rcases step_sum_inv' h with ⟨pref, p', t, suff, t', hxs, hstep, hu⟩ | ⟨n, ys, hys, hu⟩ |
    ⟨p', t, ps, hsame, hu⟩ | ⟨pref, mid, suff, p', q', t, hmerge, hu⟩
  · -- congruence in one summand
    have hxs' : pref ++ (p', t) :: suff = [(1, t1), (-1, t2), (1, t3)] := hxs.symm
    rcases at_split hxs' with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩
    · have ht : t = t1 := (pair_eq ha).2
      subst ht
      obtain ⟨k', hk', hu'⟩ := comp_step rhoPlus rhoPlus k1 h1 plus_posts_ne collapsed_plus hstep
      left
      refine ⟨k', k2, k3, hk', h2, h3, ?_⟩
      simp only [List.nil_append] at hxs'
      injection hxs' with _ es
      have hp : p' = 1 := (pair_eq ha).1
      subst hp
      rw [hu, hu']
      simp [outer, es, t2, t3]
    · have ht : t = t2 := (pair_eq ha).2
      subst ht
      obtain ⟨k', hk', hu'⟩ := comp_step rhoMinus rhoMinus k2 h2 minus_posts_ne collapsed_minus hstep
      left
      refine ⟨k1, k', k3, h1, hk', h3, ?_⟩
      simp only [List.cons_append, List.nil_append] at hxs'
      injection hxs' with _ hrest
      injection hrest with _ es
      have hp : p' = -1 := (pair_eq ha).1
      subst hp
      rw [hu, hu']
      simp [outer, es, t1, t3]
    · have ht : t = t3 := (pair_eq ha).2
      subst ht
      obtain ⟨k', hk', hu'⟩ := comp_step rhoOne rhoOne k3 h3 one_posts_ne collapsed_one hstep
      left
      refine ⟨k1, k2, k', h1, h2, hk', ?_⟩
      simp only [List.cons_append, List.nil_append] at hxs'
      injection hxs' with _ hrest
      injection hrest with _ hrest2
      injection hrest2 with _ es
      have hs : suff = [] := by
        simpa using congrArg List.length es
      have hp : p' = 1 := (pair_eq ha).1
      subst hp
      rw [hu, hu']
      simp [outer, hs, t1, t2]
  · -- collapse of three density terms
    rcases ys with _ | ⟨⟨a, A⟩, _ | ⟨⟨b, B⟩, _ | ⟨⟨c, C⟩, tl⟩⟩⟩
    · simp [outer] at hys
    · simp [outer] at hys
    · simp [outer] at hys
    · rcases tl with _ | ⟨d, tl'⟩
      · simp only [outer, List.map_cons, List.map_nil] at hys
        injection hys with e1 hrest
        injection hrest with e2 hrest2
        injection hrest2 with e3 _
        have d1 : t1 = .dens n A := (pair_eq e1).2
        have d2 : t2 = .dens n B := (pair_eq e2).2
        have d3 : t3 = .dens n C := (pair_eq e3).2
        have hk1 : k1 = 2 := by
          by_contra hne
          exact shape_ne_of_dens (ρ := rhoPlus) (D := rhoPlus) (by omega) d1
        have hk2 : k2 = 2 := by
          by_contra hne
          exact shape_ne_of_dens (ρ := rhoMinus) (D := rhoMinus) (by omega) d2
        have hk3 : k3 = 2 := by
          by_contra hne
          exact shape_ne_of_dens (ρ := rhoOne) (D := rhoOne) (by omega) d3
        subst hk1; subst hk2; subst hk3
        simp only [t1, t2, t3, compShape] at d1 d2 d3
        injection d1 with hn hA
        injection d2 with _ hB
        injection d3 with _ hC
        subst hn
        cases hA; cases hB; cases hC
        have ha : a = 1 := (pair_eq e1).1.symm
        have hb : b = -1 := (pair_eq e2).1.symm
        have hc : c = 1 := (pair_eq e3).1.symm
        subst ha; subst hb; subst hc
        right
        rw [hu, block_weighted]
      · simp [outer] at hys
  · -- all summands identical
    exfalso
    rcases ps with _ | ⟨a, _ | ⟨b, _ | ⟨c, ps'⟩⟩⟩
    · simp [outer] at hsame
    · simp [outer] at hsame
    · simp only [outer, List.map_cons, List.map_nil] at hsame
      injection hsame with e1 hrest
      injection hrest with e2 hrest2
      injection hrest2 with e3 _
      exact h12 (((pair_eq e1).2).trans ((pair_eq e2).2).symm)
    · simp [outer] at hsame
  · -- merge of two identical summands
    exfalso
    have hm : pref ++ (p', t) :: mid ++ (q', t) :: suff = [(1, t1), (-1, t2), (1, t3)] := hmerge.symm
    rcases three_split hm with ⟨-, -, ha, hb⟩ | ⟨-, -, ha, hb⟩ | ⟨-, -, ha, hb⟩
    · exact h12 (((pair_eq ha).2).symm.trans ((pair_eq hb).2))
    · exact h13 (((pair_eq ha).2).symm.trans ((pair_eq hb).2))
    · exact h23 (((pair_eq ha).2).symm.trans ((pair_eq hb).2))

lemma reachR_step {t u : Term} (ht : ReachR t) (h : Step t u) : ReachR u := by
  rcases ht with ⟨k1, k2, k3, h1, h2, h3, rfl⟩ | rfl
  · exact outer_step k1 k2 k3 h1 h2 h3 h
  · exact absurd ⟨_, h⟩ (not_step_dens 2 block)

lemma reachR_steps {t u : Term} (ht : ReachR t) (h : Steps t u) : ReachR u := by
  induction h with
  | refl => exact ht
  | tail _ hs ih => exact reachR_step ih hs

lemma reachR_right : ReachR soundnessRight := by
  left
  exact ⟨0, 0, 0, by decide, by decide, by decide, rfl⟩

lemma reachR_not_rhoOne {t : Term} (ht : ReachR t) : t ≠ .dens 2 rhoOne := by
  intro e
  rcases ht with ⟨k1, k2, k3, _, _, _, h⟩ | h
  · rw [e] at h
    simp [outer] at h
  · rw [e] at h
    injection h with _ h2
    exact block_ne_rhoOne h2.symm

lemma wPlus_ne_wOne : wPlus ≠ wOne := by
  intro h
  injection h with _ h1
  injection h1 with _ h2
  exact rhoPlus_ne_rhoOne h2

lemma wMinus_ne_wOne : wMinus ≠ wOne := by
  intro h
  injection h with _ h1
  injection h1 with _ h2
  exact rhoMinus_ne_rhoOne h2

lemma not_dens_of_meas {m n : Nat} {ρ : Op n} {k : Nat} {σ : Op k} :
    Term.meas m (.dens n ρ) ≠ .dens k σ := by simp

/-- The scrutinee of the counterexample does not reduce. -/
lemma not_step_scrut : ¬ ∃ r, Step soundnessScrut r := by
  rintro ⟨u, h⟩
  rcases step_sum_inv' h with ⟨pref, p', t, suff, t', hxs, hstep, _⟩ | ⟨n, ys, hys, _⟩ |
    ⟨p', t, ps, hsame, _⟩ | ⟨pref, mid, suff, p', q', t, hmerge, _⟩
  · have hmem : (p', t) ∈ [(1, wPlus), (-1, wMinus), (1, wOne)] := by
      rw [hxs]; simp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h1 | h1 | h1
    · have : t = wPlus := (pair_eq h1).2
      subst this
      exact not_step_measDens 1 2 rhoPlus ⟨_, hstep⟩
    · have : t = wMinus := (pair_eq h1).2
      subst this
      exact not_step_measDens 1 2 rhoMinus ⟨_, hstep⟩
    · have : t = wOne := (pair_eq h1).2
      subst this
      exact not_step_measDens 1 2 rhoOne ⟨_, hstep⟩
  · rcases ys with _ | ⟨⟨a, A⟩, ys'⟩
    · simp [soundnessScrut] at hys
    · simp only [soundnessScrut, List.map_cons] at hys
      injection hys with e1 _
      exact not_dens_of_meas (pair_eq e1).2
  · rcases ps with _ | ⟨a, _ | ⟨b, _ | ⟨c, ps'⟩⟩⟩
    · simp [soundnessScrut] at hsame
    · simp [soundnessScrut] at hsame
    · simp only [soundnessScrut, List.map_cons, List.map_nil] at hsame
      injection hsame with e1 hrest
      injection hrest with e2 _
      exact wPlus_ne_wMinus (((pair_eq e1).2).trans ((pair_eq e2).2).symm)
    · simp [soundnessScrut] at hsame
  · have hm : pref ++ (p', t) :: mid ++ (q', t) :: suff = [(1, wPlus), (-1, wMinus), (1, wOne)] :=
      hmerge.symm
    rcases three_split hm with ⟨-, -, ha, hb⟩ | ⟨-, -, ha, hb⟩ | ⟨-, -, ha, hb⟩
    · exact wPlus_ne_wMinus (((pair_eq ha).2).symm.trans ((pair_eq hb).2))
    · exact wPlus_ne_wOne (((pair_eq ha).2).symm.trans ((pair_eq hb).2))
    · exact wMinus_ne_wOne (((pair_eq ha).2).symm.trans ((pair_eq hb).2))

/-- The counterexample term reduces only to `soundnessRight`. -/
lemma left_step_inv {u : Term} (h : Step soundnessLeft u) : u = soundnessRight := by
  generalize hc : soundnessLeft = c at h
  cases h
  case letcaseMeas =>
      simp [soundnessLeft, soundnessScrut] at hc
  case letcaseSum m xs branches hhat =>
      simp only [soundnessLeft] at hc
      injection hc with _ h1 h2
      subst h2
      simp only [soundnessScrut] at h1
      injection h1 with h1
      subst h1
      rename_i hm
      subst hm
      rfl
  case letcaseScrut hstep =>
      simp only [soundnessLeft] at hc
      injection hc with _ h1 _
      subst h1
      exact absurd ⟨_, hstep⟩ not_step_scrut
  all_goals (simp only [soundnessLeft] at hc; cases hc)

lemma steps_left {u : Term} (h : Steps soundnessLeft u) :
    u = soundnessLeft ∨ ReachR u := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hs ih =>
      rcases ih with rfl | hr
      · exact Or.inr (by rw [left_step_inv hs]; exact reachR_right)
      · exact Or.inr (reachR_step hr hs)

lemma not_steps_left_rhoOne : ¬ Steps soundnessLeft (.dens 2 rhoOne) := by
  intro h
  rcases steps_left h with e | hr
  · simp [soundnessLeft] at e
  · exact reachR_not_rhoOne hr rfl

lemma not_step_rhoOne_dens : ¬ ∃ r, Step (.dens 2 rhoOne) r := not_step_dens 2 rhoOne

lemma steps_rhoOne {u : Term} (h : Steps (.dens 2 rhoOne) u) : u = .dens 2 rhoOne := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
      subst ih
      exact absurd ⟨_, hs⟩ (not_step_dens 2 rhoOne)

lemma typing_rhoOne_dens : Typing Ctx.empty (.dens 2 rhoOne) (.dens 2) :=
  Typing.densAx isDensity_rhoOne

lemma denote_rhoOne_dens (θ : Env) : denote θ (.dens 2 rhoOne) = ⟨.dens 2, rhoOne⟩ := rfl

lemma hole_typed : Typing (Ctx.single (.dens 2)) (Ctx'.hole.fillVar 0) (.dens 2) :=
  Typing.ax (by simp [Ctx'.fillVar, Ctx.single])

/-- The empty context separates the counterexample term from `rhoOne`. -/
theorem not_obsEq_left_rhoOne : ¬ ObsEq (.dens 2) soundnessLeft (.dens 2 rhoOne) := by
  intro h
  obtain ⟨k, ρ, _, h1, h2⟩ := h Ctx'.hole 2 hole_typed
  simp only [Ctx'.plug] at h1 h2
  have e := steps_rhoOne h2
  rw [e] at h1
  exact not_steps_left_rhoOne h1

/-- Theorem 5.5, as stated, does not hold for the original semantics: the
counterexample term and `rhoOne` have the same denotation but are not
observationally equivalent. -/
theorem adequacy_counterexample :
    Typing Ctx.empty soundnessLeft (.dens 2) ∧
      Typing Ctx.empty (.dens 2 rhoOne) (.dens 2) ∧
      denote Env.empty soundnessLeft = denote Env.empty (.dens 2 rhoOne) ∧
      ¬ ObsEq (.dens 2) soundnessLeft (.dens 2 rhoOne) :=
  ⟨typing_soundnessLeft, typing_rhoOne_dens, by rw [denote_left]; rfl, not_obsEq_left_rhoOne⟩

theorem not_adequacy : ¬ AdequacyStatement := by
  intro h
  exact not_obsEq_left_rhoOne
    (h (.dens 2) _ _ Env.empty typing_soundnessLeft typing_rhoOne_dens (by rw [denote_left]; rfl))

end AdequacyCE

/-- Substitution of `r` for the variable `k`, decreasing higher indices by one. -/
def substAt (k : Nat) (r : Term) : Nat → Term
  | i => if i < k then .var i else if i = k then r else .var (i - 1)

lemma substAt_zero (r : Term) : substAt 0 r = Term.subst0 r := by
  funext i
  cases i <;> simp [substAt, Term.subst0]

namespace Repaired

/-- Summands of a sum are smaller than the sum. -/
lemma sizeSum_le_of_mem {xs : List (ℝ × Term)} {p : ℝ × Term} (hp : p ∈ xs) :
    Term.size p.2 ≤ Term.sizeSum xs := by
  induction xs with
  | nil => simp at hp
  | cons q qs ih =>
      simp only [Term.sizeSum]
      rcases List.mem_cons.mp hp with rfl | hp
      · omega
      · have := ih hp; omega

lemma sizeList_le_of_mem {ts : List Term} {t : Term} (ht : t ∈ ts) :
    Term.size t ≤ Term.sizeList ts := Term.size_le_sizeList ht

lemma sameTy_agree (θ θ' : Env) (A : Ty) : ∀ ps : List (ℝ × Term),
    (∀ q ∈ ps, denote θ q.2 = denote θ' q.2) → sameTy θ A ps = sameTy θ' A ps
  | [], _ => rfl
  | q :: qs, h => by
      simp only [sameTy]
      rw [h q (by simp), sameTy_agree θ θ' A qs (fun r hr => h r (by simp [hr]))]

lemma summandSem_agree (θ θ' : Env) (A : Ty) : ∀ ps : List (ℝ × Term),
    (∀ q ∈ ps, denote θ q.2 = denote θ' q.2) → summandSem θ A ps = summandSem θ' A ps
  | [], _ => rfl
  | q :: qs, h => by
      simp only [summandSem]
      rw [h q (by simp), summandSem_agree θ θ' A qs (fun r hr => h r (by simp [hr]))]

lemma branchTy_agree (θ θ' : Env) (n : Nat) : ∀ bs : List Term,
    (∀ b ∈ bs, ∀ (v : Val), denote (θ.cons v) b = denote (θ'.cons v) b) →
    branchTy θ n bs = branchTy θ' n bs
  | [], _ => rfl
  | b :: _, h => by
      simp only [branchTy]
      rw [h b (by simp) ⟨.dens n, 0⟩]

lemma branchVals_agree (θ θ' : Env) (m n : Nat) (A : Ty) (ρ : Op n)
    (bs : List Term) (h : ∀ b ∈ bs, ∀ (v : Val), denote (θ.cons v) b = denote (θ'.cons v) b) :
    ∀ i, letcaseBranchVals θ m n A ρ i bs = letcaseBranchVals θ' m n A ρ i bs := by
    intro i
    induction bs generalizing i with
    | nil => rfl
    | cons b bs ihb =>
        simp only [letcaseBranchVals]
        rw [h b (by simp) ⟨.dens n, _⟩]
        rw [ihb (fun c hc => h c (by simp [hc]))]

/-- If two environments agree on the free variables of a term, the term has
the same repaired denotation in both. -/
theorem env_agree_le : ∀ (k : Nat) (t : Term), Term.size t ≤ k →
    ∀ θ θ' : Env, (∀ i, Free i t → θ i = θ' i) → denote θ t = denote θ' t := by
  intro k
  induction k with
  | zero =>
      intro t ht
      have := Term.size_pos t
      omega
  | succ k ih =>
      intro t ht θ θ' hag
      cases t with
      | var i =>
          simp only [denote]
          exact hag i (Free.var i)
      | dens n ρ => rfl
      | lam A B body =>
          simp only [denote]
          congr 1
          funext x
          have hb : Term.size body ≤ k := by simp [Term.size] at ht; omega
          rw [ih body hb]
          intro i hi
          cases i with
          | zero => simp
          | succ i =>
              simp only [Env.cons_succ]
              exact hag i (Free.lam hi)
      | app fn arg =>
          simp only [denote]
          have h1 : Term.size fn ≤ k := by have := Term.size_lt_appL fn arg; omega
          have h2 : Term.size arg ≤ k := by have := Term.size_lt_appR fn arg; omega
          rw [ih fn h1 θ θ' (fun i hi => hag i (Free.appL hi)),
            ih arg h2 θ θ' (fun i hi => hag i (Free.appR hi))]
      | unitary m U t =>
          simp only [denote]
          have h1 : Term.size t ≤ k := by have := Term.size_lt_unitary m U t; omega
          rw [ih t h1 θ θ' (fun i hi => hag i (Free.unitary hi))]
      | meas m t =>
          simp only [denote]
          have h1 : Term.size t ≤ k := by have := Term.size_lt_meas m t; omega
          rw [ih t h1 θ θ' (fun i hi => hag i (Free.meas hi))]
      | tensor t r =>
          simp only [denote]
          have h1 : Term.size t ≤ k := by have := Term.size_lt_tensorL t r; omega
          have h2 : Term.size r ≤ k := by have := Term.size_lt_tensorR t r; omega
          rw [ih t h1 θ θ' (fun i hi => hag i (Free.tensorL hi)),
            ih r h2 θ θ' (fun i hi => hag i (Free.tensorR hi))]
      | sum xs =>
          simp only [denote]
          have hsz : Term.sizeSum xs ≤ k := by simp [Term.size] at ht; omega
          have hmem : ∀ p ∈ xs, denote θ p.2 = denote θ' p.2 := by
            intro p hp
            have hs : Term.size p.2 ≤ k := le_trans (sizeSum_le_of_mem hp) hsz
            exact ih p.2 hs θ θ' (fun i hi => hag i (Free.sum hp hi))
          cases xs with
          | nil => rfl
          | cons p ps =>
              simp only [denoteSum]
              have hp := hmem p (by simp)
              have hps : ∀ q ∈ ps, denote θ q.2 = denote θ' q.2 :=
                fun q hq => hmem q (by simp [hq])
              rw [hp, sameTy_agree θ θ' _ ps hps]
              split_ifs
              · rw [summandSem_agree θ θ' _ ps hps]
              · rfl
      | letcase m scrut branches =>
          simp only [denote]
          have hs : Term.size scrut ≤ k := by
            have := Term.size_lt_letcase_scrut m scrut branches; omega
          rw [ih scrut hs θ θ' (fun i hi => hag i (Free.letcaseScrut hi))]
          have hbr : ∀ b ∈ branches, ∀ v : Val,
              denote (θ.cons v) b = denote (θ'.cons v) b := by
            intro b hb v
            have hsz : Term.size b ≤ k := by
              have := Term.size_lt_letcase_branch (m := m) (scrut := scrut) hb
              omega
            refine ih b hsz _ _ ?_
            intro j hj
            cases j with
            | zero => simp
            | succ j =>
                simp only [Env.cons_succ]
                exact hag j (Free.letcaseBranch hb hj)
          cases hscr : denote θ' scrut with
          | mk ty val =>
              cases ty with
              | meas m' n =>
                  simp only
                  split_ifs
                  · rw [branchTy_agree θ θ' n branches hbr]
                    congr 1
                    apply congrArg (fun f => Finsupp.sum val f)
                    funext ρ w
                    rw [branchVals_agree θ θ' m n _ ρ branches hbr 0]
                  · rfl
              | dens n => rfl
              | lolli A B => rfl
      | qlet n src body =>
          simp only [denote]
          have hs : Term.size src ≤ k := by
            have := Term.size_lt_qlet_src n src body; omega
          rw [ih src hs θ θ' (fun i hi => hag i (Free.qletSrc hi))]
          have hbody : ∀ vs : List Val, vs.length = n →
              denote (θ.consList vs) body = denote (θ'.consList vs) body := by
            intro vs hlen
            have hsz : Term.size body ≤ k := by
              have := Term.size_lt_qlet_body n src body; omega
            refine ih body hsz _ _ ?_
            intro j hj
            by_cases hjn : j < n
            · rw [Env.consList_lt (by omega), Env.consList_lt (by omega)]
            · rw [Env.consList_ge (by omega), Env.consList_ge (by omega), hlen]
              apply hag
              have : j - n + n = j := by omega
              have hf := Free.qletBody (n := n) (src := src) (i := j - n) (by rw [this]; exact hj)
              exact hf
          cases hsrc : denote θ' src with
          | mk ty val =>
              cases ty with
              | dens n' =>
                  simp only [Val.asDens]
                  split_ifs with hn
                  · have hz : (List.replicate n (⟨.dens 1, (0 : Op 1)⟩ : Val)).length = n := by simp
                    rw [hbody _ hz]
                    congr 1
                    unfold qletSem
                    congr 1
                    apply List.map_congr_left
                    intro p hp
                    congr 1
                    show Val.proj _ (denote (Env.consList (List.map (fun σ => (⟨.dens 1, σ⟩ : Val)) p.2) θ) body) =
                      Val.proj _ (denote (Env.consList (List.map (fun σ => (⟨.dens 1, σ⟩ : Val)) p.2) θ') body)
                    have hlen : (p.2.map fun σ => (⟨.dens 1, σ⟩ : Val)).length = n := by
                      rw [List.length_map]
                      exact combinedDecomposition_factors_length hp
                    rw [hbody _ hlen]
                  · rfl
              | meas m' n' => rfl
              | lolli A B => rfl


lemma branchVals_replace (θ : Env) (m n : Nat) (A : Ty) (ρ : Op n) (x y : Term)
    (hxy : ∀ v : Val, denote (θ.cons v) x = denote (θ.cons v) y) :
    ∀ (pref suff : List Term) (i : Nat),
      letcaseBranchVals θ m n A ρ i (pref ++ x :: suff) =
        letcaseBranchVals θ m n A ρ i (pref ++ y :: suff) := by
  intro pref
  induction pref with
  | nil =>
      intro suff i
      simp only [List.nil_append, letcaseBranchVals]
      rw [hxy]
  | cons c cs ih =>
      intro suff i
      simp only [List.cons_append, letcaseBranchVals]
      rw [ih]

theorem env_agree (t : Term) (θ θ' : Env) (hag : ∀ i, Free i t → θ i = θ' i) :
    denote θ t = denote θ' t :=
  env_agree_le (Term.size t) t le_rfl θ θ' hag

theorem denote_closed (t : Term) (hc : ∀ i, ¬ Free i t) (θ θ' : Env) :
    denote θ t = denote θ' t :=
  env_agree t θ θ' (fun i hi => absurd hi (hc i))

end Repaired

/-- A term is closed when it has no free variable. -/
def Closed (t : Term) : Prop := ∀ i, ¬ Free i t

namespace Repaired

/-- Two sum lists agree when coefficients match and denotations of summands match. -/
def SumAgree (θ : Env) (xs ys : List (ℝ × Term)) : Prop :=
  List.Forall₂ (fun p q => p.1 = q.1 ∧ denote θ p.2 = denote θ q.2) xs ys

lemma sameTy_forall₂ (θ : Env) (A : Ty) : ∀ {xs ys : List (ℝ × Term)},
    SumAgree θ xs ys → sameTy θ A xs = sameTy θ A ys
  | _, _, .nil => rfl
  | _, _, .cons hpq htl => by
      simp only [sameTy]
      rw [hpq.2, sameTy_forall₂ θ A htl]

lemma summandSem_forall₂ (θ : Env) (A : Ty) : ∀ {xs ys : List (ℝ × Term)},
    SumAgree θ xs ys → summandSem θ A xs = summandSem θ A ys
  | _, _, .nil => rfl
  | _, _, .cons hpq htl => by
      simp only [summandSem]
      rw [hpq.1, hpq.2, summandSem_forall₂ θ A htl]

lemma denoteSum_forall₂ (θ : Env) : ∀ {xs ys : List (ℝ × Term)},
    SumAgree θ xs ys → denoteSum θ xs = denoteSum θ ys
  | _, _, .nil => rfl
  | _, _, .cons hpq htl => by
      simp only [denoteSum]
      rw [hpq.1, hpq.2, sameTy_forall₂ θ _ htl]
      split_ifs
      · rw [summandSem_forall₂ θ _ htl]
      · rfl

lemma sumAgree_append (θ : Env) {xs ys xs' ys' : List (ℝ × Term)}
    (h : SumAgree θ xs ys) (h' : SumAgree θ xs' ys') : SumAgree θ (xs ++ xs') (ys ++ ys') :=
  List.rel_append h h'

end Repaired

/-- Compositionality for the repaired semantics: plugging closed terms with
the same denotation into a context gives terms with the same denotation. -/
theorem compositionality_repaired (C : Ctx') (t r : Term) (hct : Closed t) (hcr : Closed r)
    (θ : Repaired.Env) (h : Repaired.denote θ t = Repaired.denote θ r) :
    Repaired.denote θ (C.plug t) = Repaired.denote θ (C.plug r) := by
  induction C generalizing θ with
  | hole => simpa [Ctx'.plug] using h
  | lam A B body ih =>
      simp only [Ctx'.plug, Repaired.denote]
      congr 1
      funext x
      exact congrArg (Repaired.Val.proj B) (ih (θ.cons ⟨A, x⟩) (by rw [Repaired.denote_closed t hct, Repaired.denote_closed r hcr]; exact h))
  | appL fn arg ih =>
      simp only [Ctx'.plug, Repaired.denote]
      rw [ih θ h]
  | appR fn arg ih =>
      simp only [Ctx'.plug, Repaired.denote]
      rw [ih θ h]
  | unitary m U s ih =>
      simp only [Ctx'.plug, Repaired.denote]
      rw [ih θ h]
  | meas m s ih =>
      simp only [Ctx'.plug, Repaired.denote]
      rw [ih θ h]
  | tensorL s u ih =>
      simp only [Ctx'.plug, Repaired.denote]
      rw [ih θ h]
  | tensorR u s ih =>
      simp only [Ctx'.plug, Repaired.denote]
      rw [ih θ h]
  | sumAt pref p s suff ih =>
      simp only [Ctx'.plug, Repaired.denote]
      apply Repaired.denoteSum_forall₂
      apply Repaired.sumAgree_append
      · clear ih
        induction pref with
        | nil => exact .nil
        | cons q qs ihp => exact .cons ⟨rfl, rfl⟩ ihp
      · refine .cons ⟨rfl, ih θ h⟩ ?_
        clear ih
        induction suff with
        | nil => exact .nil
        | cons q qs ihp => exact .cons ⟨rfl, rfl⟩ ihp
  | letcaseScrut m s bs ih =>
      simp only [Ctx'.plug, Repaired.denote]
      rw [ih θ h]
  | letcaseBranch m scrut pref b suff ih =>
      simp only [Ctx'.plug, Repaired.denote]
      have hclosed : ∀ θ' : Repaired.Env,
          Repaired.denote θ' (b.plug t) = Repaired.denote θ' (b.plug r) := by
        intro θ'
        exact ih θ' (by rw [Repaired.denote_closed t hct, Repaired.denote_closed r hcr]; exact h)
      cases hs : Repaired.denote θ scrut with
      | mk ty val =>
          cases ty with
          | meas m' n =>
              simp only
              split_ifs with hm
              · have hbt : Repaired.branchTy θ n (pref ++ b.plug t :: suff) =
                    Repaired.branchTy θ n (pref ++ b.plug r :: suff) := by
                  cases pref with
                  | nil =>
                      simp only [List.nil_append, Repaired.branchTy]
                      rw [hclosed]
                  | cons c cs =>
                      simp [Repaired.branchTy]
                rw [hbt]
                congr 1
                apply congrArg (fun f => Finsupp.sum val f)
                funext ρ w
                congr 1
                have hbv := Repaired.branchVals_replace θ m n
                  (Repaired.branchTy θ n (pref ++ b.plug r :: suff)) ρ (b.plug t) (b.plug r)
                  (fun v => hclosed _) pref suff 0
                rw [hbv]
              · rfl
          | dens n => rfl
          | lolli A B => rfl
  | qletSrc n s body ih =>
      simp only [Ctx'.plug, Repaired.denote]
      rw [ih θ h]
  | qletBody n src body ih =>
      simp only [Ctx'.plug, Repaired.denote]
      have hclosed : ∀ θ' : Repaired.Env,
          Repaired.denote θ' (body.plug t) = Repaired.denote θ' (body.plug r) := by
        intro θ'
        exact ih θ' (by rw [Repaired.denote_closed t hct, Repaired.denote_closed r hcr]; exact h)
      cases hs : Repaired.denote θ src with
      | mk ty val =>
          cases ty with
          | dens n' =>
              simp only [Repaired.Val.asDens]
              split_ifs with hn
              · rw [hclosed]
                congr 1
                unfold Repaired.qletSem
                congr 1
                apply List.map_congr_left
                intro p _
                congr 1
                show Repaired.Val.proj _ (Repaired.denote _ (body.plug t)) =
                  Repaired.Val.proj _ (Repaired.denote _ (body.plug r))
                rw [hclosed]
              · rfl
          | meas m' n' => rfl
          | lolli A B => rfl

end LambdaRhoCirc
