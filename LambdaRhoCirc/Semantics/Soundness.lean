module

public import LambdaRhoCirc.Semantics.Progress
public import LambdaRhoCirc.Semantics.SemanticSubstitution
public import LambdaRhoCirc.Quantum.MatrixLemmas
public import LambdaRhoCirc.Quantum.PauliLemmas

/-!
# Soundness

Theorem 5.4 of arXiv:2608.29380, following Appendix C.6. A well-typed term
denotes a value of its type, so the comparison does not use the default
value of an ill-typed term.

The `letcase^∘` clause of Section 4 divides by the Born weight. Section 3.4
allows negative coefficients, and a well-typed measurement can have Born
weight zero while `π ρ π†` is nonzero. The clause is then undefined. The
inequality recorded below does not depend on the stand-in matrix chosen for
that undefined state. A discarding branch is affine, and the intermediate
step of Appendix C.6 needs an affine argument when the Born weight is
nonzero. The failure itself comes from the vanishing Born weight under a
signed linear combination. The distributivity rule `letcaseSum` does not
preserve the denotation: the combined scrutinee drops an outcome whose
total weight vanishes, while the distributed reduct keeps the contributions
of the summands.
-/

@[expose] public section

open Matrix
open scoped Kronecker

namespace LambdaRhoCirc

/-- `θ` respects `Γ` when every used index carries a value of the declared type. -/
def Models (θ : Env) (Γ : Ctx) : Prop :=
  ∀ i A, Γ i = some A → (θ i).ty = A

lemma Models.cons {θ : Env} {Γ : Ctx} {A : Ty} {v : Val}
    (hθ : Models θ Γ) (hv : v.ty = A) :
    Models (θ.cons v) (Ctx.cons (some A) Γ) := by
  intro i B hB
  cases i with
  | zero =>
      simp [Ctx.cons] at hB
      subst hB
      simpa using hv
  | succ i =>
      simp [Ctx.cons_succ] at hB
      simpa using hθ i B hB

lemma Models.consN {θ : Env} {Γ : Ctx} {n : Nat} {vs : List Val}
    (hθ : Models θ Γ) (hlen : vs.length = n)
    (hvs : ∀ v ∈ vs, v.ty = .dens 1) :
    Models (θ.consList vs) (Ctx.consN n (some (.dens 1)) Γ) := by
  intro i A hA
  by_cases hi : i < n
  · have hvsLen : i < vs.length := hlen ▸ hi
    have hty := hvs vs[i] (List.getElem_mem hvsLen)
    have hslot : Ctx.consN n (some (.dens 1)) Γ i = some (.dens 1) :=
      Ctx.consN_of_lt hi
    rw [hslot] at hA
    cases hA
    simpa [Env.consList_lt hvsLen] using hty
  · have hge : n ≤ i := Nat.le_of_not_lt hi
    have hslot : Ctx.consN n (some (.dens 1)) Γ i = Γ (i - n) :=
      Ctx.consN_of_ge hge
    rw [hslot] at hA
    have hlen' : vs.length ≤ i := hlen ▸ hge
    simpa [Env.consList_ge hlen', hlen] using hθ (i - n) A hA

lemma proj_of_ty {A : Ty} {v : Val} (h : v.ty = A) : v.proj A = h ▸ v.val := by
  simp [Val.proj, h]

lemma val_eq_of_ty {A : Ty} {v : Val} (h : v.ty = A) : v = ⟨A, v.proj A⟩ := by
  cases v with
  | mk ty val =>
      cases h
      simp [Val.proj]

lemma sameTy_of_size (k : Nat)
    (ih : ∀ {Γ : Ctx} {θ : Env} {t : Term} {A : Ty},
      Term.size t ≤ k → Models θ Γ → Typing Γ t A → (denote θ t).ty = A)
    (θ : Env) (Γ : Ctx) (A : Ty) (hθ : Models θ Γ) :
    ∀ (ps : List (ℝ × Term)) {xs : List (ℝ × Term)},
      Term.size (.sum xs) ≤ k + 1 →
      (∀ p ∈ xs, Typing Γ p.2 A) →
      (∀ p ∈ ps, p ∈ xs) →
      sameTy θ A ps = true
  | [], _, _, _, _ => by simp [sameTy]
  | q :: qs, xs, hsz, hall, hmem => by
      have hszq : Term.size q.2 ≤ k :=
        Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Term.size_lt_sum (hmem q (by simp))) hsz)
      have hq := ih hszq hθ (hall q (hmem q (by simp)))
      have htail :=
        sameTy_of_size k ih θ Γ A hθ qs hsz hall (fun p hp => hmem p (by simp [hp]))
      simp [sameTy, hq, htail]

/-- A well-typed term denotes a value of its type. -/
theorem denote_typed_le : ∀ k : Nat, ∀ {Γ : Ctx} {θ : Env} {t : Term} {A : Ty},
    Term.size t ≤ k → Models θ Γ → Typing Γ t A → (denote θ t).ty = A := by
  intro k
  induction k with
  | zero =>
      intro Γ θ t A hsz _ _
      have := Term.size_pos t
      omega
  | succ k ih =>
      intro Γ θ t A hsz hθ ht
      cases ht with
      | ax h =>
          simpa [denote] using hθ _ _ h
      | @lolliI Γ body A B hbody =>
          simp [denote]
      | @lolliE Γ Γ1 Γ2 fn arg A B hs hfn harg =>
          have hszf : Term.size fn ≤ k :=
            Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Term.size_lt_appL fn arg) hsz)
          have hsza : Term.size arg ≤ k :=
            Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Term.size_lt_appR fn arg) hsz)
          have hθ1 : Models θ Γ1 := by
            intro i C hC
            cases hs i with
            | inl h => exact hθ i C (h.1 ▸ hC)
            | inr h => simp [h.2] at hC
          have hθ2 : Models θ Γ2 := by
            intro i C hC
            cases hs i with
            | inl h => simp [h.2] at hC
            | inr h => exact hθ i C (h.1 ▸ hC)
          have hf := ih hszf hθ1 hfn
          have ha := ih hsza hθ2 harg
          cases hfn' : denote θ fn with
          | mk ty fnv =>
              cases harg' : denote θ arg with
              | mk ty' argv =>
                  simp [hfn'] at hf
                  simp [harg'] at ha
                  subst hf; subst ha
                  simp [denote, hfn', harg', Val.apply]
      | densAx _ =>
          simp [denote]
      | @unitary Γ m n U t hle _ ht =>
          have hsz' : Term.size t ≤ k :=
            Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Term.size_lt_unitary m U t) hsz)
          have ht' := ih hsz' hθ ht
          cases hden : denote θ t with
          | mk ty val =>
              simp [hden] at ht'
              subst ht'
              simp [denote, hden, Val.asDens, hle]
      | @meas Γ m n t hle ht =>
          have hsz' : Term.size t ≤ k :=
            Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Term.size_lt_meas m t) hsz)
          have ht' := ih hsz' hθ ht
          cases hden : denote θ t with
          | mk ty val =>
              simp [hden] at ht'
              subst ht'
              simp [denote, hden, Val.asDens, hle]
      | @tensor Γ Γ1 Γ2 t r n m hs ht hr =>
          have hszt : Term.size t ≤ k :=
            Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Term.size_lt_tensorL t r) hsz)
          have hszr : Term.size r ≤ k :=
            Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Term.size_lt_tensorR t r) hsz)
          have hθ1 : Models θ Γ1 := by
            intro i C hC
            cases hs i with
            | inl h => exact hθ i C (h.1 ▸ hC)
            | inr h => simp [h.2] at hC
          have hθ2 : Models θ Γ2 := by
            intro i C hC
            cases hs i with
            | inl h => simp [h.2] at hC
            | inr h => exact hθ i C (h.1 ▸ hC)
          have ht' := ih hszt hθ1 ht
          have hr' := ih hszr hθ2 hr
          cases hdt : denote θ t with
          | mk ty ρ =>
              cases hdr : denote θ r with
              | mk ty' σ =>
                  simp [hdt] at ht'
                  simp [hdr] at hr'
                  subst ht'; subst hr'
                  simp [denote, hdt, hdr, Val.asDens]
      | @letcase Γ m n scrut branches A hlen hbr hscr =>
          have hszs : Term.size scrut ≤ k :=
            Nat.le_of_lt_succ
              (Nat.lt_of_lt_of_le (Term.size_lt_letcase_scrut m scrut branches) hsz)
          have hs := ih hszs hθ hscr
          -- branch type
          have hbranch : ∀ b ∈ branches, (denote (θ.cons ⟨.dens n, (0 : Op n)⟩) b).ty = A := by
            intro b hb
            have hszb : Term.size b ≤ k :=
              Nat.le_of_lt_succ
                (Nat.lt_of_lt_of_le (Term.size_lt_letcase_branch hb) hsz)
            have hmodel : Models (θ.cons ⟨.dens n, (0 : Op n)⟩) (Ctx.single (.dens n)) := by
              intro i C hC
              cases i with
              | zero =>
                  simp [Ctx.single, Ctx.cons] at hC
                  subst hC
                  rfl
              | succ i =>
                  simp [Ctx.single, Ctx.cons_succ, Ctx.empty] at hC
            exact ih hszb hmodel (hbr b hb)
          cases branches with
          | nil =>
              have : 2 ^ m ≠ 0 := pow_ne_zero m (by decide)
              simp at hlen
              exact (this hlen.symm).elim
          | cons b bs =>
              have hb := hbranch b (by simp)
              cases hscr' : denote θ scrut with
              | mk ty ρ =>
                  simp [hscr'] at hs
                  subst hs
                  simp [denote, hscr', branchTy, hb]
      | @sum Γ xs A hne _ hall =>
          cases xs with
          | nil => exact (hne rfl).elim
          | cons p ps =>
              have hszp : Term.size p.2 ≤ k :=
                Nat.le_of_lt_succ
                  (Nat.lt_of_lt_of_le (Term.size_lt_sum (by simp)) hsz)
              have hp := ih hszp hθ (hall p (by simp))
              have hsame : sameTy θ A ps = true :=
                sameTy_of_size k ih θ Γ A hθ ps hsz hall (fun q hq => by simp [hq])
              simp [denote, denoteSum, hp, hsame]
      | @qlet Γ Γ1 Γ2 n src body A hs hsrc hbody =>
          have hszs : Term.size src ≤ k :=
            Nat.le_of_lt_succ
              (Nat.lt_of_lt_of_le (Term.size_lt_qlet_src n src body) hsz)
          have hszb : Term.size body ≤ k :=
            Nat.le_of_lt_succ
              (Nat.lt_of_lt_of_le (Term.size_lt_qlet_body n src body) hsz)
          have hθ1 : Models θ Γ1 := by
            intro i C hC
            cases hs i with
            | inl h => exact hθ i C (h.1 ▸ hC)
            | inr h => simp [h.2] at hC
          have hθ2 : Models θ Γ2 := by
            intro i C hC
            cases hs i with
            | inl h => simp [h.2] at hC
            | inr h => exact hθ i C (h.1 ▸ hC)
          have hs' := ih hszs hθ1 hsrc
          let zeros := List.replicate n (⟨.dens 1, (0 : Op 1)⟩ : Val)
          have hzeros : zeros.length = n := by simp [zeros]
          have hzty : ∀ v ∈ zeros, v.ty = .dens 1 := by
            intro v hv
            simp [zeros] at hv
            simp [hv]
          have hb := ih hszb (Models.consN hθ2 hzeros hzty) hbody
          cases hsrc' : denote θ src with
          | mk ty ρ =>
              simp [hsrc'] at hs'
              subst hs'
              simp [denote, hsrc', Val.asDens, zeros, hb]

theorem denote_typed {Γ : Ctx} {θ : Env} {t : Term} {A : Ty}
    (hθ : Models θ Γ) (ht : Typing Γ t A) : (denote θ t).ty = A :=
  denote_typed_le (Term.size t) (Nat.le_refl _) hθ ht

lemma models_empty : Models Env.empty Ctx.empty := by
  intro i A h
  simp [Ctx.empty] at h

lemma Models.split_left {θ : Env} {Γ Γ1 Γ2 : Ctx}
    (hθ : Models θ Γ) (hs : Split Γ Γ1 Γ2) : Models θ Γ1 := by
  intro i A hA
  cases hs i with
  | inl h => exact hθ i A (h.1 ▸ hA)
  | inr h => simp [h.2] at hA

lemma Models.split_right {θ : Env} {Γ Γ1 Γ2 : Ctx}
    (hθ : Models θ Γ) (hs : Split Γ Γ1 Γ2) : Models θ Γ2 :=
  Models.split_left hθ hs.comm

lemma denote_eq_mk {θ : Env} {t : Term} {A : Ty}
    (h : (denote θ t).ty = A) :
    denote θ t = ⟨A, (denote θ t).proj A⟩ :=
  val_eq_of_ty h

/-! ## Soundness cases for the original semantics -/
lemma semSum_weighted {n : Nat} :
    ∀ xs : List (ℝ × Op n),
      semSum (.dens n) xs = weightedSum xs
  | [] => by simp [semSum, semZero, weightedSum]
  | p :: ps => by
      change p.1 • p.2 + semSum (.dens n) ps =
        (p.1 : ℂ) • p.2 + weightedSum ps
      rw [real_smul_op, semSum_weighted ps]

lemma sameTy_dens {θ : Env} {n : Nat} :
    ∀ xs : List (ℝ × Op n),
      sameTy θ (.dens n) (xs.map fun p => (p.1, Term.dens n p.2)) = true
  | [] => by simp [sameTy]
  | _ :: ps => by simp [sameTy, denote, sameTy_dens ps]

lemma summandSem_dens {θ : Env} {n : Nat} :
    ∀ xs : List (ℝ × Op n),
      summandSem θ (.dens n) (xs.map fun p => (p.1, Term.dens n p.2)) = xs
  | [] => by simp [summandSem]
  | p :: ps => by simp [summandSem, denote, Val.proj, summandSem_dens ps]

lemma denote_dens_sum {θ : Env} {n : Nat} {xs : List (ℝ × Op n)}
    (hne : xs ≠ []) :
    denote θ (.sum (xs.map fun p => (p.1, Term.dens n p.2))) =
      ⟨.dens n, weightedSum xs⟩ := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons p ps =>
      simp [denote, denoteSum, sameTy_dens, summandSem_dens, Val.proj,
        semSum_weighted]

lemma semZero_eq (A : Ty) : semZero A = 0 := by
  induction A with
  | dens n => rfl
  | meas m n => rfl
  | lolli A B _ ih =>
      funext x
      exact ih

lemma semAdd_eq (A : Ty) (x y : Sem A) : semAdd A x y = x + y := by
  induction A with
  | dens n => rfl
  | meas m n => rfl
  | lolli A B _ ih =>
      funext z
      exact ih _ _

lemma semSmul_eq (A : Ty) (c : ℝ) (x : Sem A) : semSmul A c x = c • x := by
  induction A generalizing c with
  | dens n => rfl
  | meas m n => rfl
  | lolli A B _ ih =>
      funext z
      exact ih _ _

lemma ty_map_eq {θ : Env} :
    ∀ xs ys : List (ℝ × Term),
      xs.map (fun p => (p.1, denote θ p.2)) =
        ys.map (fun p => (p.1, denote θ p.2)) →
      xs.map (fun p => (denote θ p.2).ty) =
        ys.map (fun p => (denote θ p.2).ty)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | p :: ps, q :: qs, h => by
      simp at h
      simp [h.1.2, ty_map_eq ps qs h.2]

lemma sameTy_eq_of_map {θ : Env} {A : Ty} :
    ∀ xs ys : List (ℝ × Term),
      xs.map (fun p => (denote θ p.2).ty) = ys.map (fun p => (denote θ p.2).ty) →
      sameTy θ A xs = sameTy θ A ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | p :: ps, q :: qs, h => by
      simp at h
      simp [sameTy, h.1, sameTy_eq_of_map ps qs h.2]

lemma summandSem_eq_of_map {θ : Env} {A : Ty} :
    ∀ xs ys : List (ℝ × Term),
      xs.map (fun p => (p.1, denote θ p.2)) =
        ys.map (fun p => (p.1, denote θ p.2)) →
      summandSem θ A xs = summandSem θ A ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | p :: ps, q :: qs, h => by
      simp at h
      simp [summandSem, h.1, h.2, summandSem_eq_of_map ps qs]

lemma denoteSum_eq_of_map {θ : Env} :
    ∀ xs ys : List (ℝ × Term),
      xs.map (fun p => (p.1, denote θ p.2)) =
        ys.map (fun p => (p.1, denote θ p.2)) →
      denoteSum θ xs = denoteSum θ ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | p :: ps, q :: qs, h => by
      simp at h
      have hty := ty_map_eq ps qs h.2
      have ih := denoteSum_eq_of_map ps qs h.2
      have hp := h.1
      simp only [denoteSum]
      rw [hp.1, hp.2, sameTy_eq_of_map (A := (denote θ q.2).ty) ps qs hty,
        summandSem_eq_of_map (A := (denote θ q.2).ty) ps qs h.2]

lemma denote_sum_eq_of_map {θ : Env} {xs ys : List (ℝ × Term)}
    (h : xs.map (fun p => (p.1, denote θ p.2)) =
      ys.map (fun p => (p.1, denote θ p.2))) :
    denote θ (.sum xs) = denote θ (.sum ys) := by
  simp [denote, denoteSum_eq_of_map xs ys h]

lemma denoteSum_same {θ : Env} {A : Ty} (p : ℝ) (t : Term) (ps : List ℝ)
    (hA : (denote θ t).ty = A) (hsum : p + ps.sum = 1) :
    denoteSum θ ((p, t) :: ps.map fun q => (q, t)) = denote θ t := by
  have hsame : ∀ cs : List ℝ, sameTy θ A (cs.map fun q => (q, t)) = true := by
    intro cs
    induction cs with
    | nil => simp [sameTy]
    | cons q qs ih => simp [sameTy, hA, ih]
  have hvals :
      ∀ cs : List ℝ,
        summandSem θ A (cs.map fun q => (q, t)) =
          cs.map fun q => (q, (denote θ t).proj A) := by
    intro cs
    induction cs with
    | nil => simp [summandSem]
    | cons q qs ih => simp [summandSem, hA, Val.proj, ih]
  have hfold :
      ∀ cs : List ℝ,
        semSum A (cs.map fun q => (q, (denote θ t).proj A)) =
          cs.sum • (denote θ t).proj A := by
    intro cs
    induction cs with
    | nil => simp [semSum, semZero_eq]
    | cons c cs ih =>
        simp [semSum, semAdd_eq, semSmul_eq, ih, add_smul]
  cases hA
  rw [denote_eq_mk (rfl : (denote θ t).ty = (denote θ t).ty)]
  simp [denoteSum, hsame ps, hvals ps, semSum, semAdd_eq, semSmul_eq, hfold ps,
    ← add_smul, hsum]

lemma semSum_merge {A : Ty} (v : Sem A) :
    ∀ pref mid suff : List (ℝ × Sem A), ∀ p q : ℝ,
      semSum A (pref ++ (p, v) :: mid ++ (q, v) :: suff) =
        semSum A (pref ++ (p + q, v) :: mid ++ suff)
  | [], [], suff, p, q => by
      simp [semSum, semAdd_eq, semSmul_eq, add_smul, add_assoc]
  | [], m :: ms, suff, p, q => by
      have ih := semSum_merge v [] ms suff p q
      simp [semSum, semAdd_eq] at ih ⊢
      rw [add_left_comm, ih, semSmul_eq, semSmul_eq, add_smul]
      abel
  | r :: rs, mid, suff, p, q => by
      simpa [semSum, semAdd_eq, List.append_assoc] using
        congrArg (semAdd A (semSmul A r.1 r.2)) (semSum_merge v rs mid suff p q)

lemma sameTy_all {θ : Env} {A : Ty} :
    ∀ xs : List (ℝ × Term),
      sameTy θ A xs = true → ∀ r ∈ xs, (denote θ r.2).ty = A
  | [], _, _, hr => by cases hr
  | s :: ss, hsame, r, hr => by
      simp [sameTy] at hsame
      simp at hr
      cases hr with
      | inl h => subst h; exact hsame.1
      | inr h => exact sameTy_all ss hsame.2 r h

lemma summandSem_proj {θ : Env} {A : Ty} :
    ∀ xs : List (ℝ × Term),
      (∀ r ∈ xs, (denote θ r.2).ty = A) →
        summandSem θ A xs = xs.map fun r => (r.1, (denote θ r.2).proj A)
  | [], _ => by simp [summandSem]
  | r :: rs, hall => by
      simp [summandSem, hall r (by simp), Val.proj,
        summandSem_proj rs (fun s hs => hall s (by simp [hs]))]

lemma denote_sum_of_same {θ : Env} {A : Ty} {xs : List (ℝ × Term)}
    (hne : xs ≠ []) (hsame : sameTy θ A xs = true) :
    denote θ (.sum xs) =
      ⟨A, semSum A (xs.map fun r => (r.1, (denote θ r.2).proj A))⟩ := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons s ss =>
      have hty : (denote θ s.2).ty = A := sameTy_all (s :: ss) hsame s (by simp)
      have htail : sameTy θ A ss = true := by
        simp [sameTy] at hsame
        exact hsame.2
      cases hty
      simp [denote, denoteSum, htail]
      rw [summandSem_proj ss (fun r hr =>
        sameTy_all ss htail r hr)]

lemma denote_sum_merge {θ : Env} {A : Ty}
    (pref mid suff : List (ℝ × Term)) (p q : ℝ) (t : Term)
    (_hA : (denote θ t).ty = A)
    (hsameL : sameTy θ A (pref ++ (p, t) :: mid ++ (q, t) :: suff) = true)
    (hsameR : sameTy θ A (pref ++ (p + q, t) :: mid ++ suff) = true) :
    denote θ (.sum (pref ++ (p, t) :: mid ++ (q, t) :: suff)) =
      denote θ (.sum (pref ++ (p + q, t) :: mid ++ suff)) := by
  rw [denote_sum_of_same (by simp) hsameL, denote_sum_of_same (by simp) hsameR]
  refine congrArg (Val.mk A) ?_
  have hmap :
      ∀ xs : List (ℝ × Term),
        (xs.map fun r => (r.1, (denote θ r.2).proj A)) =
          xs.map fun r => (r.1, (denote θ r.2).proj A) := fun _ => rfl
  -- rewrite the two mapped lists into the semantic merge
  have hL :
      (pref ++ (p, t) :: mid ++ (q, t) :: suff).map
          (fun r => (r.1, (denote θ r.2).proj A)) =
        pref.map (fun r => (r.1, (denote θ r.2).proj A)) ++
          (p, (denote θ t).proj A) ::
            mid.map (fun r => (r.1, (denote θ r.2).proj A)) ++
              (q, (denote θ t).proj A) ::
                suff.map (fun r => (r.1, (denote θ r.2).proj A)) := by
    simp [List.map_append]
  have hR :
      (pref ++ (p + q, t) :: mid ++ suff).map
          (fun r => (r.1, (denote θ r.2).proj A)) =
        pref.map (fun r => (r.1, (denote θ r.2).proj A)) ++
          (p + q, (denote θ t).proj A) ::
            mid.map (fun r => (r.1, (denote θ r.2).proj A)) ++
              suff.map (fun r => (r.1, (denote θ r.2).proj A)) := by
    simp [List.map_append]
  rw [hL, hR]
  exact semSum_merge ((denote θ t).proj A) _ _ _ _ _

lemma map_fst_pair (t : Term) : ∀ ps : List ℝ,
    (ps.map fun q => (q, t)).map Prod.fst = ps
  | [] => rfl
  | q :: qs => by simp [map_fst_pair t qs]

lemma sameTy_of_typed {Γ : Ctx} {θ : Env} {A : Ty} (hθ : Models θ Γ) :
    ∀ xs : List (ℝ × Term),
      (∀ p ∈ xs, Typing Γ p.2 A) → sameTy θ A xs = true
  | [], _ => by simp [sameTy]
  | p :: ps, hall => by
      have hp := denote_typed hθ (hall p (by simp))
      have ih := sameTy_of_typed hθ ps (fun q hq => hall q (by simp [hq]))
      simp [sameTy, hp, ih]

/-- Beta reduction preserves the original denotation. -/
theorem soundness_beta {Γ : Ctx} {θ : Env} {A0 B : Ty} {body arg : Term} {A : Ty}
    (hθ : Models θ Γ)
    (ht : Typing Γ ((Term.lam A0 B body).app arg) A) :
    denote θ ((Term.lam A0 B body).app arg) =
      denote θ (Term.subst (Term.subst0 arg) body) := by
  cases ht with
  | lolliE hsplit hfn harg =>
      cases hfn with
      | lolliI hbody =>
          have hargTy := denote_typed (Models.split_right hθ hsplit) harg
          have hbodyTy := denote_typed
            (Models.cons (Models.split_left hθ hsplit) hargTy) hbody
          have hA0 : (denote θ arg).ty = A0 := hargTy
          rw [denote_subst0, denote_eq_mk hbodyTy, denote_eq_mk hA0]
          simp [denote, Val.apply, Val.proj, hA0]

/-- Unitary collapse preserves the original denotation. -/
theorem soundness_unitaryDens {Γ : Ctx} {θ : Env} {m n : Nat} (h : m ≤ n)
    (U : Op m) (ρ : Op n) {A : Ty}
    (ht : Typing Γ (.unitary m U (.dens n ρ)) A) :
    denote θ (.unitary m U (.dens n ρ)) =
      denote θ (.dens n (evolve (padRight h U) ρ)) := by
  obtain ⟨n0, hA, hle, _, htρ⟩ := typing_unitary_inv ht
  obtain ⟨hden, _⟩ := typing_dens_inv htρ
  subst hA
  have hn : n0 = n := Ty.dens.inj hden
  subst hn
  simp [denote, Val.asDens, h]

/-- Tensor collapse preserves the original denotation. -/
theorem soundness_tensorDens {Γ : Ctx} {θ : Env} {n m : Nat} (ρ : Op n) (σ : Op m)
    {A : Ty} (ht : Typing Γ ((Term.dens n ρ).tensor (.dens m σ)) A) :
    denote θ ((Term.dens n ρ).tensor (.dens m σ)) =
      denote θ (.dens (n + m) (kronOp ρ σ)) := by
  obtain ⟨Γ1, Γ2, n', m', hA, _, htρ, htσ⟩ := typing_tensor_inv ht
  obtain ⟨hρty, _⟩ := typing_dens_inv htρ
  obtain ⟨hσty, _⟩ := typing_dens_inv htσ
  subst hA
  have hn : n' = n := Ty.dens.inj hρty
  have hm : m' = m := Ty.dens.inj hσty
  subst hn; subst hm
  simp [denote, Val.asDens]

/-- Collapse of a sum of density matrices preserves the original denotation. -/
theorem soundness_sumDens {Γ : Ctx} {θ : Env} {n : Nat} (xs : List (ℝ × Op n))
    {A : Ty}
    (ht : Typing Γ (.sum (xs.map fun p => (p.1, Term.dens n p.2))) A) :
    denote θ (.sum (xs.map fun p => (p.1, Term.dens n p.2))) =
      denote θ (.dens n (weightedSum xs)) := by
  obtain ⟨hne, _, hall⟩ := typing_sum_inv ht
  cases xs with
  | nil => exact (hne rfl).elim
  | cons p ps =>
      have hA : A = .dens n :=
        (typing_dens_inv (hall (p.1, .dens n p.2) (by simp))).1
      subst hA
      exact denote_dens_sum (by simp)

/-- A sum of identical terms denotes the term, under the original semantics. -/
theorem soundness_sumSame {Γ : Ctx} {θ : Env} (p : ℝ) (t : Term) (ps : List ℝ)
    {A : Ty}
    (hθ : Models θ Γ)
    (ht : Typing Γ (.sum ((p, t) :: ps.map fun q => (q, t))) A) :
    denote θ (.sum ((p, t) :: ps.map fun q => (q, t))) = denote θ t := by
  obtain ⟨_, hsum, hall⟩ := typing_sum_inv ht
  have hA := denote_typed hθ (hall (p, t) (by simp))
  have hcoeff : p + ps.sum = 1 := by
    simp [map_fst_pair t ps] at hsum
    exact hsum
  simpa [denote] using denoteSum_same (θ := θ) p t ps hA hcoeff

/-- Merging two equal summands preserves the original denotation. -/
theorem soundness_sumMerge {Γ : Ctx} {θ : Env}
    (pref mid suff : List (ℝ × Term)) (p q : ℝ) (t : Term) {A : Ty}
    (hθ : Models θ Γ)
    (ht : Typing Γ (.sum (pref ++ (p, t) :: mid ++ (q, t) :: suff)) A) :
    denote θ (.sum (pref ++ (p, t) :: mid ++ (q, t) :: suff)) =
      denote θ (.sum (pref ++ (p + q, t) :: mid ++ suff)) := by
  obtain ⟨_, _, hall⟩ := typing_sum_inv ht
  have hA := denote_typed hθ (hall (p, t) (by simp [List.mem_append]))
  have hsameL := sameTy_of_typed hθ _ hall
  have hsameR := sameTy_of_typed hθ _
    (fun r hr => sumMerge_typed hall hr)
  exact denote_sum_merge pref mid suff p q t hA hsameL hsameR

/-- Application is congruent for the original denotation. -/
theorem soundness_appL {θ : Env} {t t' r : Term}
    (h : denote θ t = denote θ t') :
    denote θ (.app t r) = denote θ (.app t' r) := by
  simp [denote, h]

theorem soundness_appR {θ : Env} {t r r' : Term}
    (h : denote θ r = denote θ r') :
    denote θ (.app t r) = denote θ (.app t r') := by
  simp [denote, h]

theorem soundness_unitary {θ : Env} {m : Nat} {U : Op m} {t t' : Term}
    (h : denote θ t = denote θ t') :
    denote θ (.unitary m U t) = denote θ (.unitary m U t') := by
  simp [denote, h]

theorem soundness_meas {θ : Env} {m : Nat} {t t' : Term}
    (h : denote θ t = denote θ t') :
    denote θ (.meas m t) = denote θ (.meas m t') := by
  simp [denote, h]

theorem soundness_tensorL {θ : Env} {t t' r : Term}
    (h : denote θ t = denote θ t') :
    denote θ (.tensor t r) = denote θ (.tensor t' r) := by
  simp [denote, h]

theorem soundness_tensorR {θ : Env} {t r r' : Term}
    (h : denote θ r = denote θ r') :
    denote θ (.tensor t r) = denote θ (.tensor t r') := by
  simp [denote, h]

theorem soundness_sumAt {θ : Env} (pref : List (ℝ × Term)) (p : ℝ)
    {t t' : Term} (suff : List (ℝ × Term))
    (h : denote θ t = denote θ t') :
    denote θ (.sum (pref ++ (p, t) :: suff)) =
      denote θ (.sum (pref ++ (p, t') :: suff)) := by
  apply denote_sum_eq_of_map
  simp [List.map_append, h]

theorem soundness_letcaseScrut {θ : Env} {m : Nat} {r r' : Term}
    {branches : List Term} (h : denote θ r = denote θ r') :
    denote θ (.letcase m r branches) = denote θ (.letcase m r' branches) := by
  simp [denote, h]

theorem soundness_qletSrc {θ : Env} {n : Nat} {t t' body : Term}
    (h : denote θ t = denote θ t') :
    denote θ (.qlet n t body) = denote θ (.qlet n t' body) := by
  simp [denote, h]

/-! ## A signed `letcaseSum` counterexample -/

namespace SoundnessCE

lemma sum_qubit2 (f : Qubit 2 → ℂ) : ∑ x, f x = f 0 + f 1 + f 2 + f 3 := by
  erw [Fin.sum_univ_four]

lemma mul_entry (A B : Op 2) (i j : Qubit 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j := by
  simp [Matrix.mul_apply, sum_qubit2]

lemma symm_eval (k : Fin 4) :
    (prodIndexEquiv 1 1).symm k =
      (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩) := by
  apply Prod.ext <;> apply Fin.ext <;> rfl

noncomputable def π0 : Op 2 := padRight (by decide : 1 ≤ 2) (basisProj 1 0)
noncomputable def π1m : Op 2 := padRight (by decide : 1 ≤ 2) (basisProj 1 1)

lemma π0_apply (i j : Qubit 2) :
    π0 i j = if i = j ∧ i.val / 2 = 0 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [π0, padRight, basisProj, idOp, kronOp, castOp, symm_eval]

lemma π1m_apply (i j : Qubit 2) :
    π1m i j = if i = j ∧ i.val / 2 = 1 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [π1m, padRight, basisProj, idOp, kronOp, castOp, symm_eval]

lemma π0_herm : π0.conjTranspose = π0 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [conjTranspose_apply, π0_apply]
  · simp [conjTranspose_apply, π0_apply, h, Ne.symm h]

lemma π1m_herm : π1m.conjTranspose = π1m := by
  ext i j
  by_cases h : i = j
  · subst h; simp [conjTranspose_apply, π1m_apply]
  · simp [conjTranspose_apply, π1m_apply, h, Ne.symm h]

noncomputable def plus : Op 1 := pauliProj .X 0
noncomputable def minus : Op 1 := pauliProj .X 1
noncomputable def rhoPlus : Op 2 := kronOp proj0 plus
noncomputable def rhoMinus : Op 2 := kronOp proj0 minus
noncomputable def rhoOne : Op 2 := kronOp proj1 proj0
noncomputable def block : Op 2 := rhoPlus - rhoMinus + rhoOne

lemma rhoPlus_apply (i j : Qubit 2) :
    rhoPlus i j = if i.val / 2 = 0 ∧ j.val / 2 = 0 then (1 / 2 : ℂ) else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [rhoPlus, plus, kronOp, proj0, pauliProj, symm_eval]

lemma rhoMinus_apply (i j : Qubit 2) :
    rhoMinus i j =
      if i.val / 2 = 0 ∧ j.val / 2 = 0 then
        (if i = j then (1 / 2 : ℂ) else (-1 / 2 : ℂ))
      else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [rhoMinus, minus, kronOp, proj0, pauliProj, symm_eval]

lemma rhoOne_apply (i j : Qubit 2) :
    rhoOne i j = if i = 2 ∧ j = 2 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [rhoOne, kronOp, proj0, proj1, symm_eval]

lemma block_apply (i j : Qubit 2) :
    block i j = rhoPlus i j - rhoMinus i j + rhoOne i j := by
  simp [block]

lemma block_01 : block 0 1 = 1 := by
  simp [block_apply, rhoPlus_apply, rhoMinus_apply, rhoOne_apply]
  norm_num

lemma rhoOne_01 : rhoOne 0 1 = 0 := by
  simp [rhoOne_apply]

lemma π0_mul_left (ρ : Op 2) (i j : Qubit 2) :
    (π0 * ρ) i j = if i.val / 2 = 0 then ρ i j else 0 := by
  rw [mul_entry]
  fin_cases i <;> simp [π0_apply]

lemma π1m_mul_left (ρ : Op 2) (i j : Qubit 2) :
    (π1m * ρ) i j = if i.val / 2 = 1 then ρ i j else 0 := by
  rw [mul_entry]
  fin_cases i <;> simp [π1m_apply]

lemma sandwich0_apply (ρ : Op 2) (i j : Qubit 2) :
    (π0 * ρ * π0) i j =
      if i.val / 2 = 0 ∧ j.val / 2 = 0 then ρ i j else 0 := by
  rw [mul_entry]
  fin_cases j <;> simp [π0_mul_left, π0_apply]

lemma sandwich1_apply (ρ : Op 2) (i j : Qubit 2) :
    (π1m * ρ * π1m) i j =
      if i.val / 2 = 1 ∧ j.val / 2 = 1 then ρ i j else 0 := by
  rw [mul_entry]
  fin_cases j <;> simp [π1m_mul_left, π1m_apply]

lemma born_eq_trace (π ρ : Op 2) (hπ : π.conjTranspose = π) (hidem : π * π = π) :
    bornProb π ρ = (π * ρ).trace.re := by
  simp [bornProb, hπ, hidem]

lemma π0_idem : π0 * π0 = π0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [π0_mul_left, π0_apply]

lemma π1m_idem : π1m * π1m = π1m := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [π1m_mul_left, π1m_apply]

lemma born0_block : bornProb π0 block = 0 := by
  rw [born_eq_trace π0 block π0_herm π0_idem]
  simp [Matrix.trace, Matrix.diag, sum_qubit2, π0_mul_left, block_apply,
    rhoPlus_apply, rhoMinus_apply, rhoOne_apply]

lemma sandwich0_block_01 : (π0 * block * π0) 0 1 = 1 := by
  rw [sandwich0_apply, block_01]
  simp

lemma measure_eq (ρ : Op 2) :
    measureOp (by decide : 1 ≤ 2) ρ = π0 * ρ * π0 + π1m * ρ * π1m := by
  have htwo : (∑ c : Qubit 1,
      padRight (by decide : 1 ≤ 2) (basisProj 1 c) * ρ *
        (padRight (by decide : 1 ≤ 2) (basisProj 1 c)).conjTranspose) =
      π0 * ρ * π0.conjTranspose + π1m * ρ * π1m.conjTranspose := by
    erw [Fin.sum_univ_two]
    rfl
  simpa [measureOp, π0_herm, π1m_herm] using htwo

lemma measure_rhoPlus : measureOp (by decide : 1 ≤ 2) rhoPlus = rhoPlus := by
  rw [measure_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sandwich0_apply, sandwich1_apply, rhoPlus_apply]

lemma measure_rhoMinus : measureOp (by decide : 1 ≤ 2) rhoMinus = rhoMinus := by
  rw [measure_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sandwich0_apply, sandwich1_apply, rhoMinus_apply]

lemma measure_rhoOne : measureOp (by decide : 1 ≤ 2) rhoOne = rhoOne := by
  rw [measure_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sandwich0_apply, sandwich1_apply, rhoOne_apply]

lemma measure_block : measureOp (by decide : 1 ≤ 2) block = block := by
  rw [measure_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sandwich0_apply, sandwich1_apply, block_apply, rhoPlus_apply,
      rhoMinus_apply, rhoOne_apply]

lemma isDensity_rhoPlus : IsDensity rhoPlus :=
  isDensity_kronOp isDensity_proj0 (isDensity_pauliProj .X 0)

lemma isDensity_rhoMinus : IsDensity rhoMinus :=
  isDensity_kronOp isDensity_proj0 (isDensity_pauliProj .X 1)

lemma isDensity_rhoOne : IsDensity rhoOne :=
  isDensity_kronOp isDensity_proj1 isDensity_proj0

noncomputable def wPlus : Term := .meas 1 (.dens 2 rhoPlus)
noncomputable def wMinus : Term := .meas 1 (.dens 2 rhoMinus)
noncomputable def wOne : Term := .meas 1 (.dens 2 rhoOne)

noncomputable def soundnessScrut : Term :=
  .sum [(1, wPlus), (-1, wMinus), (1, wOne)]

noncomputable def soundnessBranches : List Term := [.var 0, .var 0]

noncomputable def soundnessLeft : Term :=
  .letcase 1 soundnessScrut soundnessBranches

noncomputable def soundnessRight : Term :=
  .sum [(1, .letcase 1 wPlus soundnessBranches),
    (-1, .letcase 1 wMinus soundnessBranches),
    (1, .letcase 1 wOne soundnessBranches)]

lemma hat_wPlus : HatValue wPlus := .measDens 1 2 rhoPlus
lemma hat_wMinus : HatValue wMinus := .measDens 1 2 rhoMinus
lemma hat_wOne : HatValue wOne := .measDens 1 2 rhoOne

lemma wPlus_ne_wMinus : wPlus ≠ wMinus := by
  intro h
  have : rhoPlus = rhoMinus := by
    injection h with _ hdens
    injection hdens
  have hentry : rhoPlus 0 1 = rhoMinus 0 1 := by rw [this]
  simp [rhoPlus_apply, rhoMinus_apply] at hentry
  norm_num at hentry

lemma denote_wPlus :
    denote Env.empty wPlus = ⟨.meas 1 2, rhoPlus⟩ := by
  simp [wPlus, denote, Val.asDens, measure_rhoPlus]

lemma denote_wMinus :
    denote Env.empty wMinus = ⟨.meas 1 2, rhoMinus⟩ := by
  simp [wMinus, denote, Val.asDens, measure_rhoMinus]

lemma denote_wOne :
    denote Env.empty wOne = ⟨.meas 1 2, rhoOne⟩ := by
  simp [wOne, denote, Val.asDens, measure_rhoOne]

lemma denote_scrut :
    denote Env.empty soundnessScrut = ⟨.meas 1 2, block⟩ := by
  simp [soundnessScrut, denote, denoteSum]
  rw [denote_wPlus]
  cases hM : denote Env.empty wMinus
  cases hO : denote Env.empty wOne
  have hM' := denote_wMinus
  have hO' := denote_wOne
  simp [hM] at hM'
  simp [hO] at hO'
  cases hM'
  cases hO'
  subst_vars
  simp [sameTy, summandSem]
  rw [hM, hO]
  simp [semSum, semAdd, semSmul, Val.proj]
  ext i j
  simp [block, semZero]
  ring

lemma padProj_zero : padProj 1 2 0 = π0 := by
  simp [padProj, π0]

lemma padProj_one : padProj 1 2 1 = π1m := by
  simp [padProj, π1m]

lemma born0_rhoPlus : bornProb π0 rhoPlus = 1 := by
  rw [born_eq_trace π0 rhoPlus π0_herm π0_idem]
  simp [Matrix.trace, Matrix.diag, sum_qubit2, π0_mul_left, rhoPlus_apply]
  norm_num

lemma born1_rhoPlus : bornProb π1m rhoPlus = 0 := by
  rw [born_eq_trace π1m rhoPlus π1m_herm π1m_idem]
  simp [Matrix.trace, Matrix.diag, sum_qubit2, π1m_mul_left, rhoPlus_apply]

lemma post_rhoPlus : postMeas π0 rhoPlus = rhoPlus := by
  have hp : bornProb π0 rhoPlus ≠ 0 := by
    rw [born0_rhoPlus]; norm_num
  simp [postMeas, born0_rhoPlus, π0_herm]
  ext i j
  simp [sandwich0_apply, rhoPlus_apply]

lemma denote_branch (ρ : Op 2) :
    denote (Env.empty.cons ⟨.dens 2, ρ⟩) (.var 0) = ⟨.dens 2, ρ⟩ := by
  simp [denote]

lemma born1_block : bornProb π1m block = 1 := by
  rw [born_eq_trace π1m block π1m_herm π1m_idem]
  simp [Matrix.trace, Matrix.diag, sum_qubit2, π1m_mul_left, block_apply,
    rhoPlus_apply, rhoMinus_apply, rhoOne_apply]

lemma post_block_one : postMeas π1m block = rhoOne := by
  have hp : bornProb π1m block ≠ 0 := by
    rw [born1_block]; norm_num
  simp [postMeas, born1_block, π1m_herm]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sandwich1_apply, block_apply, rhoPlus_apply, rhoMinus_apply, rhoOne_apply]

lemma born0_rhoMinus : bornProb π0 rhoMinus = 1 := by
  rw [born_eq_trace π0 rhoMinus π0_herm π0_idem]
  simp [Matrix.trace, Matrix.diag, sum_qubit2, π0_mul_left, rhoMinus_apply]
  norm_num

lemma born1_rhoMinus : bornProb π1m rhoMinus = 0 := by
  rw [born_eq_trace π1m rhoMinus π1m_herm π1m_idem]
  simp [Matrix.trace, Matrix.diag, sum_qubit2, π1m_mul_left, rhoMinus_apply]

lemma post_rhoMinus : postMeas π0 rhoMinus = rhoMinus := by
  simp [postMeas, born0_rhoMinus, π0_herm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sandwich0_apply, rhoMinus_apply]

lemma born0_rhoOne : bornProb π0 rhoOne = 0 := by
  rw [born_eq_trace π0 rhoOne π0_herm π0_idem]
  simp [Matrix.trace, Matrix.diag, sum_qubit2, π0_mul_left, rhoOne_apply]

lemma born1_rhoOne : bornProb π1m rhoOne = 1 := by
  rw [born_eq_trace π1m rhoOne π1m_herm π1m_idem]
  simp [Matrix.trace, Matrix.diag, sum_qubit2, π1m_mul_left, rhoOne_apply]

lemma post_rhoOne : postMeas π1m rhoOne = rhoOne := by
  simp [postMeas, born1_rhoOne, π1m_herm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sandwich1_apply, rhoOne_apply]

lemma branchTy_soundness :
    branchTy Env.empty 2 soundnessBranches = .dens 2 := by
  simp [soundnessBranches, branchTy, denote]

lemma denote_letcase_matrix (scrut : Term) (ρ : Op 2)
    (h : denote Env.empty scrut = ⟨.meas 1 2, ρ⟩) :
    denote Env.empty (.letcase 1 scrut soundnessBranches) =
      ⟨.dens 2,
        semSum (.dens 2)
          (letcaseBranchVals Env.empty 1 2 (.dens 2) ρ 0 soundnessBranches)⟩ := by
  simp [denote]
  rw [h]
  simp [branchTy_soundness]
  rfl

lemma branchVals_eq (ρ : Op 2) :
    letcaseBranchVals Env.empty 1 2 (.dens 2) ρ 0 soundnessBranches =
      [(bornProb π0 ρ, postMeas π0 ρ), (bornProb π1m ρ, postMeas π1m ρ)] := by
  simp [soundnessBranches, letcaseBranchVals, padProj_zero, denote, Val.proj]
  rw [padProj_one]
  simp

lemma semSum_two (p q : ℝ) (ρ σ : Op 2) :
    semSum (.dens 2) [(p, ρ), (q, σ)] = p • ρ + q • σ := by
  simp [semSum, semAdd, semSmul, semZero]

lemma denote_left :
    denote Env.empty soundnessLeft = ⟨.dens 2, rhoOne⟩ := by
  rw [soundnessLeft, denote_letcase_matrix soundnessScrut block denote_scrut,
    branchVals_eq, semSum_two, born0_block, born1_block, post_block_one]
  simp

lemma denote_case_plus :
    denote Env.empty (.letcase 1 wPlus soundnessBranches) = ⟨.dens 2, rhoPlus⟩ := by
  rw [denote_letcase_matrix wPlus rhoPlus denote_wPlus, branchVals_eq, semSum_two,
    born0_rhoPlus, born1_rhoPlus, post_rhoPlus]
  simp

lemma denote_case_minus :
    denote Env.empty (.letcase 1 wMinus soundnessBranches) = ⟨.dens 2, rhoMinus⟩ := by
  rw [denote_letcase_matrix wMinus rhoMinus denote_wMinus, branchVals_eq, semSum_two,
    born0_rhoMinus, born1_rhoMinus, post_rhoMinus]
  simp

lemma denote_case_one :
    denote Env.empty (.letcase 1 wOne soundnessBranches) = ⟨.dens 2, rhoOne⟩ := by
  rw [denote_letcase_matrix wOne rhoOne denote_wOne, branchVals_eq, semSum_two,
    born0_rhoOne, born1_rhoOne, post_rhoOne]
  simp

lemma denote_right :
    denote Env.empty soundnessRight = ⟨.dens 2, block⟩ := by
  simp only [soundnessRight, denote, denoteSum]
  have hPlus := denote_case_plus
  simp [denote] at hPlus
  rw [hPlus]
  simp [sameTy, summandSem]
  rw [denote_case_minus, denote_case_one]
  simp [semSum, semAdd, semSmul, Val.proj]
  ext i j
  simp [block, semZero]
  ring

lemma denote_left_ne_right :
    denote Env.empty soundnessLeft ≠ denote Env.empty soundnessRight := by
  intro h
  rw [denote_left, denote_right] at h
  have hval : rhoOne = block := by
    injection h
  have : rhoOne 0 1 = block 0 1 := by rw [hval]
  simp [rhoOne_01, block_01] at this

lemma typing_branch :
    Typing (Ctx.single (.dens 2)) (.var 0) (.dens 2) :=
  Typing.ax (by simp [Ctx.single, Ctx.cons])

lemma typing_soundnessLeft :
    Typing Ctx.empty soundnessLeft (.dens 2) := by
  refine Typing.letcase (n := 2) (by simp [soundnessBranches]) ?_ ?_
  · intro t ht
    simp [soundnessBranches] at ht
    subst ht
    exact typing_branch
  · refine Typing.sum (by simp) (by simp) ?_
    intro p hp
    simp at hp
    rcases hp with hp | hp | hp
    · subst hp
      exact Typing.meas (by decide) (Typing.densAx isDensity_rhoPlus)
    · subst hp
      exact Typing.meas (by decide) (Typing.densAx isDensity_rhoMinus)
    · subst hp
      exact Typing.meas (by decide) (Typing.densAx isDensity_rhoOne)

lemma soundnessLeft_step : Step soundnessLeft soundnessRight := by
  refine Step.letcaseSum 1 [(1, wPlus), (-1, wMinus), (1, wOne)] soundnessBranches ?_
  intro p hp
  simp at hp
  rcases hp with hp | hp | hp
  · subst hp; exact hat_wPlus
  · subst hp; exact hat_wMinus
  · subst hp; exact hat_wOne

/-- The inequality does not depend on the matrix chosen for the undefined
post-measurement state. Outcome `0` has weight zero, and outcome `1`
contributes `rhoOne`, so every stand-in `σ` gives `rhoOne`, which is not
`block`. -/
theorem default_independent (σ : Op 2) :
    (0 : ℝ) • σ + (1 : ℝ) • rhoOne ≠ block := by
  intro h
  have h01 : ((0 : ℝ) • σ + (1 : ℝ) • rhoOne) 0 1 = block 0 1 := by rw [h]
  have hleft : ((0 : ℝ) • σ + (1 : ℝ) • rhoOne) 0 1 = 0 := by
    simp [rhoOne_01]
  have hright : block 0 1 = 1 := block_01
  rw [hleft, hright] at h01
  norm_num at h01

end SoundnessCE

/-- The distributivity rule `letcaseSum` does not preserve denotation.
The scrutinee is a well-typed sum of measurements whose total Born weight
for outcome `0` is zero, while `π₀ ρ π₀†` is nonzero. The paper's
`letcase^∘` clause divides by that weight, so the clause is undefined on
the redex. The inequality does not depend on the stand-in matrix used for
that undefined state: the vanishing coefficient multiplies the stand-in by
zero, and the remaining outcome contributes `rhoOne`, which differs from
`block`. -/
theorem soundness_counterexample :
    Typing Ctx.empty SoundnessCE.soundnessLeft (.dens 2) ∧
      Step SoundnessCE.soundnessLeft SoundnessCE.soundnessRight ∧
      denote Env.empty SoundnessCE.soundnessLeft ≠ denote Env.empty SoundnessCE.soundnessRight ∧
      bornProb SoundnessCE.π0 SoundnessCE.block = 0 ∧
      (SoundnessCE.π0 * SoundnessCE.block * SoundnessCE.π0) 0 1 ≠ 0 :=
  ⟨SoundnessCE.typing_soundnessLeft, SoundnessCE.soundnessLeft_step, SoundnessCE.denote_left_ne_right, SoundnessCE.born0_block,
    by simp [SoundnessCE.sandwich0_block_01]⟩

/-- For every stand-in matrix, the vanishing outcome contributes zero and the
remaining outcome contributes `rhoOne`, which differs from `block`. -/
theorem soundness_counterexample_default_independent (σ : Op 2) :
    (0 : ℝ) • σ + (1 : ℝ) • SoundnessCE.rhoOne ≠ SoundnessCE.block :=
  SoundnessCE.default_independent σ

/-- Theorem 5.4, as stated, does not hold for the calculus of Tables 2 and 4
with the coefficient revision of Section 3.4. -/
theorem not_soundness :
    ¬ ∀ (θ : Env) (t r : Term),
        Typing Ctx.empty t (.dens 2) → Step t r →
          denote θ t = denote θ r := by
  intro h
  exact SoundnessCE.denote_left_ne_right
    (h Env.empty _ _ SoundnessCE.typing_soundnessLeft SoundnessCE.soundnessLeft_step)

end LambdaRhoCirc
