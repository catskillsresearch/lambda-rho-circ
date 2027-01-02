module

public import LambdaRhoCirc.StatementDefs

public import LambdaRhoCirc.Semantics.Repaired.Substitution
public import LambdaRhoCirc.Semantics.Soundness
public import LambdaRhoCirc.Semantics.SubjectReduction

/-!
# Soundness of the repaired semantics

Theorem 5.4 for the repaired interpretation. In this interpretation, `meas`
stores its input matrix with weight one, and `letcase` computes Born weights and
post-measurement states separately for each stored matrix before combining the
branch results. Every reduction rule,
including `letcaseSum`, preserves the denotation of a well-typed term.
-/

@[expose] public section

open Matrix
open scoped Kronecker Classical

namespace LambdaRhoCirc.Repaired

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
    (h : (denote θ t).ty = A) : denote θ t = ⟨A, (denote θ t).proj A⟩ :=
  val_eq_of_ty h

lemma semSum_eq_sum (A : Ty) : ∀ xs : List (ℝ × Sem A),
    semSum A xs = (xs.map fun p => p.1 • p.2).sum
  | [] => by simp [semSum, semZero]
  | p :: ps => by simp [semSum, semAdd, semSmul, semSum_eq_sum A ps]

lemma denote_meas_dens {θ : Env} {m n : Nat} (h : m ≤ n) (ρ : Op n) :
    denote θ (.meas m (.dens n ρ)) = ⟨.meas m n, Finsupp.single ρ 1⟩ := by
  simp [denote, Val.asDens, h]

lemma branchVals_length {θ : Env} {m n : Nat} {A : Ty} {ρ : Op n} :
    ∀ (branches : List Term) (i : Nat),
      (letcaseBranchVals θ m n A ρ i branches).length = branches.length
  | [], _ => rfl
  | _ :: bs, i => by simp [letcaseBranchVals, branchVals_length bs]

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
      have hty :
          ps.map (fun p => (denote θ p.2).ty) =
            qs.map (fun p => (denote θ p.2).ty) := by
        have htail := h.2
        clear h
        induction ps generalizing qs with
        | nil => cases qs <;> simp at htail ⊢
        | cons p' ps' ihps =>
            cases qs with
            | nil => simp at htail
            | cons q' qs' =>
                simp at htail
                simp [htail.1.2, ihps qs' htail.2]
      have hp := h.1
      have hsame :
          sameTy θ (denote θ p.2).ty ps = sameTy θ (denote θ q.2).ty qs := by
        have hfun : ∀ xs ys : List (ℝ × Term),
            xs.map (fun p => (denote θ p.2).ty) =
              ys.map (fun p => (denote θ p.2).ty) →
            ∀ A, sameTy θ A xs = sameTy θ A ys := by
          intro xs
          induction xs with
          | nil =>
              intro ys h A
              cases ys <;> simp [sameTy] at h ⊢
          | cons x xs ih =>
              intro ys h A
              cases ys with
              | nil => simp at h
              | cons y ys =>
                  simp at h
                  simp [sameTy, h.1, ih ys h.2 A]
        rw [hp.2]
        exact hfun ps qs hty _
      have hsummand :
          summandSem θ (denote θ q.2).ty ps = summandSem θ (denote θ q.2).ty qs := by
        have hfun : ∀ xs ys : List (ℝ × Term),
            xs.map (fun p => (p.1, denote θ p.2)) =
              ys.map (fun p => (p.1, denote θ p.2)) →
            ∀ A, summandSem θ A xs = summandSem θ A ys := by
          intro xs
          induction xs with
          | nil =>
              intro ys h A
              cases ys <;> simp [summandSem] at h ⊢
          | cons x xs ih =>
              intro ys h A
              cases ys with
              | nil => simp at h
              | cons y ys =>
                  simp at h
                  simp [summandSem, h.1.1, h.1.2, ih ys h.2 A]
        exact hfun ps qs h.2 _
      simp only [denoteSum]
      rw [hp.1, hp.2]
      rw [hp.2] at hsame
      rw [hsame, hsummand]

lemma sameTy_of_typed {Γ : Ctx} {θ : Env} {A : Ty} (hθ : Models θ Γ) :
    ∀ xs : List (ℝ × Term),
      (∀ p ∈ xs, Typing Γ p.2 A) → sameTy θ A xs = true
  | [], _ => by simp [sameTy]
  | p :: ps, hall => by
      have hp := denote_typed hθ (hall p (by simp))
      have ih := sameTy_of_typed hθ ps (fun q hq => hall q (by simp [hq]))
      simp [sameTy, hp, ih]

lemma summandSem_proj {θ : Env} {A : Ty} :
    ∀ xs : List (ℝ × Term),
      (∀ r ∈ xs, (denote θ r.2).ty = A) →
        summandSem θ A xs = xs.map fun r => (r.1, (denote θ r.2).proj A)
  | [], _ => by simp [summandSem]
  | r :: rs, hall => by
      simp [summandSem, hall r (by simp), Val.proj]
      exact summandSem_proj rs (fun s hs => hall s (by simp [hs]))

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

lemma denote_sum_of_same {θ : Env} {A : Ty} {xs : List (ℝ × Term)}
    (hne : xs ≠ []) (hsame : sameTy θ A xs = true) :
    denote θ (.sum xs) =
      ⟨A, semSum A (xs.map fun r => (r.1, (denote θ r.2).proj A))⟩ := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons s ss =>
      have hall := sameTy_all (s :: ss) hsame
      have hty : (denote θ s.2).ty = A := hall s (by simp)
      have htail : sameTy θ A ss = true := by
        simp [sameTy] at hsame
        exact hsame.2
      cases hty
      simp [denote, denoteSum, htail]
      rw [summandSem_proj ss (fun r hr => hall r (by simp [hr]))]

lemma dens_proj {θ : Env} {n : Nat} (ρ : Op n) :
    (denote θ (.dens n ρ)).proj (.dens n) = ρ := by
  simp [denote, Val.proj]

lemma map_dens_proj {θ : Env} {n : Nat} :
    ∀ xs : List (ℝ × Op n),
      (xs.map fun q => (q.1, Term.dens n q.2)).map
          (fun r => (r.1, (denote θ r.2).proj (.dens n))) =
        xs.map fun q => (q.1, q.2)
  | [] => rfl
  | q :: qs => by simp [dens_proj, map_dens_proj qs]

lemma weighted_eq_semSum {n : Nat} :
    ∀ xs : List (ℝ × Op n),
      semSum (.dens n) (xs.map fun q => (q.1, q.2)) = weightedSum xs
  | [] => by simp [semSum, semZero, weightedSum]
  | q :: qs => by
      change q.1 • q.2 + semSum (.dens n) (qs.map fun q => (q.1, q.2)) =
        (q.1 : ℂ) • q.2 + weightedSum qs
      rw [real_smul_op, weighted_eq_semSum qs]

lemma map_same_proj {θ : Env} {A : Ty} (t : Term)
    (hA : (denote θ t).ty = A) :
    ∀ ps : List ℝ,
      (ps.map fun q => (q, t)).map (fun r => (r.1, (denote θ r.2).proj A)) =
        ps.map fun q => (q, (denote θ t).proj A)
  | [] => rfl
  | q :: qs => by simp [map_same_proj t hA qs]

lemma fold_smul {A : Ty} (v : Sem A) :
    ∀ cs : List ℝ, (cs.map fun q => q • v).sum = cs.sum • v
  | [] => by simp
  | c :: cs => by simp [fold_smul v cs, add_smul]

lemma map_fst_pair (t : Term) : ∀ ps : List ℝ,
    (ps.map fun q => (q, t)).map Prod.fst = ps
  | [] => rfl
  | q :: qs => by simp [map_fst_pair t qs]

lemma padProj_of_le {m n : Nat} (h : m ≤ n) (i : Fin (2 ^ m)) :
    padProj m n i = padRight h (basisProj m i) := by
  simp [padProj, h]

lemma getD_eq_get {α : Type} (xs : List α) (i : Nat) (d : α) (hi : i < xs.length) :
    xs.getD i d = xs[i] := by
  simp [List.getD, hi]

lemma branchVals_get {θ : Env} {m n : Nat} {A : Ty} {ρ : Op n} :
    ∀ (bs : List Term) (k i : Nat) (hi : i < bs.length),
      (letcaseBranchVals θ m n A ρ k bs)[i]'(by
          simp [branchVals_length]; exact hi) =
        let idx := (k + i) % (2 ^ m)
        let π := padProj m n ⟨idx, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
        (bornProb π ρ,
          (denote (θ.cons ⟨.dens n, postMeas π ρ⟩) bs[i]).proj A)
  | b :: bs, k, 0, _ => by
      simp [letcaseBranchVals]
  | b :: bs, k, i + 1, hi => by
      have hi' : i < bs.length := Nat.lt_of_succ_lt_succ hi
      simp [letcaseBranchVals]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        branchVals_get bs (k + 1) i hi'

lemma letcaseSem_add {θ : Env} {m n : Nat} {A : Ty} {branches : List Term}
    (μ ν : Op n →₀ ℝ) :
    letcaseSem θ m n A (μ + ν) branches =
      letcaseSem θ m n A μ branches + letcaseSem θ m n A ν branches := by
  simp [letcaseSem]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => add_smul _ _ _)

lemma letcaseSem_smul {θ : Env} {m n : Nat} {A : Ty} {branches : List Term}
    (c : ℝ) (μ : Op n →₀ ℝ) :
    letcaseSem θ m n A (c • μ) branches = c • letcaseSem θ m n A μ branches := by
  simp [letcaseSem]
  rw [Finsupp.sum_smul_index]
  · simp [Finsupp.sum, Finset.smul_sum, smul_smul]
  · intro; simp

lemma denote_letcase_of_meas {θ : Env} {m n : Nat} {scrut : Term} {branches : List Term}
    {A : Ty} {μ : Op n →₀ ℝ}
    (hscr : denote θ scrut = ⟨.meas m n, μ⟩)
    (hbranch : branchTy θ n branches = A) :
    denote θ (.letcase m scrut branches) = ⟨A, letcaseSem θ m n A μ branches⟩ := by
  simp [denote, hscr, hbranch, letcaseSem, clause]
  rw [hbranch]

/-- Soundness of the repaired semantics: every reduction preserves the
denotation of a well-typed term. -/
theorem soundness {Γ : Ctx} {θ : Env} {t r : Term} {A : Ty}
    (hθ : Models θ Γ) (ht : Typing Γ t A) (hs : Step t r) :
    denote θ t = denote θ r := by
  induction hs generalizing Γ θ A with
  | beta A0 B body arg =>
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
  | unitaryDens h U ρ =>
      obtain ⟨n0, hA, hle, _, htρ⟩ := typing_unitary_inv ht
      obtain ⟨hden, _⟩ := typing_dens_inv htρ
      subst hA
      have hn : n0 = _ := Ty.dens.inj hden
      subst hn
      simp [denote, Val.asDens, h]
  | tensorDens ρ σ =>
      obtain ⟨Γ1, Γ2, n, m, hA, _, htρ, htσ⟩ := typing_tensor_inv ht
      obtain ⟨hρty, _⟩ := typing_dens_inv htρ
      obtain ⟨hσty, _⟩ := typing_dens_inv htσ
      subst hA
      have hn : n = _ := Ty.dens.inj hρty
      have hm : m = _ := Ty.dens.inj hσty
      subst hn; subst hm
      simp [denote, Val.asDens]
  | sumDens xs =>
      obtain ⟨hne, _, hall⟩ := typing_sum_inv ht
      cases xs with
      | nil => exact (hne rfl).elim
      | cons p ps =>
          have hA : A = .dens _ :=
            (typing_dens_inv (hall (p.1, .dens _ p.2) (by simp))).1
          subst hA
          have hsame := sameTy_of_typed hθ _ hall
          rw [denote_sum_of_same (by simp) hsame]
          refine congrArg (Val.mk _) ?_
          rw [map_dens_proj, weighted_eq_semSum]
  | sumSame p t ps =>
      obtain ⟨_, hsum, hall⟩ := typing_sum_inv ht
      have hA := denote_typed hθ (hall (p, t) (by simp))
      have hcoeff : p + ps.sum = 1 := by
        simp [map_fst_pair t ps] at hsum
        exact hsum
      have hsame := sameTy_of_typed hθ _ hall
      rw [denote_sum_of_same (by simp) hsame, denote_eq_mk hA]
      refine congrArg (Val.mk _) ?_
      have hproj :
          ((p, t) :: ps.map fun q => (q, t)).map
              (fun r => (r.1, (denote θ r.2).proj A)) =
            (p, (denote θ t).proj A) ::
              ps.map fun q => (q, (denote θ t).proj A) := by
        simp [map_same_proj t hA ps]
      rw [hproj, semSum_eq_sum]
      simp only [List.map_cons, List.map_map, List.sum_cons, Function.comp_def]
      rw [fold_smul, ← add_smul, hcoeff, one_smul]
  | sumMerge pref mid suff p q t =>
      obtain ⟨_, _, hall⟩ := typing_sum_inv ht
      have hsameL := sameTy_of_typed hθ _ hall
      have hsameR := sameTy_of_typed hθ _
        (fun r hr => sumMerge_typed hall hr)
      rw [denote_sum_of_same (by simp) hsameL, denote_sum_of_same (by simp) hsameR]
      refine congrArg (Val.mk _) ?_
      simp [semSum_eq_sum, List.map_append, List.sum_append, add_smul]
      abel
  | sumApp xs r =>
      obtain ⟨Γ1, Γ2, B, hsplit, hsum, hr⟩ := typing_app_inv ht
      obtain ⟨hne, _, hall⟩ := typing_sum_inv hsum
      have hθ1 := Models.split_left hθ hsplit
      have hθ2 := Models.split_right hθ hsplit
      have harg := denote_typed hθ2 hr
      have hsame := sameTy_of_typed hθ1 _ hall
      have happ : ∀ q ∈ xs,
          (denote θ (.app q.2 r)).ty = A ∧
            (denote θ (.app q.2 r)).proj A =
              (denote θ q.2).proj (.lolli B A) ((denote θ r).proj B) := by
        intro q hq
        have hf := denote_typed hθ1 (hall q hq)
        have happly : denote θ (.app q.2 r) =
            ⟨A, (denote θ q.2).proj (.lolli B A) ((denote θ r).proj B)⟩ := by
          change (denote θ q.2).apply (denote θ r) = _
          rw [denote_eq_mk hf, denote_eq_mk harg]
          simp [Val.apply, Val.proj, hf, harg]
        rw [happly]
        simp [Val.proj]
      cases xs with
      | nil => exact (hne rfl).elim
      | cons p ps =>
          have hsameApp : sameTy θ A ((p :: ps).map fun q => (q.1, .app q.2 r)) = true := by
            refine sameTy_of_typed hθ _ ?_
            intro q hq
            obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
            exact Typing.lolliE hsplit (hall q0 hq0) hr
          rw [denote_sum_of_same (by simp) hsameApp]
          have hsumden := denote_sum_of_same (θ := θ) (xs := p :: ps) (by simp) hsame
          change (denote θ (.sum (p :: ps))).apply (denote θ r) = _
          rw [hsumden, denote_eq_mk harg]
          simp [Val.apply]
          have hdist : ∀ fs : List (ℝ × Sem (.lolli B A)), ∀ x : Sem B,
              semSum (.lolli B A) fs x = semSum A (fs.map fun q => (q.1, q.2 x)) := by
            intro fs
            induction fs with
            | nil =>
                intro x
                simp [semSum, semZero]
            | cons f fs ih =>
                intro x
                simp [semSum, semAdd, semSmul, ih]
          rw [hdist]
          congr 1
          have hmap : ∀ xs : List (ℝ × Term),
              (∀ q ∈ xs,
                (denote θ (.app q.2 r)).proj A =
                  (denote θ q.2).proj (.lolli B A) ((denote θ r).proj B)) →
              (xs.map fun q => (q.1, .app q.2 r)).map
                  (fun s => (s.1, (denote θ s.2).proj A)) =
                (xs.map fun q => (q.1, (denote θ q.2).proj (.lolli B A))).map
                  (fun s => (s.1, s.2 ((denote θ r).proj B))) := by
            intro xs
            induction xs with
            | nil => intro _; rfl
            | cons q qs ihxs =>
                intro hallq
                simp [hallq q (by simp), ihxs (fun s hs => hallq s (by simp [hs]))]
          simp [List.map_map, Val.proj]
          constructor
          · exact ((happ p (by simp)).2).symm
          · intro a b hb
            exact ((happ (a, b) (by simp [hb])).2).symm
  | letcaseMeas m n h ρ branches hlen =>
      obtain ⟨n0, hlen', hbr, hmeas⟩ := typing_letcase_inv ht
      obtain ⟨n1, hmeasTy, hle, htρ⟩ := typing_meas_inv hmeas
      obtain ⟨hden, _⟩ := typing_dens_inv htρ
      have hn : n0 = n := by
        have := Ty.meas.inj hmeasTy
        exact this.2.trans (Ty.dens.inj hden)
      subst hn
      have hscr := denote_meas_dens (θ := θ) h ρ
      have hbranch : branchTy θ n0 branches = A := by
        cases branches with
        | nil =>
            have : 2 ^ m ≠ 0 := pow_ne_zero m (by decide)
            exact (this hlen.symm).elim
        | cons b bs =>
            have hmodel : Models (θ.cons ⟨.dens n0, (0 : Op n0)⟩)
                (Ctx.single (.dens n0)) := by
              intro i C hC
              cases i with
              | zero =>
                  simp [Ctx.single, Ctx.cons] at hC
                  subst hC
                  rfl
              | succ i =>
                  simp [Ctx.single, Ctx.cons_succ, Ctx.empty] at hC
            simpa [branchTy] using denote_typed hmodel (hbr b (by simp))
      have hleft : denote θ (.letcase m (.meas m (.dens n0 ρ)) branches) =
          ⟨A, clause θ m n0 A ρ branches⟩ := by
        simp [denote, Val.asDens, h, hbranch, clause, Finsupp.sum_single_index]
        rw [hbranch]
      rw [hleft]
      let reduct := (List.finRange (2 ^ m)).map fun i =>
        let π := padRight h (basisProj m i)
        (bornProb π ρ,
          Term.subst (Term.subst0 (.dens n0 (postMeas π ρ)))
            (branches.getD i.val (.dens n0 ρ)))
      have hmodel : ∀ ρi : Op n0,
          Models (θ.cons ⟨.dens n0, ρi⟩) (Ctx.single (.dens n0)) := by
        intro ρi i C hC
        cases i with
        | zero =>
            simp [Ctx.single, Ctx.cons] at hC
            subst hC
            rfl
        | succ i =>
            simp [Ctx.single, Ctx.cons_succ, Ctx.empty] at hC
      have hsummand : ∀ i : Fin (2 ^ m),
          denote θ (Term.subst (Term.subst0 (.dens n0 (postMeas (padRight h (basisProj m i)) ρ)))
              (branches.getD i.val (.dens n0 ρ))) =
            ⟨A, (denote (θ.cons ⟨.dens n0, postMeas (padProj m n0 i) ρ⟩)
              (branches.getD i.val (.dens n0 ρ))).proj A⟩ := by
        intro i
        have hi : i.val < branches.length := by
          have := i.isLt
          omega
        have hb := hbr _ (List.getElem_mem hi)
        rw [getD_eq_get _ _ _ hi, denote_subst0]
        have hty := denote_typed
          (hmodel (postMeas (padRight h (basisProj m i)) ρ)) hb
        rw [padProj_of_le h]
        exact denote_eq_mk hty
      have hvals : letcaseBranchVals θ m n0 A ρ 0 branches =
          reduct.map fun s => (s.1, (denote θ s.2).proj A) := by
        apply List.ext_getElem
        · simp [branchVals_length, reduct]
          omega
        · intro j hj1 hj2
          have hj : j < 2 ^ m := by
            simp [reduct] at hj2
            exact hj2
          have hjb : j < branches.length := by omega
          have hmod : j % 2 ^ m = j := Nat.mod_eq_of_lt hj
          have hget := branchVals_get (θ := θ) (m := m) (n := n0) (A := A) (ρ := ρ)
            branches 0 j hjb
          simp [hmod] at hget
          rw [hget]
          simp [reduct, padProj_of_le h]
          have hs := hsummand ⟨j, hj⟩
          simp [padProj_of_le h, List.getD, hjb] at hs
          have hty : (denote θ (Term.subst
              (Term.subst0 (.dens n0 (postMeas (padRight h (basisProj m ⟨j, hj⟩)) ρ)))
              (branches.getD j (.dens n0 ρ)))).ty = A := by
            simpa [List.getD, hjb] using congrArg Val.ty hs
          have hs' : denote θ (Term.subst
              (Term.subst0 (.dens n0 (postMeas (padRight h (basisProj m ⟨j, hj⟩)) ρ)))
              branches[j]) =
            ⟨A, (denote (θ.cons ⟨.dens n0, postMeas (padRight h (basisProj m ⟨j, hj⟩)) ρ⟩)
              branches[j]).proj A⟩ := by
            simpa [List.getD, hjb] using hs
          have hp := congrArg (Val.proj A) hs'
          have hty' : (denote θ (Term.subst
              (Term.subst0 (.dens n0 (postMeas (padRight h (basisProj m ⟨j, hj⟩)) ρ)))
              branches[j])).ty = A := by
            rw [hs']
          have hbrTy := denote_typed
            (hmodel (postMeas (padRight h (basisProj m ⟨j, hj⟩)) ρ))
            (hbr _ (List.getElem_mem hjb))
          simp [List.getElem?_eq_getElem hjb]
          have hp := congrArg (Val.proj A) hs'
          simp [Val.proj] at hp
          exact hp.symm
      have hneR : reduct ≠ [] := by
        have : 0 < 2 ^ m := Nat.pow_pos (by decide)
        simp [reduct, List.finRange]
      have hsameR : sameTy θ A reduct = true := by
        have hlist : ∀ is : List (Fin (2 ^ m)),
            sameTy θ A (is.map fun i =>
              (bornProb (padRight h (basisProj m i)) ρ,
                Term.subst (Term.subst0 (.dens n0 (postMeas (padRight h (basisProj m i)) ρ)))
                  (branches.getD i.val (.dens n0 ρ)))) = true := by
          intro is
          induction is with
          | nil => simp [sameTy]
          | cons i is ih =>
              have hty : (denote θ (Term.subst
                  (Term.subst0 (.dens n0 (postMeas (padRight h (basisProj m i)) ρ)))
                  (branches.getD i.val (.dens n0 ρ)))).ty = A := by
                rw [hsummand i]
              simp [sameTy]
              exact ⟨hty, ih⟩
        simpa [reduct] using hlist (List.finRange (2 ^ m))
      have hred : denote θ (.sum reduct) = ⟨A, clause θ m n0 A ρ branches⟩ := by
        rw [denote_sum_of_same hneR hsameR, ← hvals]
        simp [clause]
      convert hred.symm
      rename_i i
      have hi : i.val < branches.length := by
        have := i.isLt
        omega
      simp [List.getD, hi]
  | letcaseSum m xs branches hhat =>
      obtain ⟨n, hlen, hbr, hscr⟩ := typing_letcase_inv ht
      obtain ⟨hne, _, hall⟩ := typing_sum_inv hscr
      have hsame := sameTy_of_typed hθ _ hall
      have hbranch : branchTy θ n branches = A := by
        cases branches with
        | nil =>
            have : 2 ^ m ≠ 0 := pow_ne_zero m (by decide)
            exact (this hlen.symm).elim
        | cons b bs =>
            have hmodel : Models (θ.cons ⟨.dens n, (0 : Op n)⟩) (Ctx.single (.dens n)) := by
              intro i C hC
              cases i with
              | zero =>
                  simp [Ctx.single, Ctx.cons] at hC
                  subst hC
                  rfl
              | succ i =>
                  simp [Ctx.single, Ctx.cons_succ, Ctx.empty] at hC
            simpa [branchTy] using denote_typed hmodel (hbr b (by simp))
      cases xs with
      | nil => exact (hne rfl).elim
      | cons p ps =>
          have hsum := denote_sum_of_same (θ := θ) (by simp) hsame
          have hscrTy := denote_typed hθ hscr
          have hsumden := denote_sum_of_same (θ := θ) (by simp) hsame
          have hleft : denote θ (.letcase m (.sum (p :: ps)) branches) =
              ⟨A, letcaseSem θ m n A
                (semSum (.meas m n)
                  ((p :: ps).map fun q => (q.1, (denote θ q.2).proj (.meas m n))))
                branches⟩ := by
            apply denote_letcase_of_meas
            · rw [hsumden]
            · exact hbranch
          rw [hleft]
          have hlin : ∀ ys : List (ℝ × Term),
              (∀ q ∈ ys, (denote θ q.2).ty = .meas m n) →
              letcaseSem θ m n A
                  (semSum (.meas m n)
                    (ys.map fun q => (q.1, (denote θ q.2).proj (.meas m n))))
                  branches =
                semSum A (ys.map fun q =>
                  (q.1, letcaseSem θ m n A
                    ((denote θ q.2).proj (.meas m n)) branches)) := by
            intro ys
            induction ys with
            | nil =>
                intro _
                simp [semSum, semZero, letcaseSem]
            | cons q qs ih =>
                intro hallq
                have hq := hallq q (by simp)
                simp [semSum, semAdd, semSmul]
                rw [letcaseSem_add, letcaseSem_smul, ih (fun s hs => hallq s (by simp [hs]))]
          have hallTy : ∀ q ∈ p :: ps, (denote θ q.2).ty = .meas m n := by
            intro q hq
            exact denote_typed hθ (hall q hq)
          rw [hlin (p :: ps) hallTy]
          have hred : ∀ q ∈ p :: ps,
              denote θ (.letcase m q.2 branches) =
                ⟨A, letcaseSem θ m n A ((denote θ q.2).proj (.meas m n)) branches⟩ := by
            intro q hq
            have hqTy := hallTy q hq
            exact denote_letcase_of_meas (denote_eq_mk hqTy) hbranch
          have hsameR : sameTy θ A ((p :: ps).map fun q => (q.1, .letcase m q.2 branches)) = true := by
            have hlist : ∀ ys : List (ℝ × Term),
                (∀ q ∈ ys, denote θ (.letcase m q.2 branches) = ⟨A, letcaseSem θ m n A ((denote θ q.2).proj (.meas m n)) branches⟩) →
                sameTy θ A (ys.map fun q => (q.1, .letcase m q.2 branches)) = true := by
              intro ys
              induction ys with
              | nil => intro _; simp [sameTy]
              | cons q qs ih =>
                  intro hallq
                  have hq := hallq q (by simp)
                  simp [sameTy, hq]
                  exact ih (fun s hs => hallq s (by simp [hs]))
            exact hlist (p :: ps) hred
          rw [denote_sum_of_same (by simp) hsameR]
          refine congrArg (Val.mk A) ?_
          have hmap : ∀ ys : List (ℝ × Term),
              (∀ q ∈ ys, denote θ (.letcase m q.2 branches) =
                ⟨A, letcaseSem θ m n A ((denote θ q.2).proj (.meas m n)) branches⟩) →
              (ys.map fun q => (q.1, .letcase m q.2 branches)).map
                  (fun s => (s.1, (denote θ s.2).proj A)) =
                ys.map fun q =>
                  (q.1, letcaseSem θ m n A ((denote θ q.2).proj (.meas m n)) branches) := by
            intro ys
            induction ys with
            | nil => intro _; rfl
            | cons q qs ih =>
                intro hallq
                have hq := hallq q (by simp)
                simp [hq]
                constructor
                · simp [Val.proj]
                · simpa using ih (fun s hs => hallq s (by simp [hs]))
          rw [hmap (p :: ps) hred]
  | qletDens n ρ body =>
      obtain ⟨Γ1, Γ2, hsplit, hsrc, hbody⟩ := typing_qlet_inv ht
      have hθ2 := Models.split_right hθ hsplit
      have hzeros : (List.replicate n (⟨.dens 1, (0 : Op 1)⟩ : Val)).length = n := by
        simp
      have hzty : ∀ v ∈ List.replicate n (⟨.dens 1, (0 : Op 1)⟩ : Val), v.ty = .dens 1 := by
        intro v hv
        simp at hv
        simp [hv]
      have hbodyTy := denote_typed (Models.consN hθ2 hzeros hzty) hbody
      simp [denote, Val.asDens]
      have hred := combinedDecomposition_ne_nil n ρ
      rw [hbodyTy]
      let reduct := (combinedDecomposition n ρ).map fun p =>
        (p.1, Term.subst (Term.substMany (p.2.map fun σ => .dens 1 σ)) body)
      have hsummand : ∀ p ∈ combinedDecomposition n ρ,
          denote θ (Term.subst (Term.substMany (p.2.map fun σ => .dens 1 σ)) body) =
            ⟨A, (denote (θ.consList (p.2.map fun σ => ⟨.dens 1, σ⟩)) body).proj A⟩ := by
        intro p hp
        have hlen := combinedDecomposition_factors_length hp
        rw [denote_substMany]
        have hmap : ((p.2.map fun σ => Term.dens 1 σ).map (denote θ)) =
            p.2.map fun σ => (⟨.dens 1, σ⟩ : Val) := by
          induction p.2 with
          | nil => rfl
          | cons σ σs ih => simp [denote, ih]
        rw [hmap]
        have hmodel : Models (θ.consList (p.2.map fun σ => ⟨.dens 1, σ⟩))
            (Ctx.consN n (some (.dens 1)) Γ2) := by
          refine Models.consN hθ2 ?_ ?_
          · simp [hlen]
          · intro v hv
            obtain ⟨σ, _, rfl⟩ := List.mem_map.mp hv
            rfl
        exact denote_eq_mk (denote_typed hmodel hbody)
      have hsame : sameTy θ A reduct = true := by
        have hlist : ∀ ps : List (ℝ × List (Op 1)),
            (∀ p ∈ ps, denote θ (Term.subst (Term.substMany (p.2.map fun σ => .dens 1 σ)) body) =
              ⟨A, (denote (θ.consList (p.2.map fun σ => ⟨.dens 1, σ⟩)) body).proj A⟩) →
            sameTy θ A (ps.map fun p =>
              (p.1, Term.subst (Term.substMany (p.2.map fun σ => .dens 1 σ)) body)) = true := by
          intro ps
          induction ps with
          | nil => intro _; simp [sameTy]
          | cons p ps ih =>
              intro hallp
              have hp := hallp p (by simp)
              simp [sameTy, hp]
              exact ih (fun s hs => hallp s (by simp [hs]))
        exact hlist _ hsummand
      change _ = denote θ (.sum reduct)
      rw [denote_sum_of_same (by simpa [reduct] using hred) hsame]
      refine congrArg (Val.mk A) ?_
      simp [qletSem, semSum_eq_sum, reduct, castOp]
      apply congrArg List.sum
      apply List.map_congr_left
      intro p hp
      have hs := hsummand p hp
      have hty : (denote θ (Term.subst (Term.substMany (p.2.map fun σ => .dens 1 σ)) body)).ty = A := by
        rw [hs]
      have hbody' := denote_typed
        (θ := θ.consList (p.2.map fun σ => ⟨.dens 1, σ⟩))
        (by
          refine Models.consN hθ2 ?_ ?_
          · simp [combinedDecomposition_factors_length hp]
          · intro v hv
            obtain ⟨σ, _, rfl⟩ := List.mem_map.mp hv
            rfl)
        hbody
      simp
      have hp := congrArg (fun v => p.1 • Val.proj A v) hs
      simpa [Val.proj, hbody', hty] using hp.symm
  | appL hs ih =>
      obtain ⟨Γ1, Γ2, _, hsplit, hfn, _⟩ := typing_app_inv ht
      have := ih (Models.split_left hθ hsplit) hfn
      simp [denote, this]
  | appR hs ih =>
      obtain ⟨Γ1, Γ2, _, hsplit, _, harg⟩ := typing_app_inv ht
      have := ih (Models.split_right hθ hsplit) harg
      simp [denote, this]
  | unitary hs ih =>
      obtain ⟨_, _, _, _, hsub⟩ := typing_unitary_inv ht
      have := ih hθ hsub
      simp [denote, this]
  | meas hs ih =>
      obtain ⟨_, _, _, hsub⟩ := typing_meas_inv ht
      have := ih hθ hsub
      simp [denote, this]
  | tensorL hs ih =>
      obtain ⟨Γ1, Γ2, _, _, _, hsplit, hleft, _⟩ := typing_tensor_inv ht
      have := ih (Models.split_left hθ hsplit) hleft
      simp [denote, this]
  | tensorR hs ih =>
      obtain ⟨Γ1, Γ2, _, _, _, hsplit, _, hright⟩ := typing_tensor_inv ht
      have := ih (Models.split_right hθ hsplit) hright
      simp [denote, this]
  | sumAt pref p suff hs ih =>
      rename_i t0 t1
      obtain ⟨_, _, hall⟩ := typing_sum_inv ht
      have hstep := ih hθ (hall (p, t0) (by simp [List.mem_append]))
      simp [denote]
      exact denoteSum_eq_of_map _ _ (by simp [List.map_append, hstep])
  | letcaseScrut hs ih =>
      obtain ⟨_, _, _, hscr⟩ := typing_letcase_inv ht
      have := ih hθ hscr
      simp [denote, this]
  | qletSrc hs ih =>
      obtain ⟨Γ1, Γ2, hsplit, hsrc, _⟩ := typing_qlet_inv ht
      have := ih (Models.split_left hθ hsplit) hsrc
      simp [denote, this]

lemma basisProj_orthogonal {m : Nat} {i j : Qubit m} (hij : i ≠ j) :
    basisProj m i * basisProj m j = 0 := by
  ext a b
  simp [basisProj, Matrix.mul_apply, Matrix.diagonal]
  by_cases ha : a = i <;> by_cases hb : b = j <;> simp [ha, hb, hij]

lemma kronOp_mul {n m : Nat} (A C : Op n) (B D : Op m) :
    kronOp (A * C) (B * D) = kronOp A B * kronOp C D := by
  unfold kronOp
  rw [← reindex_mul, ← mul_kronecker_mul]

lemma padRight_mul {m n : Nat} (h : m ≤ n) (U V : Op m) :
    padRight h (U * V) = padRight h U * padRight h V := by
  simp [padRight, idOp]
  rw [← castOp_mul, ← kronOp_mul, mul_one]

lemma pad_basis_orthogonal {m n : Nat} (h : m ≤ n) {i j : Qubit m} (hij : i ≠ j) :
    padRight h (basisProj m i) * padRight h (basisProj m j) = 0 := by
  rw [← padRight_mul, basisProj_orthogonal hij]
  have hz : padRight h (0 : Op m) = 0 := by
    ext a b
    simp [padRight]
    rw [castOp_apply]
    simp [kronOp, reindex]
  simp [hz]

lemma sandwich_measure {m n : Nat} (h : m ≤ n) (j : Qubit m) (ρ : Op n) :
    let π := padRight h (basisProj m j)
    π * measureOp h ρ * π = π * ρ * π := by
  intro π
  have hH : π.conjTranspose = π := (pad_basisProj_hermitian_idem h j).1.eq
  have hI : π * π = π := (pad_basisProj_hermitian_idem h j).2
  unfold measureOp
  rw [Matrix.mul_sum, Matrix.sum_mul]
  have hterm : ∀ i : Qubit m,
      π * (padRight h (basisProj m i) * ρ * (padRight h (basisProj m i)).conjTranspose) * π =
        if i = j then π * ρ * π else 0 := by
    intro i
    have hHi : (padRight h (basisProj m i)).conjTranspose = padRight h (basisProj m i) :=
      (pad_basisProj_hermitian_idem h i).1.eq
    rw [hHi]
    by_cases hij : i = j
    · subst hij
      simp
      calc
        π * (padRight h (basisProj m i) * ρ * padRight h (basisProj m i)) * π
            = (π * π) * ρ * (π * π) := by
              simp [π, Matrix.mul_assoc]
        _ = π * ρ * π := by rw [hI]
    · have hleft : π * padRight h (basisProj m i) = 0 :=
        pad_basis_orthogonal h (Ne.symm hij)
      have hright : padRight h (basisProj m i) * π = 0 :=
        pad_basis_orthogonal h hij
      simp [hij, ← Matrix.mul_assoc, hleft]
  simp_rw [hterm]
  simp

lemma trace_idem_sandwich {n : Nat} {π M : Op n} (hI : π * π = π) :
    (π * M).trace = (π * M * π).trace := by
  calc
    (π * M).trace = (π * π * M).trace := by rw [hI]
    _ = (π * (π * M)).trace := by rw [Matrix.mul_assoc]
    _ = ((π * M) * π).trace := by rw [Matrix.trace_mul_comm]
    _ = (π * M * π).trace := by rw [Matrix.mul_assoc]

lemma born_measure {m n : Nat} (h : m ≤ n) (j : Qubit m) (ρ : Op n) :
    bornProb (padRight h (basisProj m j)) (measureOp h ρ) =
      bornProb (padRight h (basisProj m j)) ρ := by
  have hH := (pad_basisProj_hermitian_idem h j).1.eq
  have hI := (pad_basisProj_hermitian_idem h j).2
  have hs := sandwich_measure h j ρ
  simp [bornProb, hH, hI]
  have htr : ((padRight h (basisProj m j) * measureOp h ρ).trace) =
      ((padRight h (basisProj m j) * ρ).trace) := by
    rw [trace_idem_sandwich hI, trace_idem_sandwich hI, sandwich_measure]
  exact congrArg Complex.re htr

lemma post_measure {m n : Nat} (h : m ≤ n) (j : Qubit m) (ρ : Op n) :
    postMeas (padRight h (basisProj m j)) (measureOp h ρ) =
      postMeas (padRight h (basisProj m j)) ρ := by
  have hH := (pad_basisProj_hermitian_idem h j).1.eq
  simp [postMeas, born_measure, hH, sandwich_measure]

/-- On a single measurement, the repaired `letcase^∘` clause agrees with the
original clause when both branch types are the same ground type. -/
theorem single_measurement_agrees {θ : LambdaRhoCirc.Env} {θR : Env}
    {m n k : Nat} (h : m ≤ n) (ρ : Op n) (branches : List Term)
    (horig : LambdaRhoCirc.branchTy θ n branches = .dens k)
    (hrep : branchTy θR n branches = .dens k)
    (hbranch : ∀ ρi : Op n, ∀ b ∈ branches,
      (LambdaRhoCirc.denote (θ.cons ⟨.dens n, ρi⟩) b).ty = .dens k ∧
      (denote (θR.cons ⟨.dens n, ρi⟩) b).ty = .dens k ∧
      (LambdaRhoCirc.denote (θ.cons ⟨.dens n, ρi⟩) b).proj (.dens k) =
        (denote (θR.cons ⟨.dens n, ρi⟩) b).proj (.dens k)) :
    (LambdaRhoCirc.denote θ (.letcase m (.meas m (.dens n ρ)) branches)).proj (.dens k) =
      (denote θR (.letcase m (.meas m (.dens n ρ)) branches)).proj (.dens k) := by
  have hvals : ∀ (bs : List Term) (i : Nat),
      (∀ b ∈ bs, b ∈ branches) →
      LambdaRhoCirc.letcaseBranchVals θ m n (.dens k) (measureOp h ρ) i bs =
        letcaseBranchVals θR m n (.dens k) ρ i bs := by
    intro bs
    induction bs with
    | nil => intro _ _; rfl
    | cons b bs ih =>
        intro i hmem
        have hb := hbranch (postMeas (padProj m n ⟨i % 2 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)
          (measureOp h ρ)) b (hmem b (by simp))
        have hidx : (i % 2 ^ m) < 2 ^ m := Nat.mod_lt _ (Nat.pow_pos (by decide))
        let j : Qubit m := ⟨i % 2 ^ m, hidx⟩
        have hpad : padProj m n j = padRight h (basisProj m j) := padProj_of_le h j
        simp [LambdaRhoCirc.letcaseBranchVals, letcaseBranchVals]
        rw [hpad, born_measure, post_measure]
        constructor
        · have hbρ := hbranch (postMeas (padRight h (basisProj m j)) ρ) b (hmem b (by simp))
          simpa [post_measure, hpad] using hbρ.2.2
        · exact ih (i + 1) (fun b' hb' => hmem b' (by simp [hb']))
  have hmeas : LambdaRhoCirc.denote θ (.meas m (.dens n ρ)) =
      ⟨.meas m n, measureOp h ρ⟩ := by
    simp [LambdaRhoCirc.denote, LambdaRhoCirc.Val.asDens, h]
  have hmeasR := denote_meas_dens (θ := θR) h ρ
  simp [LambdaRhoCirc.denote, denote, LambdaRhoCirc.Val.asDens, Val.asDens, h]
  rw [horig, hrep]
  have hsum := hvals branches 0 (fun b hb => hb)
  rw [hsum]
  simp [LambdaRhoCirc.Val.proj, Val.proj]
  have hfold : ∀ xs : List (ℝ × Op k),
      LambdaRhoCirc.semSum (.dens k) xs = semSum (.dens k) xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons p ps ih =>
        simp [LambdaRhoCirc.semSum, semSum, LambdaRhoCirc.semAdd, semAdd,
          LambdaRhoCirc.semSmul, semSmul, ih]
  rw [hfold]

/-- The PR #9 counterexample is sound for the repaired semantics. -/
theorem counterexample_sound :
    denote Env.empty SoundnessCE.soundnessLeft =
      denote Env.empty SoundnessCE.soundnessRight :=
  soundness models_empty SoundnessCE.typing_soundnessLeft
    SoundnessCE.soundnessLeft_step

end LambdaRhoCirc.Repaired
