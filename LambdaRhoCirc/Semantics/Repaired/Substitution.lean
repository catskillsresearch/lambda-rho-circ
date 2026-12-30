module

public import LambdaRhoCirc.Quantum.PauliProp
public import LambdaRhoCirc.Semantics.Repaired.Denotational

/-!
# Semantic substitution for the repaired semantics

Appendix C.5 of arXiv:2608.29380. The paper states the lemma for a single
capture-avoiding substitution. With de Bruijn indices the same argument is
the parallel substitution lemma: denotation after substitution is
denotation in the environment of substituted values. The beta instance and
the simultaneous substitution `substMany` used by the `let` rule are
corollaries.

`Term` is a nested inductive type, so the proofs recurse on constructor
size. Binders use the renaming lemma, because lifting a substitution
renames the substituted terms.
-/

@[expose] public section

namespace LambdaRhoCirc.Repaired

/-- Composition of an environment with a renaming. -/
def Env.rename (θ : Env) (ρ : Nat → Nat) : Env :=
  fun i => θ (ρ i)

/-- Environment of the denotations of a substitution. -/
noncomputable def Env.subst (θ : Env) (σ : Nat → Term) : Env :=
  fun i => denote θ (σ i)

lemma Env.rename_liftRen (θ : Env) (ρ : Nat → Nat) (v : Val) :
    (θ.cons v).rename (Term.liftRen ρ) = (θ.rename ρ).cons v := by
  funext i
  cases i <;> rfl

lemma Term.liftRenN_of_lt : ∀ {n i : Nat} {ρ : Nat → Nat}, i < n →
    Term.liftRenN n ρ i = i
  | 0, _, _, h => (Nat.not_lt_zero _ h).elim
  | n + 1, 0, _, _ => rfl
  | n + 1, i + 1, ρ, h => by
      simp [Term.liftRenN, Term.liftRen, liftRenN_of_lt (Nat.lt_of_succ_lt_succ h)]

lemma Term.liftRenN_of_ge : ∀ {n i : Nat} {ρ : Nat → Nat}, n ≤ i →
    Term.liftRenN n ρ i = ρ (i - n) + n
  | 0, i, ρ, _ => by simp [Term.liftRenN]
  | n + 1, 0, _, h => (Nat.not_succ_le_zero n h).elim
  | n + 1, i + 1, ρ, h => by
      have hi : n ≤ i := Nat.le_of_succ_le_succ h
      simp [Term.liftRenN, Term.liftRen, liftRenN_of_ge hi, Nat.succ_sub_succ,
        Nat.add_assoc]

lemma Env.rename_liftRenN (n : Nat) (θ : Env) (ρ : Nat → Nat) (vs : List Val)
    (hlen : vs.length = n) :
    (θ.consList vs).rename (Term.liftRenN n ρ) = (θ.rename ρ).consList vs := by
  funext i
  by_cases hi : i < n
  · have hvs : i < vs.length := hlen ▸ hi
    simp [Env.rename, Term.liftRenN_of_lt hi, Env.consList_lt hvs]
  · have hge : n ≤ i := Nat.le_of_not_lt hi
    have hvs : ¬ i < vs.length := by simp [hlen, hi]
    have hshift : ¬ ρ (i - n) + n < vs.length := by
      intro hlt
      simp [hlen] at hlt
    change (if h : Term.liftRenN n ρ i < vs.length then vs[Term.liftRenN n ρ i]
        else θ (Term.liftRenN n ρ i - vs.length)) =
      (if h : i < vs.length then vs[i] else θ (ρ (i - vs.length)))
    rw [Term.liftRenN_of_ge hge, dite_eq_right hshift, dite_eq_right hvs, hlen]
    simp

lemma qletSem_congr {A : Ty} {n : Nat} {ρ : Op n}
    {vals vals' : List (Op 1) → Sem A}
    (h : ∀ fs, fs.length = n → vals fs = vals' fs) :
    qletSem A n ρ vals = qletSem A n ρ vals' := by
  unfold qletSem
  congr 1
  apply List.map_congr_left
  intro p hp
  simp [h p.2 (combinedDecomposition_factors_length hp)]

/-- Size-bounded renaming lemma, used to recurse through nested lists. -/
lemma denote_rename_le : ∀ k : Nat, ∀ (ρ : Nat → Nat) (θ : Env) (t : Term),
    Term.size t ≤ k →
      denote θ (Term.rename ρ t) = denote (θ.rename ρ) t := by
  intro k
  induction k with
  | zero =>
      intro ρ θ t ht
      have := Term.size_pos t
      omega
  | succ k ih =>
      intro ρ θ t ht
      cases t with
      | var i =>
          rfl
      | lam A B body =>
          have hbody : Term.size body ≤ k := by
            simp [Term.size] at ht; omega
          simp [Term.rename, denote]
          funext x
          rw [ih (Term.liftRen ρ) (θ.cons ⟨A, x⟩) body hbody, Env.rename_liftRen]
      | app fn arg =>
          have hfn : Term.size fn ≤ k := by simp [Term.size] at ht; omega
          have harg : Term.size arg ≤ k := by simp [Term.size] at ht; omega
          simp [Term.rename, denote, ih ρ θ fn hfn, ih ρ θ arg harg]
      | dens n ρm =>
          rfl
      | unitary m U t =>
          have ht' : Term.size t ≤ k := by simp [Term.size] at ht; omega
          simp [Term.rename, denote, ih ρ θ t ht']
      | meas m t =>
          have ht' : Term.size t ≤ k := by simp [Term.size] at ht; omega
          simp [Term.rename, denote, ih ρ θ t ht']
      | tensor t r =>
          have ht' : Term.size t ≤ k := by simp [Term.size] at ht; omega
          have hr : Term.size r ≤ k := by simp [Term.size] at ht; omega
          simp [Term.rename, denote, ih ρ θ t ht', ih ρ θ r hr]
      | sum xs =>
          have hxs : Term.sizeSum xs ≤ k := by simp [Term.size] at ht; omega
          simp [Term.rename, denote]
          have hsumEq :
              ∀ (θ : Env) (ρ : Nat → Nat) (ys : List (ℝ × Term)),
                Term.sizeSum ys ≤ k →
                  denoteSum θ (Term.renameSum ρ ys) =
                    denoteSum (θ.rename ρ) ys := by
            intro θ ρ ys
            induction ys generalizing θ ρ with
            | nil =>
                intro _; rfl
            | cons p ps ihps =>
                intro hys
                have hp : Term.size p.2 ≤ k :=
                  Nat.le_trans (Term.size_le_sizeSum (by simp)) hys
                have hps : Term.sizeSum ps ≤ k := by
                  simp [Term.sizeSum] at hys; omega
                have hren := ih ρ θ p.2 hp
                rw [Term.renameSum, denoteSum, denoteSum, hren]
                have hmem : ∀ q ∈ ps, Term.size q.2 ≤ k := by
                  intro q hq
                  exact Nat.le_trans (Term.size_le_sizeSum hq) hps
                have hsame :
                    ∀ (qs : List (ℝ × Term)), (∀ q ∈ qs, Term.size q.2 ≤ k) →
                      ∀ θ ρ A,
                        sameTy θ A (Term.renameSum ρ qs) =
                          sameTy (θ.rename ρ) A qs := by
                  intro qs
                  induction qs with
                  | nil =>
                      intro _ θ ρ A; rfl
                  | cons q rest ihqs =>
                      intro hmem' θ ρ A
                      have hq : Term.size q.2 ≤ k := hmem' q (by simp)
                      have hrest : ∀ r ∈ rest, Term.size r.2 ≤ k :=
                        fun r hr => hmem' r (by simp [hr])
                      simp [Term.renameSum, sameTy, ih ρ θ q.2 hq,
                        ihqs hrest θ ρ A]
                have hsum :
                    ∀ (qs : List (ℝ × Term)), (∀ q ∈ qs, Term.size q.2 ≤ k) →
                      ∀ θ ρ A,
                        summandSem θ A (Term.renameSum ρ qs) =
                          summandSem (θ.rename ρ) A qs := by
                  intro qs
                  induction qs with
                  | nil =>
                      intro _ θ ρ A; rfl
                  | cons q rest ihqs =>
                      intro hmem' θ ρ A
                      have hq : Term.size q.2 ≤ k := hmem' q (by simp)
                      have hrest : ∀ r ∈ rest, Term.size r.2 ≤ k :=
                        fun r hr => hmem' r (by simp [hr])
                      simp [Term.renameSum, summandSem, ih ρ θ q.2 hq,
                        ihqs hrest θ ρ A]
                simp [hsame ps hmem θ ρ, hsum ps hmem θ ρ]
          exact hsumEq θ ρ xs hxs
      | letcase m scrut branches =>
          have hscr : Term.size scrut ≤ k := by simp [Term.size] at ht; omega
          have hbr : Term.sizeList branches ≤ k := by simp [Term.size] at ht; omega
          simp [Term.rename, denote, ih ρ θ scrut hscr]
          cases hden : denote (θ.rename ρ) scrut with
          | mk ty val =>
              cases ty with
              | dens n => simp
              | lolli A B => simp
              | meas m' n =>
                  simp
                  by_cases hm : m' = m
                  · simp [hm]
                    have hty :
                        branchTy θ n (Term.renameList (Term.liftRen ρ) branches) =
                          branchTy (θ.rename ρ) n branches := by
                      cases branches with
                      | nil => rfl
                      | cons b bs =>
                          have hb : Term.size b ≤ k :=
                            Nat.le_trans (Term.size_le_sizeList (by simp)) hbr
                          simp [branchTy, Term.renameList,
                            ih (Term.liftRen ρ) (θ.cons ⟨.dens n, (0 : Op n)⟩) b hb,
                            Env.rename_liftRen]
                    rw [hty]
                    have hvals :
                        ∀ (bs : List Term), Term.sizeList bs ≤ k →
                          ∀ i θ ρ (σm : Op n),
                          letcaseBranchVals θ m n (branchTy (θ.rename ρ) n branches)
                              σm i (Term.renameList (Term.liftRen ρ) bs) =
                            letcaseBranchVals (θ.rename ρ) m n
                              (branchTy (θ.rename ρ) n branches) σm i bs := by
                      intro bs
                      induction bs with
                      | nil =>
                          intro _ i θ ρ σm; rfl
                      | cons b rest ihbs =>
                          intro hbs i θ ρ σm
                          have hb : Term.size b ≤ k :=
                            Nat.le_trans (Term.size_le_sizeList (by simp)) hbs
                          have hrest : Term.sizeList rest ≤ k := by
                            simp [Term.sizeList] at hbs; omega
                          simp [letcaseBranchVals, Term.renameList,
                            ih (Term.liftRen ρ)
                              (θ.cons ⟨.dens n,
                                postMeas
                                  (padProj m n
                                    ⟨i % 2 ^ m,
                                      Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)
                                  σm⟩) b hb,
                            Env.rename_liftRen]
                          exact ihbs hrest (i + 1) θ ρ σm
                    refine ⟨rfl, heq_of_eq ?_⟩
                    refine Finsupp.sum_congr ?_
                    intro σm _
                    rw [hvals branches hbr 0 θ ρ σm]
                  · simp [hm]
      | qlet n src body =>
          have hsrc : Term.size src ≤ k := by simp [Term.size] at ht; omega
          have hbody : Term.size body ≤ k := by simp [Term.size] at ht; omega
          simp [Term.rename, denote, ih ρ θ src hsrc]
          cases hden : (denote (θ.rename ρ) src).asDens with
          | none => simp
          | some p =>
              obtain ⟨n', ρm⟩ := p
              simp
              by_cases hn : n' = n
              · simp [hn]
                let zeros := List.replicate n (⟨.dens 1, (0 : Op 1)⟩ : Val)
                have hzeros : zeros.length = n := by simp [zeros]
                have hren :=
                  ih (Term.liftRenN n ρ) (θ.consList zeros) body hbody
                have hA :
                    (denote (θ.consList zeros)
                        (Term.rename (Term.liftRenN n ρ) body)).ty =
                      (denote ((θ.rename ρ).consList zeros) body).ty := by
                  rw [hren, Env.rename_liftRenN n θ ρ zeros hzeros]
                dsimp [zeros] at hA ⊢
                rw [hA]
                refine ⟨rfl, ?_⟩
                refine heq_of_eq ?_
                refine qletSem_congr ?_
                intro fs hlen
                have hmap :
                    (fs.map fun σ => (⟨.dens 1, σ⟩ : Val)).length = n := by
                  simp [hlen]
                rw [ih (Term.liftRenN n ρ)
                    (θ.consList (fs.map fun σ => ⟨.dens 1, σ⟩)) body hbody,
                  Env.rename_liftRenN n θ ρ _ hmap]
              · simp [hn]

/-- Renaming commutes with denotation. -/
lemma denote_rename (ρ : Nat → Nat) (θ : Env) (t : Term) :
    denote θ (Term.rename ρ t) = denote (θ.rename ρ) t :=
  denote_rename_le (Term.size t) ρ θ t (Nat.le_refl _)

lemma Env.subst_liftSubst (θ : Env) (σ : Nat → Term) (v : Val) :
    (θ.cons v).subst (Term.liftSubst σ) = (θ.subst σ).cons v := by
  funext i
  cases i with
  | zero =>
      rfl
  | succ i =>
      have hren : (θ.cons v).rename Nat.succ = θ := by
        funext j; rfl
      simp [Env.subst, Term.liftSubst, Term.lift, denote_rename, hren,
        Env.cons_succ]

/-- Lift a term under `n` binders. -/
def Term.liftN : Nat → Term → Term
  | 0, t => t
  | n + 1, t => Term.lift (Term.liftN n t)

lemma Term.liftSubstN_of_lt : ∀ {n i : Nat} {σ : Nat → Term}, i < n →
    Term.liftSubstN n σ i = Term.var i
  | 0, _, _, h => (Nat.not_lt_zero _ h).elim
  | n + 1, 0, _, _ => rfl
  | n + 1, i + 1, σ, h => by
      simp [Term.liftSubstN, Term.liftSubst, Term.lift,
        liftSubstN_of_lt (Nat.lt_of_succ_lt_succ h), Term.rename]

lemma Term.liftSubstN_of_ge : ∀ {n i : Nat} {σ : Nat → Term}, n ≤ i →
    Term.liftSubstN n σ i = Term.liftN n (σ (i - n))
  | 0, i, σ, _ => by simp [Term.liftSubstN, Term.liftN]
  | n + 1, 0, _, h => (Nat.not_succ_le_zero n h).elim
  | n + 1, i + 1, σ, h => by
      have hi : n ≤ i := Nat.le_of_succ_le_succ h
      simp [Term.liftSubstN, Term.liftSubst, Term.liftN, liftSubstN_of_ge hi,
        Nat.succ_sub_succ]

lemma Env.consList_lift (v : Val) (vs : List Val) (θ : Env) (i : Nat) :
    (θ.consList (v :: vs)) (i + 1) = θ.consList vs i := by
  simp [Env.consList]

lemma denote_liftN (n : Nat) (vs : List Val) (θ : Env) (t : Term)
    (hlen : vs.length = n) :
    denote (θ.consList vs) (Term.liftN n t) = denote θ t := by
  induction n generalizing vs θ with
  | zero =>
      cases vs with
      | nil =>
          have : θ.consList [] = θ := by
            funext i
            simp [Env.consList]
          simp [Term.liftN, this]
      | cons v vs =>
          simp at hlen
  | succ n ih =>
      cases vs with
      | nil =>
          simp at hlen
      | cons v vs =>
          have hlen' : vs.length = n := by simp at hlen; omega
          simp [Term.liftN, Term.lift, denote_rename]
          have hren :
              (θ.consList (v :: vs)).rename Nat.succ = θ.consList vs := by
            funext i
            simp [Env.rename, Env.consList]
          rw [hren]
          exact ih vs θ hlen'

lemma Env.subst_liftSubstN (n : Nat) (θ : Env) (σ : Nat → Term) (vs : List Val)
    (hlen : vs.length = n) :
    (θ.consList vs).subst (Term.liftSubstN n σ) = (θ.subst σ).consList vs := by
  funext i
  by_cases hi : i < n
  · have hvs : i < vs.length := hlen ▸ hi
    simp [Env.subst, Term.liftSubstN_of_lt hi, denote, Env.consList_lt hvs]
  · have hge : n ≤ i := Nat.le_of_not_lt hi
    have hvs : ¬ i < vs.length := by simp [hlen, hi]
    change denote (θ.consList vs) (Term.liftSubstN n σ i) =
      (if h : i < vs.length then vs[i] else (θ.subst σ) (i - vs.length))
    rw [Term.liftSubstN_of_ge hge, denote_liftN n vs θ (σ (i - n)) hlen,
      dite_eq_right hvs, hlen]
    rfl

lemma denote_subst_le : ∀ k : Nat, ∀ (σ : Nat → Term) (θ : Env) (t : Term),
    Term.size t ≤ k →
      denote θ (Term.subst σ t) = denote (θ.subst σ) t := by
  intro k
  induction k with
  | zero =>
      intro σ θ t ht
      have := Term.size_pos t
      omega
  | succ k ih =>
      intro σ θ t ht
      cases t with
      | var i =>
          rfl
      | lam A B body =>
          have hbody : Term.size body ≤ k := by
            simp [Term.size] at ht; omega
          simp [Term.subst, denote]
          funext x
          rw [ih (Term.liftSubst σ) (θ.cons ⟨A, x⟩) body hbody,
            Env.subst_liftSubst]
      | app fn arg =>
          have hfn : Term.size fn ≤ k := by simp [Term.size] at ht; omega
          have harg : Term.size arg ≤ k := by simp [Term.size] at ht; omega
          simp [Term.subst, denote, ih σ θ fn hfn, ih σ θ arg harg]
      | dens n ρm =>
          rfl
      | unitary m U t =>
          have ht' : Term.size t ≤ k := by simp [Term.size] at ht; omega
          simp [Term.subst, denote, ih σ θ t ht']
      | meas m t =>
          have ht' : Term.size t ≤ k := by simp [Term.size] at ht; omega
          simp [Term.subst, denote, ih σ θ t ht']
      | tensor t r =>
          have ht' : Term.size t ≤ k := by simp [Term.size] at ht; omega
          have hr : Term.size r ≤ k := by simp [Term.size] at ht; omega
          simp [Term.subst, denote, ih σ θ t ht', ih σ θ r hr]
      | sum xs =>
          have hxs : Term.sizeSum xs ≤ k := by simp [Term.size] at ht; omega
          simp [Term.subst, denote]
          have hsumEq :
              ∀ (θ : Env) (σ : Nat → Term) (ys : List (ℝ × Term)),
                Term.sizeSum ys ≤ k →
                  denoteSum θ (Term.substSum σ ys) =
                    denoteSum (θ.subst σ) ys := by
            intro θ σ ys
            induction ys generalizing θ σ with
            | nil =>
                intro _; rfl
            | cons p ps ihps =>
                intro hys
                have hp : Term.size p.2 ≤ k :=
                  Nat.le_trans (Term.size_le_sizeSum (by simp)) hys
                have hps : Term.sizeSum ps ≤ k := by
                  simp [Term.sizeSum] at hys; omega
                have hren := ih σ θ p.2 hp
                rw [Term.substSum, denoteSum, denoteSum, hren]
                have hmem : ∀ q ∈ ps, Term.size q.2 ≤ k := by
                  intro q hq
                  exact Nat.le_trans (Term.size_le_sizeSum hq) hps
                have hsame :
                    ∀ (qs : List (ℝ × Term)), (∀ q ∈ qs, Term.size q.2 ≤ k) →
                      ∀ θ σ A,
                        sameTy θ A (Term.substSum σ qs) =
                          sameTy (θ.subst σ) A qs := by
                  intro qs
                  induction qs with
                  | nil =>
                      intro _ θ σ A; rfl
                  | cons q rest ihqs =>
                      intro hmem' θ σ A
                      have hq : Term.size q.2 ≤ k := hmem' q (by simp)
                      have hrest : ∀ r ∈ rest, Term.size r.2 ≤ k :=
                        fun r hr => hmem' r (by simp [hr])
                      simp [Term.substSum, sameTy, ih σ θ q.2 hq,
                        ihqs hrest θ σ A]
                have hsum :
                    ∀ (qs : List (ℝ × Term)), (∀ q ∈ qs, Term.size q.2 ≤ k) →
                      ∀ θ σ A,
                        summandSem θ A (Term.substSum σ qs) =
                          summandSem (θ.subst σ) A qs := by
                  intro qs
                  induction qs with
                  | nil =>
                      intro _ θ σ A; rfl
                  | cons q rest ihqs =>
                      intro hmem' θ σ A
                      have hq : Term.size q.2 ≤ k := hmem' q (by simp)
                      have hrest : ∀ r ∈ rest, Term.size r.2 ≤ k :=
                        fun r hr => hmem' r (by simp [hr])
                      simp [Term.substSum, summandSem, ih σ θ q.2 hq,
                        ihqs hrest θ σ A]
                simp [hsame ps hmem θ σ, hsum ps hmem θ σ]
          exact hsumEq θ σ xs hxs
      | letcase m scrut branches =>
          have hscr : Term.size scrut ≤ k := by simp [Term.size] at ht; omega
          have hbr : Term.sizeList branches ≤ k := by simp [Term.size] at ht; omega
          simp [Term.subst, denote, ih σ θ scrut hscr]
          cases hden : denote (θ.subst σ) scrut with
          | mk ty val =>
              cases ty with
              | dens n => simp
              | lolli A B => simp
              | meas m' n =>
                  simp
                  by_cases hm : m' = m
                  · simp [hm]
                    have hty :
                        branchTy θ n (Term.substList (Term.liftSubst σ) branches) =
                          branchTy (θ.subst σ) n branches := by
                      cases branches with
                      | nil => rfl
                      | cons b bs =>
                          have hb : Term.size b ≤ k :=
                            Nat.le_trans (Term.size_le_sizeList (by simp)) hbr
                          simp [branchTy, Term.substList,
                            ih (Term.liftSubst σ)
                              (θ.cons ⟨.dens n, (0 : Op n)⟩) b hb,
                            Env.subst_liftSubst]
                    rw [hty]
                    have hvals :
                        ∀ (bs : List Term), Term.sizeList bs ≤ k →
                          ∀ i θ σ (ρm : Op n),
                          letcaseBranchVals θ m n (branchTy (θ.subst σ) n branches)
                              ρm i (Term.substList (Term.liftSubst σ) bs) =
                            letcaseBranchVals (θ.subst σ) m n
                              (branchTy (θ.subst σ) n branches) ρm i bs := by
                      intro bs
                      induction bs with
                      | nil =>
                          intro _ i θ σ ρm; rfl
                      | cons b rest ihbs =>
                          intro hbs i θ σ ρm
                          have hb : Term.size b ≤ k :=
                            Nat.le_trans (Term.size_le_sizeList (by simp)) hbs
                          have hrest : Term.sizeList rest ≤ k := by
                            simp [Term.sizeList] at hbs; omega
                          simp [letcaseBranchVals, Term.substList,
                            ih (Term.liftSubst σ)
                              (θ.cons ⟨.dens n,
                                postMeas
                                  (padProj m n
                                    ⟨i % 2 ^ m,
                                      Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)
                                  ρm⟩) b hb,
                            Env.subst_liftSubst]
                          exact ihbs hrest (i + 1) θ σ ρm
                    refine ⟨rfl, heq_of_eq ?_⟩
                    refine Finsupp.sum_congr ?_
                    intro ρm _
                    rw [hvals branches hbr 0 θ σ ρm]
                  · simp [hm]
      | qlet n src body =>
          have hsrc : Term.size src ≤ k := by simp [Term.size] at ht; omega
          have hbody : Term.size body ≤ k := by simp [Term.size] at ht; omega
          simp [Term.subst, denote, ih σ θ src hsrc]
          cases hden : (denote (θ.subst σ) src).asDens with
          | none => simp
          | some p =>
              obtain ⟨n', ρm⟩ := p
              simp
              by_cases hn : n' = n
              · simp [hn]
                let zeros := List.replicate n (⟨.dens 1, (0 : Op 1)⟩ : Val)
                have hzeros : zeros.length = n := by simp [zeros]
                have hren :=
                  ih (Term.liftSubstN n σ) (θ.consList zeros) body hbody
                have hA :
                    (denote (θ.consList zeros)
                        (Term.subst (Term.liftSubstN n σ) body)).ty =
                      (denote ((θ.subst σ).consList zeros) body).ty := by
                  rw [hren, Env.subst_liftSubstN n θ σ zeros hzeros]
                dsimp [zeros] at hA ⊢
                rw [hA]
                refine ⟨rfl, ?_⟩
                refine heq_of_eq ?_
                refine qletSem_congr ?_
                intro fs hlen
                have hmap :
                    (fs.map fun σm => (⟨.dens 1, σm⟩ : Val)).length = n := by
                  simp [hlen]
                rw [ih (Term.liftSubstN n σ)
                    (θ.consList (fs.map fun σm => ⟨.dens 1, σm⟩)) body hbody,
                  Env.subst_liftSubstN n θ σ _ hmap]
              · simp [hn]

/-- Parallel substitution commutes with denotation. -/
lemma denote_subst (σ : Nat → Term) (θ : Env) (t : Term) :
    denote θ (Term.subst σ t) = denote (θ.subst σ) t :=
  denote_subst_le (Term.size t) σ θ t (Nat.le_refl _)

lemma Env.subst_subst0 (θ : Env) (r : Term) :
    θ.subst (Term.subst0 r) = θ.cons (denote θ r) := by
  funext i
  cases i <;> rfl

/-- Semantic substitution for beta reduction.
`[(λ^{A ⊸ B}.t) r] = [t]` in the environment extended by `[r]`. -/
theorem denote_subst0 (θ : Env) (t r : Term) :
    denote θ (Term.subst (Term.subst0 r) t) =
      denote (θ.cons (denote θ r)) t := by
  rw [denote_subst, Env.subst_subst0]

lemma Env.subst_substMany (θ : Env) (rs : List Term) :
    θ.subst (Term.substMany rs) = θ.consList (rs.map (denote θ)) := by
  funext i
  by_cases hi : i < rs.length
  · have hmap : i < (rs.map (denote θ)).length := by simp [hi]
    simp [Env.subst, Term.substMany, hi, Env.consList_lt hmap]
  · have hge : rs.length ≤ i := Nat.le_of_not_lt hi
    have hmap : ¬ i < (rs.map (denote θ)).length := by simp [hi]
    simp [Env.subst, Term.substMany, hi, Env.consList, denote]

/-- Semantic substitution for the simultaneous substitution used by `let`. -/
theorem denote_substMany (θ : Env) (t : Term) (rs : List Term) :
    denote θ (Term.subst (Term.substMany rs) t) =
      denote (θ.consList (rs.map (denote θ))) t := by
  rw [denote_subst, Env.subst_substMany]

end LambdaRhoCirc.Repaired


