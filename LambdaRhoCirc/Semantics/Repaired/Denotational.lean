module

public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Data.Finsupp.Single
public import LambdaRhoCirc.Semantics.Denotational
public import Mathlib.Analysis.Matrix.Order

/-!
# Repaired denotational semantics

The original interpretation of `(m, n)` is a matrix, the sum of the
conjugated projectors. A signed combination can then have Born weight zero
while a projector sandwich is nonzero, and `letcaseSum` does not preserve
that denotation.

The repaired interpretation of `(m, n)` is the free real vector space on
`n`-qubit matrices, `Op n →₀ ℝ`. A measurement `π^m t` (`meas`) stores the input matrix denoted by `t` with weight one. `letcase^∘` computes Born weights and post-measurement states separately for each stored matrix and evaluates the branches on those states. It then combines the branch results, weighted by the coefficients of the stored matrices. Every other
clause is the clause of Section 4. Addition and scaling are the
`Module ℝ` operations of each domain.
-/

@[expose] public section

open Matrix
open scoped Kronecker Classical

namespace LambdaRhoCirc.Repaired

/-- Semantic domains of the repaired interpretation. A measurement type is
a formal real combination of matrices. -/
@[reducible] def Sem : Ty → Type
  | .lolli A B => Sem A → Sem B
  | .dens n => Op n
  | .meas _ n => Op n →₀ ℝ

/-- Each repaired domain is an additive commutative group. -/
noncomputable instance instAddCommGroupSem : (A : Ty) → AddCommGroup (Sem A)
  | .lolli _ B =>
      let _ := instAddCommGroupSem B
      inferInstance
  | .dens n => inferInstanceAs (AddCommGroup (Op n))
  | .meas _ n => inferInstanceAs (AddCommGroup (Op n →₀ ℝ))

/-- Each repaired domain is a real vector space. -/
noncomputable instance instModuleRealSem : (A : Ty) → Module ℝ (Sem A)
  | .lolli _ B =>
      let _ := instAddCommGroupSem B
      let _ := instModuleRealSem B
      inferInstance
  | .dens n => LambdaRhoCirc.instModuleRealOp n
  | .meas _ n => inferInstanceAs (Module ℝ (Op n →₀ ℝ))

/-- Zero, taken from the additive group. -/
noncomputable def semZero (A : Ty) : Sem A := 0

/-- Addition, taken from the additive group. -/
noncomputable def semAdd (A : Ty) (x y : Sem A) : Sem A := x + y

/-- Real scaling, taken from the module structure. -/
noncomputable def semSmul (A : Ty) (c : ℝ) (x : Sem A) : Sem A := c • x

/-- Fold a real linear combination. -/
noncomputable def semSum (A : Ty) : List (ℝ × Sem A) → Sem A
  | [] => semZero A
  | p :: ps => semAdd A (semSmul A p.1 p.2) (semSum A ps)

/-- A semantic value, tagged by the type of its domain. -/
structure Val where
  /-- Type of the value. -/
  ty : Ty
  /-- Element of `Sem ty`. -/
  val : Sem ty

/-- Default value used for ill-typed terms. -/
noncomputable def defaultVal : Val :=
  ⟨.dens 0, (0 : Op 0)⟩

/-- Read a value at type `A`, or return zero if the tag differs. -/
noncomputable def Val.proj (A : Ty) (v : Val) : Sem A :=
  if h : v.ty = A then h ▸ v.val else semZero A

/-- Matrix carried by a density-matrix value. -/
def Val.asDens : Val → Option ((n : Nat) × Op n)
  | ⟨.dens n, ρ⟩ => some ⟨n, ρ⟩
  | ⟨.meas _ _, _⟩ => none
  | ⟨.lolli _ _, _⟩ => none

/-- Apply a function value. The argument must carry the annotated domain. -/
noncomputable def Val.apply (f a : Val) : Val :=
  match f with
  | ⟨.lolli A B, fn⟩ =>
      if a.ty = A then ⟨B, fn (a.proj A)⟩ else defaultVal
  | ⟨.dens _, _⟩ => defaultVal
  | ⟨.meas _ _, _⟩ => defaultVal

/-- Total environment. -/
def Env := Nat → Val

/-- The empty environment. -/
noncomputable def Env.empty : Env :=
  fun _ => defaultVal

/-- Extend an environment by one innermost value. -/
def Env.cons (v : Val) (θ : Env) : Env :=
  fun i => Nat.casesOn i v θ

/-- Extend an environment by a list of innermost values. -/
def Env.consList (vs : List Val) (θ : Env) : Env :=
  fun i => if h : i < vs.length then vs[i] else θ (i - vs.length)

@[simp] lemma Env.cons_zero (v : Val) (θ : Env) : θ.cons v 0 = v :=
  rfl

@[simp] lemma Env.cons_succ (v : Val) (θ : Env) (i : Nat) :
    θ.cons v (i + 1) = θ i :=
  rfl

lemma Env.consList_lt {vs : List Val} {θ : Env} {i : Nat} (h : i < vs.length) :
    θ.consList vs i = vs[i] := by
  simp [Env.consList, h]

lemma Env.consList_ge {vs : List Val} {θ : Env} {i : Nat} (h : vs.length ≤ i) :
    θ.consList vs i = θ (i - vs.length) := by
  simp [Env.consList, Nat.not_lt.mpr h]

/-- Weighted combination of the body denotations of a `let`. -/
noncomputable def qletSem (A : Ty) (n : Nat) (ρ : Op n)
    (vals : List (Op 1) → Sem A) : Sem A :=
  semSum A ((combinedDecomposition n ρ).map fun p => (p.1, vals p.2))

mutual
  /-- Born-weighted denotations of the branches on one matrix. -/
  noncomputable def letcaseBranchVals (θ : Env) (m n : Nat) (A : Ty) (ρ : Op n) :
      Nat → List Term → List (ℝ × Sem A)
    | i, b :: bs =>
        let π := padProj m n ⟨i % (2 ^ m), Nat.mod_lt _ (Nat.pow_pos Nat.zero_lt_two)⟩
        let ρi := postMeas π ρ
        (bornProb π ρ, (denote (θ.cons ⟨.dens n, ρi⟩) b).proj A) ::
          letcaseBranchVals θ m n A ρ (i + 1) bs
    | _, [] => []

  /-- Type tag of the first branch, or `0` if the branch list is empty. -/
  noncomputable def branchTy (θ : Env) (n : Nat) (bs : List Term) : Ty :=
    List.casesOn bs (.dens 0) fun b _ => (denote (θ.cons ⟨.dens n, (0 : Op n)⟩) b).ty

  /-- Denotation of a term under the repaired semantics. -/
  noncomputable def denote (θ : Env) : Term → Val
    | .dens n ρ => ⟨.dens n, ρ⟩
    | .var i => θ i
    | .lam A B body =>
        ⟨.lolli A B, fun x => (denote (θ.cons ⟨A, x⟩) body).proj B⟩
    | .app fn arg => (denote θ fn).apply (denote θ arg)
    | .unitary m U t =>
        match (denote θ t).asDens with
        | none => defaultVal
        | some ⟨n, ρ⟩ =>
            if h : m ≤ n then ⟨.dens n, evolve (padRight h U) ρ⟩ else defaultVal
    | .meas m t =>
        match (denote θ t).asDens with
        | none => defaultVal
        | some ⟨n, ρ⟩ =>
            if m ≤ n then ⟨.meas m n, Finsupp.single ρ (1 : ℝ)⟩ else defaultVal
    | .tensor t r =>
        match (denote θ t).asDens, (denote θ r).asDens with
        | none, _ => defaultVal
        | some _, none => defaultVal
        | some ⟨n, ρ⟩, some ⟨k, σ⟩ => ⟨.dens (n + k), kronOp ρ σ⟩
    | .sum xs => denoteSum θ xs
    | .letcase m scrut branches =>
        match denote θ scrut with
        | ⟨.dens _, _⟩ => defaultVal
        | ⟨.meas m' n, μ⟩ =>
            if m' = m then
              let A := branchTy θ n branches
              ⟨A, μ.sum fun ρ w =>
                w • semSum A (letcaseBranchVals θ m n A ρ 0 branches)⟩
            else defaultVal
        | ⟨.lolli _ _, _⟩ => defaultVal
    | .qlet n src body =>
        match (denote θ src).asDens with
        | none => defaultVal
        | some ⟨n', ρ⟩ =>
            if h : n' = n then
              let ρn := castOp h ρ
              let zeros := List.replicate n (⟨.dens 1, (0 : Op 1)⟩ : Val)
              let A := (denote (θ.consList zeros) body).ty
              ⟨A, qletSem A n ρn fun fs =>
                (denote (θ.consList (fs.map fun σ => ⟨.dens 1, σ⟩)) body).proj A⟩
            else defaultVal

  /-- Denotation of a linear combination. -/
  noncomputable def denoteSum (θ : Env) : List (ℝ × Term) → Val
    | (c, t) :: ps =>
        let A := (denote θ t).ty
        if sameTy θ A ps then
          ⟨A, semSum A ((c, (denote θ t).proj A) :: summandSem θ A ps)⟩
        else defaultVal
    | [] => defaultVal

  /-- Every summand denotes a value of type `A`. -/
  noncomputable def sameTy (θ : Env) (A : Ty) : List (ℝ × Term) → Bool
    | (_, t) :: ps => (denote θ t).ty = A && sameTy θ A ps
    | [] => true

  /-- Project each summand onto `Sem A`. -/
  noncomputable def summandSem (θ : Env) (A : Ty) :
      List (ℝ × Term) → List (ℝ × Sem A)
    | (c, t) :: ps => (c, (denote θ t).proj A) :: summandSem θ A ps
    | [] => []
end

/-- The Section 4 `letcase^∘` clause on one matrix. -/
noncomputable def clause (θ : Env) (m n : Nat) (A : Ty) (ρ : Op n)
    (branches : List Term) : Sem A :=
  semSum A (letcaseBranchVals θ m n A ρ 0 branches)

/-- Apply the clause separately to every stored matrix of a measurement combination,
then combine the results with the coefficients of the stored matrices. -/
noncomputable def letcaseSem (θ : Env) (m n : Nat) (A : Ty) (μ : Op n →₀ ℝ)
    (branches : List Term) : Sem A :=
  μ.sum fun ρ w => w • clause θ m n A ρ branches

end LambdaRhoCirc.Repaired
