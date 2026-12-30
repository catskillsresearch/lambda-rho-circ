module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.RingHom
public import LambdaRhoCirc.Quantum.Pauli
public import Mathlib.Analysis.Matrix.Order
public import LambdaRhoCirc.Semantics.Substitution

/-!
# Denotational semantics

Section 4 of arXiv:2608.29380 interprets `n` and `(m, n)` as density
matrices and `A ⊸ B` as completely positive maps. Section 3.4 allows
negative coefficients, so a well-typed combination need not stay inside
those cones. Ground types are interpreted here as the full matrix space
`Op n`. A function type is interpreted as the set of all functions
`Sem A → Sem B`, with addition and real scaling defined pointwise. Those
operations are the Mathlib `Module ℝ` structure on each domain.

The paper's interpretation is relative to a typing judgement. An untyped
abstraction does not record its argument type, so a denotation that
inspects a typing derivation would have to choose one. Abstractions carry
their domain and codomain, and the denotation is the total function
`denote θ t`. It does not split contexts and it does not use
`Classical.choose`. Ill-typed terms receive a default value.

The environment is total: `Env := Nat → Val`, where a value is a type
together with an element of that type's domain. The clauses follow
Section 4. Measurement uses the sum of conjugated padded projectors.
`letcase^∘` uses the same `postMeas` as the rewrite rule, so a vanishing
Born weight fills the branch with the maximally mixed state; the
surrounding coefficient is then zero. `let` uses the combined
decomposition of Proposition 3.1.

A `letcase^∘` branch is interpreted as a function of the bound matrix.
When the branch discards that variable the function is constant, so
preservation of affine combinations of trace-one matrices remains
available for the later soundness argument.
-/

@[expose] public section

open Matrix
open scoped Kronecker

namespace LambdaRhoCirc

/-- Semantic domains. Ground types are raw operators. Function types are
plain functions. -/
@[reducible] def Sem : Ty → Type
  | .meas _ n => Op n
  | .dens n => Op n
  | .lolli A B => Sem A → Sem B

/-- Real scaling of a matrix, through the `ℂ`-module structure. -/
noncomputable instance instModuleRealOp (n : Nat) : Module ℝ (Op n) :=
  Module.compHom (Op n) (algebraMap ℝ ℂ)

/-- Each semantic domain is an additive commutative group. -/
noncomputable instance instAddCommGroupSem : (A : Ty) → AddCommGroup (Sem A)
  | .dens n => inferInstanceAs (AddCommGroup (Op n))
  | .meas _ n => inferInstanceAs (AddCommGroup (Op n))
  | .lolli _ B =>
      let _ := instAddCommGroupSem B
      inferInstance

/-- Each semantic domain is a real vector space. Function types use the
pointwise module structure. -/
noncomputable instance instModuleRealSem : (A : Ty) → Module ℝ (Sem A)
  | .dens n => instModuleRealOp n
  | .meas _ n => instModuleRealOp n
  | .lolli _ B =>
      let _ := instAddCommGroupSem B
      let _ := instModuleRealSem B
      inferInstance

/-- Zero of a semantic domain. -/
noncomputable def semZero : (A : Ty) → Sem A
  | .meas _ _ => 0
  | .dens _ => 0
  | .lolli _ B => fun _ => semZero B

/-- Addition of semantic values. -/
noncomputable def semAdd : (A : Ty) → Sem A → Sem A → Sem A
  | .dens _, ρ, σ => ρ + σ
  | .meas _ _, ρ, σ => ρ + σ
  | .lolli _ B, f, g => fun x => semAdd B (f x) (g x)

/-- Real scaling of a semantic value. -/
noncomputable def semSmul : (A : Ty) → ℝ → Sem A → Sem A
  | .dens _, c, ρ => c • ρ
  | .meas _ _, c, ρ => c • ρ
  | .lolli _ B, c, f => fun x => semSmul B c (f x)

/-- Fold a real linear combination in a semantic domain. -/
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

/-- Matrix carried by a ground or measurement value. -/
def Val.asOp : Val → Option ((n : Nat) × Op n)
  | ⟨.dens n, ρ⟩ => some ⟨n, ρ⟩
  | ⟨.meas _ n, ρ⟩ => some ⟨n, ρ⟩
  | ⟨.lolli _ _, _⟩ => none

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

/-- Total environment, independent of any typing context. -/
def Env := Nat → Val

/-- The empty environment. -/
noncomputable def Env.empty : Env :=
  fun _ => defaultVal

/-- Extend an environment by one innermost value. -/
def Env.cons (v : Val) (θ : Env) : Env :=
  fun i => Nat.casesOn i v θ

/-- Extend an environment by a list of innermost values. Index `0` receives
the head of the list. -/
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

/-- Padded computational-basis projector. When `m ≤ n` this is the
overline notation of the paper. -/
noncomputable def padProj (m n : Nat) (i : Fin (2 ^ m)) : Op n :=
  if h : m ≤ n then padRight h (basisProj m i) else 0

/-- Measurement as the sum of the conjugated padded projectors. -/
noncomputable def measureOp {m n : Nat} (h : m ≤ n) (ρ : Op n) : Op n :=
  ∑ i : Qubit m,
    let π := padRight h (basisProj m i)
    π * ρ * π.conjTranspose

/-- Weighted combination of the body denotations of a `let`. -/
noncomputable def qletSem (A : Ty) (n : Nat) (ρ : Op n)
    (vals : List (Op 1) → Sem A) : Sem A :=
  semSum A ((combinedDecomposition n ρ).map fun p => (p.1, vals p.2))

mutual
  /-- Type tag of the first branch, or `0` if the branch list is empty. -/
  noncomputable def branchTy (θ : Env) (n : Nat) (bs : List Term) : Ty :=
    List.casesOn bs (.dens 0) fun b _ => (denote (θ.cons ⟨.dens n, (0 : Op n)⟩) b).ty

  /-- Denotation of a term. The result is a total function of the term and
  the environment. -/
  noncomputable def denote (θ : Env) : Term → Val
    | .app fn arg => (denote θ fn).apply (denote θ arg)
    | .var i => θ i
    | .lam A B body =>
        ⟨.lolli A B, fun x => (denote (θ.cons ⟨A, x⟩) body).proj B⟩
    | .dens n ρ => ⟨.dens n, ρ⟩
    | .unitary m U t =>
        match (denote θ t).asDens with
        | some ⟨n, ρ⟩ =>
            if h : m ≤ n then ⟨.dens n, evolve (padRight h U) ρ⟩ else defaultVal
        | none => defaultVal
    | .meas m t =>
        match (denote θ t).asDens with
        | some ⟨n, ρ⟩ =>
            if h : m ≤ n then ⟨.meas m n, measureOp h ρ⟩ else defaultVal
        | none => defaultVal
    | .tensor t r =>
        match (denote θ t).asDens, (denote θ r).asDens with
        | some ⟨n, ρ⟩, some ⟨k, σ⟩ => ⟨.dens (n + k), kronOp ρ σ⟩
        | none, _ => defaultVal
        | some _, none => defaultVal
    | .sum xs => denoteSum θ xs
    | .letcase m scrut branches =>
        match denote θ scrut with
        | ⟨.meas m' n, ρ⟩ =>
            if m' = m then
              let A := branchTy θ n branches
              ⟨A, semSum A (letcaseBranchVals θ m n A ρ 0 branches)⟩
            else defaultVal
        | ⟨.dens _, _⟩ => defaultVal
        | ⟨.lolli _ _, _⟩ => defaultVal
    | .qlet n src body =>
        match (denote θ src).asDens with
        | some ⟨n', ρ⟩ =>
            if h : n' = n then
              let ρn := castOp h ρ
              let zeros := List.replicate n (⟨.dens 1, (0 : Op 1)⟩ : Val)
              let A := (denote (θ.consList zeros) body).ty
              ⟨A, qletSem A n ρn fun fs =>
                (denote (θ.consList (fs.map fun σ => ⟨.dens 1, σ⟩)) body).proj A⟩
            else defaultVal
        | none => defaultVal

  /-- Denotation of a linear combination. All summands must carry the same
  type tag. -/
  noncomputable def denoteSum (θ : Env) : List (ℝ × Term) → Val
    | [] => defaultVal
    | (c, t) :: ps =>
        let A := (denote θ t).ty
        if sameTy θ A ps then
          ⟨A, semSum A ((c, (denote θ t).proj A) :: summandSem θ A ps)⟩
        else defaultVal

  /-- Every summand denotes a value of type `A`. -/
  noncomputable def sameTy (θ : Env) (A : Ty) : List (ℝ × Term) → Bool
    | [] => true
    | (_, t) :: ps => (denote θ t).ty = A && sameTy θ A ps

  /-- Project each summand onto `Sem A`. -/
  noncomputable def summandSem (θ : Env) (A : Ty) :
      List (ℝ × Term) → List (ℝ × Sem A)
    | [] => []
    | (c, t) :: ps => (c, (denote θ t).proj A) :: summandSem θ A ps

  /-- Born-weighted denotations of the `letcase^∘` branches. Index `i` uses
  the `i`-th computational-basis projector. The post-measurement matrix is
  the one used by the rewrite rule. -/
  noncomputable def letcaseBranchVals (θ : Env) (m n : Nat) (A : Ty) (ρ : Op n) :
      Nat → List Term → List (ℝ × Sem A)
    | _, [] => []
    | i, b :: bs =>
        let π := padProj m n ⟨i % (2 ^ m), Nat.mod_lt _ (Nat.pow_pos Nat.zero_lt_two)⟩
        let ρi := postMeas π ρ
        (bornProb π ρ, (denote (θ.cons ⟨.dens n, ρi⟩) b).proj A) ::
          letcaseBranchVals θ m n A ρ (i + 1) bs
end

/-- The denotation of a `letcase^∘` branch as a function of the bound
matrix. A branch that discards its variable is constant in that matrix. -/
noncomputable def branchDenote (θ : Env) (n : Nat) (A : Ty) (branch : Term) :
    Op n → Sem A :=
  fun ρ => (denote (θ.cons ⟨.dens n, ρ⟩) branch).proj A

/-- Typed denotation: project the untyped value onto `Sem A`. -/
noncomputable def denoteTy (A : Ty) (θ : Env) (t : Term) : Sem A :=
  (denote θ t).proj A

end LambdaRhoCirc
