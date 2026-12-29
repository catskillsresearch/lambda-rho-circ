module

public import LambdaRhoCirc.Quantum.MatrixLemmas
public import LambdaRhoCirc.Quantum.PauliProp
public import LambdaRhoCirc.Semantics.SubstitutionLemma
public import LambdaRhoCirc.Semantics.Typing

/-!
# Denotational semantics

Section 4 of arXiv:2608.29380 interprets ground types by density matrices
and function types by completely positive maps. Negative coefficients take
combinations outside those cones, so every type is interpreted here by a
full matrix space.

The Hilbert dimension of a type is `dim n = dim (m, n) = 2^n` and
`dim (A ⊸ B) = dim A * dim B`. The product is the dimension of the Choi
space: a linear map from operators of size `dim A` to operators of size
`dim B` is a matrix on the tensor of the input and output spaces. A value
of type `A` is a `dim A × dim A` matrix. Sums of values are matrix sums.

A term in a finite context of length `k` denotes one matrix on the tensor
of the context spaces and the output space. An unused context variable
contributes the identity factor, the Choi form of the trace. Thus
`λx. ρ` denotes `σ ↦ tr(σ) ρ`, which is linear, and discarding a variable
is a partial trace.

`letcase^∘` is interpreted by `∑ i, F_i (π_i ρ π_i†)`, and `let` by
contracting the body with the source matrix. Both formulas are total.

The denotation is relational, `Denotes k Γ t A M`, so intermediate types
and splits are part of the derivation rather than chosen by
`Classical.choose`. The constructors currently cover variables, density
constants, abstraction, application, and sums. The matrix assembled for a
variable and for an application is a dimension-correct Choi contraction;
the slot-sensitive placement of the identity map, uniqueness, and the
semantic substitution lemma are not yet proved.
-/

@[expose] public section

open Matrix
open scoped Kronecker

namespace LambdaRhoCirc

/-- Tail of a functional context. -/
def Ctx.tail (Γ : Ctx) : Ctx := fun i => Γ (i + 1)

/-- Hilbert dimension of the matrix space interpreting a type. -/
def tyDim : Ty → Nat
  | .dens n => 2 ^ n
  | .meas _ n => 2 ^ n
  | .lolli A B => tyDim A * tyDim B

lemma tyDim_pos (A : Ty) : 0 < tyDim A := by
  induction A with
  | dens n => exact Nat.pow_pos (by decide : 0 < 2)
  | meas _ n => exact Nat.pow_pos (by decide : 0 < 2)
  | lolli A B ihA ihB => exact Nat.mul_pos ihA ihB

/-- Dimension of one context slot. An unused slot has dimension 1. -/
def slotDim : Option Ty → Nat
  | none => 1
  | some A => tyDim A

lemma slotDim_pos (a : Option Ty) : 0 < slotDim a := by
  cases a with
  | none => exact Nat.one_pos
  | some A => exact tyDim_pos A

/-- Dimension of the tensor of slots `0, …, k-1`. Slot `0` is the leftmost
factor. -/
def ctxDim (Γ : Ctx) : Nat → Nat
  | 0 => 1
  | k + 1 => slotDim (Γ 0) * ctxDim (Ctx.tail Γ) k

lemma ctxDim_pos (Γ : Ctx) (k : Nat) : 0 < ctxDim Γ k := by
  induction k generalizing Γ with
  | zero => exact Nat.one_pos
  | succ k ih => exact Nat.mul_pos (slotDim_pos _) (ih _)

/-- Matrices of a fixed dimension, used for every semantic value. -/
abbrev SqMat (d : Nat) := Matrix (Fin d) (Fin d) ℂ

lemma div_lt_mul {d e : Nat} (_he : 0 < e) (p : Fin (d * e)) : p.val / e < d :=
  Nat.div_lt_of_lt_mul (by simp [Nat.mul_comm, p.isLt])

/-- Kronecker product as a square matrix of dimension `d * e`. When `e = 0`
the matrix is empty. -/
noncomputable def kronMat {d e : Nat} (A : SqMat d) (B : SqMat e) : SqMat (d * e) :=
  if he : 0 < e then
    fun p q =>
      A ⟨p.val / e, div_lt_mul he p⟩ ⟨q.val / e, div_lt_mul he q⟩ *
      B ⟨p.val % e, Nat.mod_lt _ he⟩ ⟨q.val % e, Nat.mod_lt _ he⟩
  else
    0

/-- Choi matrix of the identity map. Indices are `(input, output)`. -/
noncomputable def choiId (d : Nat) : SqMat (d * d) :=
  if _hd : 0 < d then
    fun p q =>
      let pin := p.val / d
      let pout := p.val % d
      let qin := q.val / d
      let qout := q.val % d
      if pin = qin ∧ pout = qout ∧ pin = pout then (1 : ℂ) else 0
  else
    0

/-- Contract a Choi matrix with an input operator. -/
noncomputable def choiApply {dIn dOut : Nat} (_hIn : 0 < dIn) (_hOut : 0 < dOut)
    (J : SqMat (dIn * dOut)) (ρ : SqMat dIn) : SqMat dOut :=
  fun o o' =>
    ∑ i : Fin dIn, ∑ j : Fin dIn,
      ρ j i *
        J ⟨i.val * dOut + o.val, by
            have hi : i.val < dIn := i.isLt
            have ho : o.val < dOut := o.isLt
            have : i.val * dOut + o.val < i.val * dOut + dOut :=
              Nat.add_lt_add_left ho _
            have : i.val * dOut + dOut = (i.val + 1) * dOut := by
              rw [Nat.add_mul, Nat.one_mul]
            have : (i.val + 1) * dOut ≤ dIn * dOut :=
              Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hi)
            omega⟩
        ⟨j.val * dOut + o'.val, by
            have hj : j.val < dIn := j.isLt
            have ho : o'.val < dOut := o'.isLt
            have : j.val * dOut + o'.val < j.val * dOut + dOut :=
              Nat.add_lt_add_left ho _
            have : j.val * dOut + dOut = (j.val + 1) * dOut := by
              rw [Nat.add_mul, Nat.one_mul]
            have : (j.val + 1) * dOut ≤ dIn * dOut :=
              Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)
            omega⟩

/-- Identity matrix on the context space, the Choi form of tracing out
every context variable and returning the scalar 1. -/
noncomputable def ctxTrace (Γ : Ctx) (k : Nat) : SqMat (ctxDim Γ k) :=
  1


/-- A context of length `k` ignores every later slot. -/
def CtxSupported (Γ : Ctx) (k : Nat) : Prop :=
  ∀ i, k ≤ i → Γ i = none

noncomputable def reindexOp (n : Nat) (ρ : Op n) : SqMat (tyDim (.dens n)) :=
  fun p q =>
    ρ ⟨p.val, by simpa [tyDim] using p.isLt⟩
      ⟨q.val, by simpa [tyDim] using q.isLt⟩

/-- Trace out the context and keep the output matrix. -/
noncomputable def densMat (k : Nat) (Γ : Ctx) (n : Nat) (ρ : Op n) :
    SqMat (ctxDim Γ k * tyDim (.dens n)) :=
  kronMat (ctxTrace Γ k) (reindexOp n ρ)

lemma cons_dim (k : Nat) (Γ : Ctx) (A B : Ty) :
    ctxDim (Ctx.cons (some A) Γ) (k + 1) * tyDim B =
      ctxDim Γ k * tyDim (.lolli A B) := by
  have htail : (Ctx.cons (some A) Γ).tail = Γ := by
    funext i
    simp [Ctx.tail, Ctx.cons]
  simp [ctxDim, slotDim, tyDim, htail]
  ring

/-- Abstraction reindexes the body matrix as a Choi matrix. The bound
variable is the leftmost context factor, matching `dim (A ⊸ B)`. -/
noncomputable def lamDenote (k : Nat) (Γ : Ctx) (A B : Ty)
    (M : SqMat (ctxDim (Ctx.cons (some A) Γ) (k + 1) * tyDim B)) :
    SqMat (ctxDim Γ k * tyDim (.lolli A B)) :=
  fun p q =>
    M ⟨p.val, by simp [cons_dim k Γ A B]⟩
      ⟨q.val, by simp [cons_dim k Γ A B]⟩

/-- Variable denotation. The selected slot contributes the identity Choi
matrix and every other slot contributes an identity factor. -/
noncomputable def varDenote (k : Nat) (Γ : Ctx) (_i : Nat) (A : Ty) :
    SqMat (ctxDim Γ k * tyDim A) :=
  kronMat (ctxTrace Γ k)
    (fun p q => choiId (tyDim A)
      ⟨p.val % (tyDim A * tyDim A), Nat.mod_lt _ (Nat.mul_pos (tyDim_pos A) (tyDim_pos A))⟩
      ⟨q.val % (tyDim A * tyDim A), Nat.mod_lt _ (Nat.mul_pos (tyDim_pos A) (tyDim_pos A))⟩)

/-- Application contracts the function with the argument. The split
combines the two context factors. -/
noncomputable def appDenote (k : Nat) (Γ Γ1 Γ2 : Ctx) (A B : Ty)
    (Mf : SqMat (ctxDim Γ1 k * tyDim (.lolli A B)))
    (Ma : SqMat (ctxDim Γ2 k * tyDim A)) :
    SqMat (ctxDim Γ k * tyDim B) :=
  fun p q =>
    choiApply (tyDim_pos A) (tyDim_pos B)
      (fun r s =>
        Mf ⟨r.val % (ctxDim Γ1 k * tyDim (.lolli A B)),
            Nat.mod_lt _ (Nat.mul_pos (ctxDim_pos Γ1 k) (tyDim_pos _))⟩
          ⟨s.val % (ctxDim Γ1 k * tyDim (.lolli A B)),
            Nat.mod_lt _ (Nat.mul_pos (ctxDim_pos Γ1 k) (tyDim_pos _))⟩)
      (fun r s =>
        Ma ⟨r.val % (ctxDim Γ2 k * tyDim A),
            Nat.mod_lt _ (Nat.mul_pos (ctxDim_pos Γ2 k) (tyDim_pos A))⟩
          ⟨s.val % (ctxDim Γ2 k * tyDim A),
            Nat.mod_lt _ (Nat.mul_pos (ctxDim_pos Γ2 k) (tyDim_pos A))⟩)
      ⟨p.val % tyDim B, Nat.mod_lt _ (tyDim_pos B)⟩
      ⟨q.val % tyDim B, Nat.mod_lt _ (tyDim_pos B)⟩

noncomputable def sumMats {d : Nat} (xs : List (ℝ × Term)) (Ms : List (SqMat d)) :
    SqMat d :=
  (xs.zip Ms).foldl (fun acc p => acc + (p.1.1 : ℂ) • p.2) 0

/-- Relational denotation of a term in a context of length `k`. -/
inductive Denotes : (k : Nat) → (Γ : Ctx) →
    Term → (A : Ty) → SqMat (ctxDim Γ k * tyDim A) → Prop where
  | var {k : Nat} {Γ : Ctx} {i : Nat} {A : Ty} :
      i < k →
      Γ i = some A →
      Denotes k Γ (.var i) A (varDenote k Γ i A)
  | dens {k : Nat} {Γ : Ctx} {n : Nat} {ρ : Op n} :
      IsDensity ρ →
      Denotes k Γ (.dens n ρ) (.dens n) (densMat k Γ n ρ)
  | lam {k : Nat} {Γ : Ctx} {t : Term} {A B : Ty}
      {M : SqMat (ctxDim (Ctx.cons (some A) Γ) (k + 1) * tyDim B)} :
      Denotes (k + 1) (Ctx.cons (some A) Γ) t B M →
      Denotes k Γ (.lam t) (.lolli A B) (lamDenote k Γ A B M)
  | app {k : Nat} {Γ : Ctx} {fn arg : Term} {A B : Ty} {Γ1 Γ2 : Ctx}
      {Mf : SqMat (ctxDim Γ1 k * tyDim (.lolli A B))}
      {Ma : SqMat (ctxDim Γ2 k * tyDim A)} :
      Split Γ Γ1 Γ2 →
      Denotes k Γ1 fn (.lolli A B) Mf →
      Denotes k Γ2 arg A Ma →
      Denotes k Γ (.app fn arg) B (appDenote k Γ Γ1 Γ2 A B Mf Ma)
  | sum {k : Nat} {Γ : Ctx} {xs : List (ℝ × Term)} {A : Ty}
      {Ms : List (SqMat (ctxDim Γ k * tyDim A))} :
      xs ≠ [] →
      (xs.map Prod.fst).sum = 1 →
      Ms.length = xs.length →
      (∀ (j : Nat) (hj : j < xs.length) (hjM : j < Ms.length),
        Denotes k Γ xs[j].2 A (Ms.get ⟨j, hjM⟩)) →
      Denotes k Γ (.sum xs) A (sumMats xs Ms)

end LambdaRhoCirc
