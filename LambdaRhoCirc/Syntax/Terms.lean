module

public import LambdaRhoCirc.Quantum.Matrices

/-!
# Terms of the extended calculus

The grammar is Table 1 of arXiv:2608.29380, extended in Section 3.4 by the
construct `let x^{⊗n} = t in s` and by real linear combinations whose
coefficients sum to one but need not be positive.

Variables are de Bruijn indices. Index `0` is the innermost binder. This is
a change of representation from the paper's named syntax: capture-avoiding
substitution no longer needs renaming.

Sums are stored as lists of coefficient-term pairs. The paper treats `∑` as
associative and commutative; list order is an implementation detail of that
quotient.

The paper writes untyped abstractions `λx.t`. The denotation of an
application needs the argument type, and an untyped binder does not record
that type. Each abstraction therefore carries its domain and codomain,
`λ^{A ⊸ B}.t`. The typing rule `⊸i` checks those annotations. This is a
representational choice: the calculus, the rewrite rules, and the typing
judgement are otherwise the paper's.
-/

@[expose] public section

namespace LambdaRhoCirc

/-- Terms of the extended calculus, with de Bruijn indices. -/
inductive Term where
  /-- Variable, as a de Bruijn index. -/
  | var (i : Nat) : Term
  /-- Abstraction `λ^{A ⊸ B}.t`. The bound variable is index `0` in `body`.
  The annotations record the domain `A` and the codomain `B`. -/
  | lam (A B : Ty) (body : Term) : Term
  /-- Application `t r`. -/
  | app (fn arg : Term) : Term
  /-- Density-matrix constant `ρ^n`. -/
  | dens (n : Nat) (ρ : Op n) : Term
  /-- Unitary application `U^m t`. -/
  | unitary (m : Nat) (U : Op m) (t : Term) : Term
  /-- Measurement `π^m t`. -/
  | meas (m : Nat) (t : Term) : Term
  /-- Tensor `t ⊗ r`. -/
  | tensor (t r : Term) : Term
  /-- Linear combination `∑ p_i t_i`. -/
  | sum (summands : List (ℝ × Term)) : Term
  /-- `letcase^∘ x = r in {t_0, …, t_{2^m - 1}}`. The branch variable is
  index `0` in each branch. The index `m` records the number of measured
  qubits, so the branch list is expected to have length `2^m`. -/
  | letcase (m : Nat) (scrut : Term) (branches : List Term) : Term
  /-- `let x^{⊗n} = t in s`. The `n` bound variables are indices
  `0, …, n-1` in `body`, with index `0` standing for the first factor. -/
  | qlet (n : Nat) (src body : Term) : Term

namespace Term

/-- Density-matrix terms, used by several rewrite rules of Table 2. -/
def isDens (t : Term) : Bool :=
  Term.casesOn t (fun _ => false) (fun _ _ _ => false) (fun _ _ => false)
    (fun _ _ => true) (fun _ _ _ => false) (fun _ _ => false) (fun _ _ => false)
    (fun _ => false) (fun _ _ _ => false) (fun _ _ _ => false)

mutual
  /-- Constructor size of a term. Nested lists make `Term` a nested
  inductive type, so this measure is used for well-founded recursion. -/
  def size : Term → Nat
    | meas _ t => size t + 1
    | var _ => 1
    | lam _ _ body => size body + 1
    | app fn arg => size fn + size arg + 1
    | dens _ _ => 1
    | unitary _ _ t => size t + 1
    | tensor t r => size t + size r + 1
    | sum xs => sizeSum xs + 1
    | letcase _ scrut branches => size scrut + sizeList branches + 1
    | qlet _ src body => size src + size body + 1

  /-- Constructor size of a list of terms. -/
  def sizeList : List Term → Nat
    | [] => 0
    | t :: ts => size t + sizeList ts

  /-- Constructor size of a linear combination. -/
  def sizeSum : List (ℝ × Term) → Nat
    | [] => 0
    | p :: ps => size p.2 + sizeSum ps
end

lemma size_pos (t : Term) : 0 < size t := by
  cases t <;> simp [size]

lemma size_lt_lam (A B : Ty) (body : Term) : size body < size (.lam A B body) := by
  simp [size]

lemma size_lt_appL (fn arg : Term) : size fn < size (.app fn arg) := by
  simp [size]

lemma size_lt_appR (fn arg : Term) : size arg < size (.app fn arg) := by
  simp [size]

lemma size_lt_unitary (m : Nat) (U : Op m) (t : Term) :
    size t < size (.unitary m U t) := by
  simp [size]

lemma size_lt_meas (m : Nat) (t : Term) : size t < size (.meas m t) := by
  simp [size]

lemma size_lt_tensorL (t r : Term) : size t < size (.tensor t r) := by
  simp [size]

lemma size_lt_tensorR (t r : Term) : size r < size (.tensor t r) := by
  simp [size]

lemma size_lt_sum {xs : List (ℝ × Term)} {p : ℝ × Term} (hp : p ∈ xs) :
    size p.2 < size (.sum xs) := by
  induction xs with
  | nil => cases hp
  | cons q qs ih =>
      simp [size, sizeSum] at hp ⊢
      cases hp with
      | inl h =>
          subst h
          omega
      | inr h =>
          have := ih h
          simp [size] at this
          omega

lemma size_lt_letcase_scrut (m : Nat) (scrut : Term) (branches : List Term) :
    size scrut < size (.letcase m scrut branches) := by
  simp [size]

lemma size_lt_letcase_branch {m : Nat} {scrut : Term} {branches : List Term}
    {b : Term} (hb : b ∈ branches) :
    size b < size (.letcase m scrut branches) := by
  induction branches with
  | nil => cases hb
  | cons c cs ih =>
      simp [size, sizeList] at hb ⊢
      cases hb with
      | inl h =>
          subst h
          omega
      | inr h =>
          have := ih h
          simp [size] at this
          omega

lemma size_lt_qlet_src (n : Nat) (src body : Term) :
    size src < size (.qlet n src body) := by
  simp [size]

lemma size_lt_qlet_body (n : Nat) (src body : Term) :
    size body < size (.qlet n src body) := by
  simp [size]

lemma size_le_sizeSum {xs : List (ℝ × Term)} {p : ℝ × Term} (hp : p ∈ xs) :
    size p.2 ≤ sizeSum xs := by
  induction xs with
  | nil => cases hp
  | cons q qs ih =>
      simp [sizeSum] at hp ⊢
      cases hp with
      | inl h =>
          subst h
          omega
      | inr h =>
          have := ih h
          omega

lemma size_le_sizeList {ts : List Term} {t : Term} (ht : t ∈ ts) :
    size t ≤ sizeList ts := by
  induction ts with
  | nil => cases ht
  | cons u us ih =>
      simp [sizeList] at ht ⊢
      cases ht with
      | inl h =>
          subst h
          omega
      | inr h =>
          have := ih h
          omega

end Term

end LambdaRhoCirc
