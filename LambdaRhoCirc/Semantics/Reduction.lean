module

public import LambdaRhoCirc.Quantum.Pauli
public import LambdaRhoCirc.Semantics.Substitution
public import LambdaRhoCirc.Semantics.Values

/-!
# Reduction

The rewrite system is Table 2 of arXiv:2608.29380 together with the `let`
rules of Table 4. Measurement does not reduce by itself: `π^m ρ^n` is a
value, and the Born-rule split happens only under `letcase^∘`.

Section 3.4 revises linear combinations so that coefficients may be
negative. The collapse of a sum of density matrices fires only when the
weighted sum is itself a density matrix, because rule `ax_ρ` requires
that predicate and a combination with negative coefficients need not be
positive semidefinite.

Two rules used in the Progress argument of Appendix C.3 are included even
though they are only implicit in Table 2: combining two equal summands, and
the observation that a sum of identical terms reduces to that term (the
latter is already in Table 2). Combining equal summands is recorded as a
revision needed to match the paper's Progress proof.

The paper treats sums as associative and commutative. Equal summands may
therefore be merged at arbitrary positions. Adjacent transposition is not a
rewrite rule: swapping two summands and swapping them back is a two-step
loop, which would defeat strong normalisation. Merging any two equal
summands decreases the length of the list, so that rule terminates.

The rule `sumApp` duplicates the argument `r`, as in Table 2. Remark 5.2
notes that this replication is why a simple decreasing measure is not
obvious. Strong normalisation will follow the paper and extend reduction
with the projection rules of Appendix C.4, rather than changing `sumApp`.

When a Born probability vanishes, the post-measurement matrix in the paper
is undefined. The corresponding coefficient is then zero, so the branch is
filled with the maximally mixed state.

Binders are de Bruijn indices, so the beta, `letcase^∘`, and `let` rules
use index substitution.
-/

@[expose] public section

namespace LambdaRhoCirc

/-- One-step reduction `t → r` of the extended calculus. -/
inductive Step : Term → Term → Prop where
  /-- Beta rule of Table 2: `(λ^{A ⊸ B}.t) r → t[r/x]`. -/
  | beta (A B : Ty) (t r : Term) :
      Step (.app (.lam A B t) r) (Term.subst (Term.subst0 r) t)
  /-- Unitary rule of Table 2: `U^m ρ^n → ρ'^n` with `ρ' = Ū ρ Ū†`. -/
  | unitaryDens {m n : Nat} (h : m ≤ n) (U : Op m) (ρ : Op n) :
      Step (.unitary m U (.dens n ρ))
        (.dens n (evolve (padRight h U) ρ))
  /-- Tensor rule of Table 2: `ρ ⊗ ρ' → ρ''` with `ρ'' = ρ ˆ⊗ ρ'`. -/
  | tensorDens {n m : Nat} (ρ : Op n) (σ : Op m) :
      Step (.tensor (.dens n ρ) (.dens m σ)) (.dens (n + m) (kronOp ρ σ))
  /-- Collapse of a linear combination of density matrices, Table 2.
  Section 3.4 allows negative coefficients, and a real combination of
  density matrices need not be positive semidefinite. Rule `ax_ρ` types a
  matrix constant only when it is a density matrix, so the collapse fires
  only when the weighted sum is itself a density matrix. A convex
  combination always satisfies that side condition. -/
  | sumDens {n : Nat} (xs : List (ℝ × Op n))
      (hρ : IsDensity (weightedSum xs)) :
      Step (.sum (xs.map fun p => (p.1, .dens n p.2)))
        (.dens n (weightedSum xs))
  /-- Collapse of a linear combination of identical terms, Table 2. -/
  | sumSame (p : ℝ) (t : Term) (ps : List ℝ) :
      Step (.sum ((p, t) :: ps.map fun q => (q, t))) t
  /-- Combine two identical summands at arbitrary positions. This rule is
  used in the Progress argument of Appendix C.3. The middle list lets the
  two occurrences be non-adjacent, matching the paper's commutative
  treatment of sums. The list length decreases, so the rule cannot loop. -/
  | sumMerge (pref mid suff : List (ℝ × Term)) (p q : ℝ) (t : Term) :
      Step (.sum (pref ++ (p, t) :: mid ++ (q, t) :: suff))
        (.sum (pref ++ (p + q, t) :: mid ++ suff))
  /-- Distributivity of application over a linear combination, Table 2. -/
  | sumApp (xs : List (ℝ × Term)) (r : Term) :
      Step (.app (.sum xs) r) (.sum (xs.map fun p => (p.1, .app p.2 r)))
  /-- Main `letcase^∘` rule of Table 2. -/
  | letcaseMeas (m n : Nat) (h : m ≤ n) (ρ : Op n)
      (branches : List Term) :
      branches.length = 2 ^ m →
      Step (.letcase m (.meas m (.dens n ρ)) branches)
        (.sum ((List.finRange (2 ^ m)).map fun i =>
          let π := padRight h (basisProj m i)
          let p := bornProb π ρ
          let ρi := postMeas π ρ
          (p, Term.subst (Term.subst0 (.dens n ρi))
            (branches.getD i.val (.dens n ρi)))))
  /-- Distributivity of `letcase^∘` over a linear combination of hat-values,
  Table 2. -/
  | letcaseSum (m : Nat) (xs : List (ℝ × Term))
      (branches : List Term) :
      (∀ p ∈ xs, HatValue p.2) →
      Step (.letcase m (.sum xs) branches)
        (.sum (xs.map fun p => (p.1, .letcase m p.2 branches)))
  /-- Main `let` rule of Table 4. The source is an `n`-qubit density matrix. -/
  | qletDens (n : Nat) (ρ : Op n) (body : Term) :
      Step (.qlet n (.dens n ρ) body)
        (.sum ((combinedDecomposition n ρ).map fun p =>
          (p.1, Term.subst (Term.substMany (p.2.map fun σ => .dens 1 σ)) body)))
  /-- Congruence in the function position, Table 2. -/
  | appL {t t' r : Term} : Step t t' → Step (.app t r) (.app t' r)
  /-- Congruence in the argument position, Table 2. -/
  | appR {t r r' : Term} : Step r r' → Step (.app t r) (.app t r')
  /-- Congruence under a unitary, Table 2. -/
  | unitary {m : Nat} {U : Op m} {t t' : Term} :
      Step t t' → Step (.unitary m U t) (.unitary m U t')
  /-- Congruence under a measurement, Table 2. -/
  | meas {m : Nat} {t t' : Term} :
      Step t t' → Step (.meas m t) (.meas m t')
  /-- Congruence in the left tensor factor, Table 2. -/
  | tensorL {t t' r : Term} : Step t t' → Step (.tensor t r) (.tensor t' r)
  /-- Congruence in the right tensor factor, Table 2. -/
  | tensorR {t r r' : Term} : Step r r' → Step (.tensor t r) (.tensor t r')
  /-- Congruence in one summand, Table 2. -/
  | sumAt (pref : List (ℝ × Term)) (p : ℝ) {t t' : Term}
      (suff : List (ℝ × Term)) :
      Step t t' →
      Step (.sum (pref ++ (p, t) :: suff)) (.sum (pref ++ (p, t') :: suff))
  /-- Congruence in the scrutinee of `letcase^∘`, Table 2. -/
  | letcaseScrut {m : Nat} {r r' : Term} {branches : List Term} :
      Step r r' → Step (.letcase m r branches) (.letcase m r' branches)
  /-- Congruence in the source of `let`, Table 4. -/
  | qletSrc {n : Nat} {t t' body : Term} :
      Step t t' → Step (.qlet n t body) (.qlet n t' body)

/-- Multi-step reduction. -/
abbrev Steps := Relation.ReflTransGen Step

/-- Joinability `t ↓ r` of Section 2.2. -/
def Join (t r : Term) : Prop :=
  ∃ u, Steps t u ∧ Steps r u

end LambdaRhoCirc
