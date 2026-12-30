module

public import LambdaRhoCirc.Syntax.Types
public import LambdaRhoCirc.Syntax.Terms
public import LambdaRhoCirc.Quantum.Matrices
public import LambdaRhoCirc.Quantum.Pauli
public import LambdaRhoCirc.Quantum.PartialTrace
public import LambdaRhoCirc.Semantics.Substitution
public import LambdaRhoCirc.Semantics.Typing
public import LambdaRhoCirc.Semantics.Values
public import LambdaRhoCirc.Semantics.Reduction
public import LambdaRhoCirc.Semantics.Denotational
public import LambdaRhoCirc.Semantics.Repaired.Denotational
public import LambdaRhoCirc.Examples.Terms

/-!
# Palomar challenge: A quantum let within the lambda calculus

This module exposes the headline theorem statements of the formalization with
`sorry` proofs, against the fixed definitions imported from `LambdaRhoCirc`.
The corresponding proved entry point is `Solution.lean`.
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder ComplexConjugate BigOperators Classical

namespace LambdaRhoCirc

/-- A de Bruijn index is free when no enclosing binder captures it. -/
inductive Free : Nat → Term → Prop where
  | var (i : Nat) : Free i (.var i)
  | lam {A B : Ty} {body : Term} {i : Nat} :
      Free (i + 1) body → Free i (.lam A B body)
  | appL {fn arg : Term} {i : Nat} : Free i fn → Free i (.app fn arg)
  | appR {fn arg : Term} {i : Nat} : Free i arg → Free i (.app fn arg)
  | unitary {m : Nat} {U : Op m} {t : Term} {i : Nat} :
      Free i t → Free i (.unitary m U t)
  | meas {m : Nat} {t : Term} {i : Nat} : Free i t → Free i (.meas m t)
  | tensorL {t r : Term} {i : Nat} : Free i t → Free i (.tensor t r)
  | tensorR {t r : Term} {i : Nat} : Free i r → Free i (.tensor t r)
  | sum {xs : List (ℝ × Term)} {p : ℝ × Term} {i : Nat} :
      p ∈ xs → Free i p.2 → Free i (.sum xs)
  | letcaseScrut {m : Nat} {scrut : Term} {branches : List Term} {i : Nat} :
      Free i scrut → Free i (.letcase m scrut branches)
  | letcaseBranch {m : Nat} {scrut : Term} {branches : List Term} {b : Term}
      {i : Nat} :
      b ∈ branches → Free (i + 1) b → Free i (.letcase m scrut branches)
  | qletSrc {n : Nat} {src body : Term} {i : Nat} :
      Free i src → Free i (.qlet n src body)
  | qletBody {n : Nat} {src body : Term} {i : Nat} :
      Free (i + n) body → Free i (.qlet n src body)

/-- Strong normalisation under the operational reduction relation `Step`. -/
def SNStep (t : Term) : Prop :=
  Acc (fun r t => Step t r) t

/-- Contexts: terms with a single hole, Definition 5.1. -/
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

/-- Replace the hole by the variable `k`, lifting under binders. -/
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

theorem not_subject_reduction :
    ¬ ∀ (Γ : Ctx) (t r : Term) (A : Ty),
        Typing Γ t A → Step t r → Typing Γ r A := by
  sorry

theorem progress {t : Term} {A : Ty} (ht : Typing Ctx.empty t A) :
    Value t ∨ ∃ r, Step t r := by
  sorry

theorem strong_normalisation {t : Term} {A : Ty}
    (ht : Typing Ctx.empty t A) : SNStep t := by
  sorry

theorem not_soundness :
    ¬ ∀ (θ : Env) (t r : Term),
        Typing Ctx.empty t (.dens 2) → Step t r →
          denote θ t = denote θ r := by
  sorry

theorem proposition_5_1 {n : Nat} {Γ : Ctx} {A : Ty}
    (ρ : Op (n + 1)) (_hρ : IsDensity ρ)
    {s : Term} (hs : Typing (Ctx.cons none Γ) s A) :
    Join (.qlet (n + 1) (.dens (n + 1) ρ) s)
         (.qlet n (.dens n (partialTrace1 ρ)) (Term.rename Nat.pred s)) := by
  sorry

theorem example_5_2 :
    Steps (.qlet 2 (.dens 2 bell00) (.var 1)) (.dens 1 (maximallyMixed 1)) := by
  sorry

namespace AdequacyCE

theorem not_adequacy : ¬ AdequacyStatement := by
  sorry

end AdequacyCE

namespace Repaired

/-- `θ` respects `Γ` when every used index carries a value of the declared type. -/
def Models (θ : Env) (Γ : Ctx) : Prop :=
  ∀ i A, Γ i = some A → (θ i).ty = A

/-- A matrix is unit-trace Hermitian if it is Hermitian and has trace `1`. -/
def IsUnitHerm {n : Nat} (ρ : Op n) : Prop :=
  ρ.IsHermitian ∧ ρ.trace = 1

/-- A context `C` does not mention the hole's de Bruijn index `k` outside the hole itself. -/
def HoleFresh : Ctx' → Nat → Prop
  | .hole, _ => True
  | .lam _ _ body, k => HoleFresh body (k + 1)
  | .appL fn _, k => HoleFresh fn k
  | .appR _ arg, k => HoleFresh arg k
  | .unitary _ _ s, k => HoleFresh s k
  | .meas _ s, k => HoleFresh s k
  | .tensorL s _, k => HoleFresh s k
  | .tensorR _ r, k => HoleFresh r k
  | .sumAt pref _ s suff, k =>
      (∀ q ∈ pref, ¬ Free k q.2) ∧ HoleFresh s k ∧ (∀ q ∈ suff, ¬ Free k q.2)
  | .letcaseScrut _ s _, k => HoleFresh s k
  | .letcaseBranch _ _ _ b _, k => HoleFresh b (k + 1)
  | .qletSrc _ s _, k => HoleFresh s k
  | .qletBody n _ body, k => HoleFresh body (k + n)

/-- Observational equivalence up to unit-trace Hermitian matrix normal forms. -/
def ObsEqHerm (A : Ty) (t r : Term) : Prop :=
  ∀ (C : Ctx') (n : Nat),
    HoleFresh C 0 →
    Typing (Ctx.single A) (C.fillVar 0) (.dens n) →
    ∃ ρ : Op n, IsUnitHerm ρ ∧
      Steps (C.plug t) (.dens n ρ) ∧ Steps (C.plug r) (.dens n ρ)

theorem soundness {Γ : Ctx} {θ : Env} {t r : Term} {A : Ty}
    (hθ : Models θ Γ) (ht : Typing Γ t A) (hs : Step t r) :
    denote θ t = denote θ r := by
  sorry

theorem ground_normalisation {t : Term} {n : Nat}
    (ht : Typing Ctx.empty t (.dens n)) :
    ∃ ρ : Op n, IsUnitHerm ρ ∧ Steps t (.dens n ρ) ∧
      denote Env.empty t = ⟨.dens n, ρ⟩ := by
  sorry

theorem adequacy_repaired {A : Ty} {t r : Term}
    (ht : Typing Ctx.empty t A) (hr : Typing Ctx.empty r A)
    (heq : denote Env.empty t = denote Env.empty r) :
    ObsEqHerm A t r := by
  sorry

theorem not_adequacy_repaired_density :
    ∃ (A : Ty) (t : Term),
      Typing Ctx.empty t A ∧
      denote Env.empty t = denote Env.empty t ∧
      ¬ ObsEq A t t := by
  sorry

end Repaired

namespace Examples

theorem typing_alice : Typing Ctx.empty alice (.lolli (.dens 1) (.meas 2 3)) := by
  sorry

theorem typing_bob : Typing Ctx.empty bob (.lolli (.meas 2 3) (.dens 1)) := by
  sorry

theorem typing_bobStd : Typing Ctx.empty bobStd (.lolli (.meas 2 3) (.dens 1)) := by
  sorry

theorem typing_teleport : Typing Ctx.empty teleport (.lolli (.dens 1) (.dens 1)) := by
  sorry

theorem typing_teleportStd : Typing Ctx.empty teleportStd (.lolli (.dens 1) (.dens 1)) := by
  sorry

theorem typing_encode : Typing Ctx.empty encode (.lolli (.dens 1) (.dens 3)) := by
  sorry

theorem typing_correct : Typing Ctx.empty correct (.lolli (.dens 3) (.dens 3)) := by
  sorry

theorem typing_decode : Typing Ctx.empty decode (.lolli (.dens 3) (.dens 1)) := by
  sorry

theorem typing_bitflip : Typing Ctx.empty bitflip (.lolli (.dens 1) (.dens 1)) := by
  sorry

theorem teleportStd_ket0 :
    Repaired.denote Repaired.Env.empty (.app teleportStd (.dens 1 ket0)) = ⟨.dens 1, ket0⟩ := by
  sorry

theorem teleport_ket0 :
    Repaired.denote Repaired.Env.empty (.app teleport (.dens 1 ket0)) =
      ⟨.dens 1, (1 / 2 : ℝ) • (ket0 + ket1)⟩ := by
  sorry

theorem teleport_ket0_ne :
    Repaired.denote Repaired.Env.empty (.app teleport (.dens 1 ket0)) ≠ ⟨.dens 1, ket0⟩ := by
  sorry

end Examples

end LambdaRhoCirc
