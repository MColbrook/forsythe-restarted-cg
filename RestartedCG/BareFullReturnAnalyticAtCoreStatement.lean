module

public import RestartedCG.BareFullFactorReturnAnalyticStatement
public import ProofProject.CanonicalTranslation

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject

/-- The exact two-step multiplier of one external mass. -/
noncomputable def bareExternalMassMultiplier (s : ℕ) (ξ w : Fin (s+2) → ℝ)
    (η e : Fin 2 → ℝ) (h : Fin 2) : ℝ :=
  let nodes := Sum.elim ξ η
  let W := bareFullWeights s w e
  let W₁ := generalMonicSquaredWeightMap s nodes W
  ((canonicalMonicPolynomial s nodes W).eval (η h) *
    (canonicalMonicPolynomial s nodes W₁).eval (η h))^2 /
    (canonicalMonicEnergy s nodes W * canonicalMonicEnergy s nodes W₁)

/-- Exact equations on the core two-cycle, including mass normalization
and both equal phase energies. -/
def BareCoreTwoCycle : Prop :=
  ∀ (s : ℕ) (ξ w : Fin (s+2) → ℝ) (c : ℝ),
    let wPlus := generalMonicSquaredWeightMap s ξ w
    let P := canonicalMonicPolynomial s ξ w
    let Q := canonicalMonicPolynomial s ξ wPlus
    0 < s → c ≠ 0 → (∑ i, w i) = 1 →
    (finiteMomentGram s ξ w).det ≠ 0 → (finiteMomentGram s ξ wPlus).det ≠ 0 →
    (∀ i, P.eval (ξ i) * Q.eval (ξ i) = c) →
    canonicalMonicEnergy s ξ w = c ∧ canonicalMonicEnergy s ξ wPlus = c ∧
      generalMonicSquaredWeightMap s ξ wPlus = w

/-- Jointly analytic full return and external multipliers at the exact
positive core two-cycle, established from its bare phase factors. -/
def BareFullReturnAnalyticAtCore : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
  ∀ (s : ℕ) (hs : 2 ≤ s) (ξ w : E → Fin (s+2) → ℝ) (η e : E → Fin 2 → ℝ) (p : E) (c : ℝ),
    let wPlus := generalMonicSquaredWeightMap s (ξ p) (w p)
    let P := canonicalMonicPolynomial s (ξ p) (w p)
    let Q := canonicalMonicPolynomial s (ξ p) wPlus
    (∀ i, AnalyticAt ℝ (fun x ↦ ξ x i) p) →
    (∀ i, AnalyticAt ℝ (fun x ↦ w x i) p) →
    (∀ h, AnalyticAt ℝ (fun x ↦ η x h) p) →
    (∀ h, AnalyticAt ℝ (fun x ↦ e x h) p) →
    e p = 0 → (∑ i, w p i) = 1 → c ≠ 0 →
    (finiteMomentGram s (ξ p) (w p)).det ≠ 0 →
    (finiteMomentGram s (ξ p) wPlus).det ≠ 0 →
    (∀ i, P.eval (ξ p i) * Q.eval (ξ p i) = c) →
    (∀ h, P.eval (η p h) * Q.eval (η p h) = -c) →
    AnalyticAt ℝ (fun x ↦ bareFullFactorReturn s hs (ξ x) (w x) (η x) (e x)) p ∧
    bareFullFactorReturn s hs (ξ p) (w p) (η p) (e p) =
      (bareCoreFactorCoordinates s hs (ξ p) (w p), 0) ∧
    ∀ h, AnalyticAt ℝ (fun x ↦ bareExternalMassMultiplier s (ξ x) (w x) (η x) (e x) h) p ∧
      bareExternalMassMultiplier s (ξ p) (w p) (η p) (e p) h = 1

end RestartedCG
