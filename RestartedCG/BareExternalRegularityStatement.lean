module

public import RestartedCG.BareFullReturnAnalyticAtCoreStatement
public import RestartedCG.GenericActualReturnedMonicJetsStatement

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

/-- The regular neighborhood of the full Gram return at the positive
zero-external two-cycle. The raw Gram determinants are included for
the unnormalized shape used in the insertion derivative. -/
def BareExternalRegularity : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
  ∀ (s : ℕ) (_hs : 2 ≤ s) (ξ w : Fin (s+2) → ℝ) (η : Fin 2 → ℝ)
    (e : E → Fin 2 → ℝ) (p : E) (c : ℝ),
    let nd := Sum.elim ξ η
    let w₁ := generalMonicSquaredWeightMap s ξ w
    let W (t : E) := bareFullWeights s w (e t)
    let W₁ (t : E) := generalMonicSquaredWeightMap s nd (W t)
    let W₂ (t : E) := generalMonicSquaredWeightMap s nd (W₁ t)
    let V (t : E) := bareNormalizedCore s (W₂ t)
    let V₁ (t : E) := generalMonicSquaredWeightMap s ξ (V t)
    AnalyticAt ℝ e p → e p = 0 → 0 < c → (∑ i, w i) = 1 →
    (finiteMomentGram s ξ w).det ≠ 0 → (finiteMomentGram s ξ w₁).det ≠ 0 →
    (∀ i, (canonicalMonicPolynomial s ξ w).eval (ξ i) *
      (canonicalMonicPolynomial s ξ w₁).eval (ξ i) = c) →
    (∀ᶠ t in 𝓝 p,
      canonicalMonicEnergy s nd (W t) ≠ 0 ∧
      canonicalMonicEnergy s nd (W₁ t) ≠ 0 ∧
      (finiteMomentGram s nd (twoRestartUnnormalizedNextWeight s nd (W t))).det ≠ 0 ∧
      (finiteMomentGram s nd (W₁ t)).det ≠ 0 ∧
      0 < canonicalMonicEnergy s ξ (V t) ∧
      0 < canonicalMonicEnergy s ξ (V₁ t) ∧
      (finiteMomentGram s ξ (V t)).det ≠ 0 ∧
      (finiteMomentGram s ξ (V₁ t)).det ≠ 0 ∧
      (finiteMomentGram s nd (twoRestartUnnormalizedNextWeight s nd (bareFullWeights s (V t) 0))).det ≠ 0)

end RestartedCG
