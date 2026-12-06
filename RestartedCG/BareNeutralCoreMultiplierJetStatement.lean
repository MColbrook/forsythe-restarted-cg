module

public import RestartedCG.BareFullReturnAnalyticAtCoreStatement
public import RestartedCG.GenericNegativeNeutralMultiplierJetStatement
public import RestartedCG.CanonicalEnergyChangeFlatnessStatement

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

/-- The negative-neutral multiplier jet along the actual zero-external
core chart. The energy derivative of the incoming phase equals the
factor-C derivative by the exact variance square. -/
def BareNeutralCoreMultiplierJet : Prop :=
  ∀ (s : ℕ) (ξ : Fin (s+2) → ℝ) (η : Fin 2 → ℝ) (h : Fin 2)
    (w : ℝ → Fin (s+2) → ℝ) (a c : ℝ) (Ccurve Ucurve : ℝ → ℝ) (H : ℝ → ℝ[X])
    (dC dU dH : ℝ),
    let Δ := Lagrange.nodal Finset.univ ξ
    let dd := corePolynomialDividedDifference Δ a
    let w₁ (t : ℝ) := generalMonicSquaredWeightMap s ξ (w t)
    let P (t : ℝ) := canonicalMonicPolynomial s ξ (w t)
    let Q (t : ℝ) := canonicalMonicPolynomial s ξ (w₁ t)
    let M (t : ℝ) := bareExternalMassMultiplier s ξ (w t) η 0 h
    let L := (-2/c) * dd.eval (η h) * dU + (-2/c) * (Δ.eval (η h) * dH + 2*dC)
    0 < c → (P 0).eval (η h) * (Q 0).eval (η h) = -c →
    canonicalMonicEnergy s ξ (w 0) = c → Ccurve 0 = c → Ucurve 0 = 0 →
    AnalyticAt ℝ w 0 → HasDerivAt Ccurve dC 0 → HasDerivAt Ucurve dU 0 →
    HasDerivAt (fun t ↦ (H t).eval (η h)) dH 0 →
    (∀ᶠ t in 𝓝 (0 : ℝ),
      (finiteMomentGram s ξ (w t)).det ≠ 0 ∧ canonicalMonicEnergy s ξ (w t) ≠ 0 ∧
      (∑ i, w t i) = 1 ∧ canonicalMonicEnergy s ξ (w₁ t) = Ccurve t ∧
      P t * Q t = C (Ccurve t) + Δ * H t + C (Ucurve t) * dd) →
    HasDerivAt M L 0 ∧ HasDerivAt (fun t ↦ Real.log (M t)) L 0

end RestartedCG
