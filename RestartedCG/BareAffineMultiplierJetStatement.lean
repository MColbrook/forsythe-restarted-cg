module

public import RestartedCG.SourceWeightedExpansionStatement
public import RestartedCG.BareNeutralCoreMultiplierJetStatement
public import RestartedCG.BareCoreFactorTargetAnalyticStatement

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

/-- The derivative of the external multiplier along an affine incoming core chart, including its
normal part and all H coefficients. -/
def BareAffineMultiplierJet : Prop :=
  ∀ (s : ℕ) (hs : 4 ≤ s) (ξ : Fin (s+2) → ℝ) (η : Fin 2 → ℝ) (h : Fin 2)
    (w : ℝ → Fin (s+2) → ℝ) (a c : ℝ) (H : ℝ[X]) (B : Fin s → ℝ),
    let iU : Fin s := ⟨0,by omega⟩
    let iC : Fin s := ⟨1,by omega⟩
    let Δ := Lagrange.nodal Finset.univ ξ
    let vH := twoRestartLowerVariationPolynomial (fun j : Fin (s-2) ↦ B ⟨j.val+2,by omega⟩)
    let cT (t : ℝ) := c+t*B iC
    let uT (t : ℝ) := t*B iU
    let HT (t : ℝ) := H+C t*vH
    let w₁ (t : ℝ) := generalMonicSquaredWeightMap s ξ (w t)
    let P (t : ℝ) := canonicalMonicPolynomial s ξ (w t)
    let Q (t : ℝ) := canonicalMonicPolynomial s ξ (w₁ t)
    let M (t : ℝ) := bareExternalMassMultiplier s ξ (w t) η 0 h
    let L := weightedLogNormal Δ c a (η h)*B iU + weightedLogTangential s hs Δ c (η h) B
    0 < c → AnalyticAt ℝ w 0 → canonicalMonicEnergy s ξ (w 0) = c →
    (P 0).eval (η h)*(Q 0).eval (η h) = -c →
    (∀ᶠ t in 𝓝 (0 : ℝ),
      (finiteMomentGram s ξ (w t)).det ≠ 0 ∧ canonicalMonicEnergy s ξ (w t) ≠ 0 ∧
      (∑ i, w t i) = 1 ∧ canonicalMonicEnergy s ξ (w₁ t) = cT t ∧
      P t * Q t = bareCoreFactorProduct s ξ a (uT t) (cT t) (HT t)) →
    HasDerivAt M L 0 ∧ HasDerivAt (fun t ↦ Real.log (M t)) L 0

end RestartedCG
