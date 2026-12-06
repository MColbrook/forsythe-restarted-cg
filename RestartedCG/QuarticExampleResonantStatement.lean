module

public import RestartedCG.QuarticExampleFourierStatement

@[expose] public section


open scoped BigOperators Classical

namespace ForsytheCG

open ProofProject

noncomputable def fourierReducedResolvent {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ω : ℝ) (P : Fin 7 → E →L[ℂ] E) : E →L[ℂ] E :=
  ∑ i ∈ Finset.univ.erase (2 : Fin 7),
    (fourierSpectrumValue ω 2 - fourierSpectrumValue ω i)⁻¹ • P i

/-- The reduced resolvent for the positive resonant harmonic at the certified
crossing in S.6, with the centre projector omitted. -/
def PrescribedReducedResolvent : Prop :=
  ∀ (d : RestartFourAlgebraicData), IsRestartFourAlgebraicHopfCertificate d →
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J : E →L[ℂ] E) (P : Fin 7 → E →L[ℂ] E),
    let ω := d.omegaStar
    let P₀ := supplementDyadic 18100000
    let lam := fourierSpectrumValue ω 2
    let Z := lam • ContinuousLinearMap.id ℂ E - J
    let R₁ := fourierReducedResolvent ω P
    (∑ i, P i) = ContinuousLinearMap.id ℂ E →
    (∀ i, J.comp (P i) = fourierSpectrumValue ω i • P i) →
    (∀ i, (P i).comp J = fourierSpectrumValue ω i • P i) →
    (∀ i, ‖P i‖ ≤ P₀) →
    ‖R₁‖ ≤ 6 * P₀ ∧
    (∀ y, Z (R₁ y) = y - P 2 y ∧ R₁ (Z y) = y - P 2 y) ∧
    (∀ v, J v = lam • v → R₁ v = 0)

/-- The parameter correction and the norm of the normalized first-harmonic
coefficient constructed by the formulas following (S.6.8). -/
def PrescribedFirstHarmonicBounds : Prop :=
  ∀ (d : RestartFourAlgebraicData), IsRestartFourAlgebraicHopfCertificate d →
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : Fin 7 → E →L[ℂ] E) (J' : E →L[ℂ] E)
    (v : E) (ℓ eₐ : E →L[ℂ] ℂ),
    let P₀ := supplementDyadic 18100000
    let R₁ := fourierReducedResolvent d.omegaStar P
    (∀ y, P 2 y = ℓ y • v) →
    eₐ v = 1 → ‖eₐ‖ ≤ 1 → ‖P 2‖ ≤ P₀ → ‖R₁‖ ≤ 6 * P₀ →
    ∀ y : E,
      let μ := -(ℓ y).re / prescribedFourierCrossingSpeed d
      let g := R₁ (y + (μ : ℂ) • J' v)
      let h₁ := g - eₐ g • v
      |μ| ≤ P₀ * ‖y‖ / ‖v‖ ∧
      eₐ h₁ = 0 ∧
      ‖h₁‖ ≤ (1 + ‖v‖) * (6 * P₀) * (1 + P₀ * ‖J'‖) * ‖y‖

end ForsytheCG