module

public import RestartedCG.QuarticExampleResonantStatement

@[expose] public section


open scoped BigOperators Classical

namespace ForsytheCG

open ProofProject

/-- The positive first-harmonic equation in the linearization of (S.6.3),
with the phase and amplitude normalization (S.6.8). The rank-one centre
projector and crossing identity concern the weight-coordinate Jacobian. -/
def PrescribedAugmentedFirstHarmonic : Prop :=
  ∀ (d : RestartFourAlgebraicData), IsRestartFourAlgebraicHopfCertificate d →
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J J' : E →L[ℂ] E) (P : Fin 7 → E →L[ℂ] E) (v : E) (ℓ eₐ : E →L[ℂ] ℂ),
    let ω := d.omegaStar
    let P₀ := supplementDyadic 18100000
    let lam := fourierSpectrumValue ω 2
    let Z := lam • ContinuousLinearMap.id ℂ E - J
    (∑ i, P i) = ContinuousLinearMap.id ℂ E →
    (∀ i, J.comp (P i) = fourierSpectrumValue ω i • P i) →
    (∀ i, (P i).comp J = fourierSpectrumValue ω i • P i) →
    (∀ i, ‖P i‖ ≤ P₀) →
    (∀ x, P 2 x = ℓ x • v) →
    J v = lam • v →
    ℓ v = 1 → eₐ v = 1 →
    (ℓ (J' v)).re = prescribedFourierCrossingSpeed d →
    ∀ y : E,
      ∃! u : E × ℝ × ℝ, eₐ u.1 = 0 ∧
        Z u.1 - (u.2.1 : ℂ) • J' v + ((u.2.2 : ℂ) * Complex.I) • v = y

end ForsytheCG