module

public import RestartedCG.PrescribedExactPeriodicProfilesStatement

@[expose] public section


open MeasureTheory

namespace ForsytheCG

/-- The normalized Fourier data determine the continuous profiles everywhere and their derivative
representatives almost everywhere. In particular, they determine the Newton operator in real
`L²`. -/
def PrescribedExactPeriodicProfilesUnique : Prop :=
  ∀ (n : ℕ) (C : PrescribedComplexVectorCoordinates n) (F : PrescribedVectorFourier n)
    (c₁ c₂ : PrescribedAugmentedFourierData (PeriodicComplexVector n))
    (a : PeriodicComplexVector n →L[ℝ] ℂ),
    let X := (realPeriodicFirstMode C.conj a).ker
    let Z := PeriodicRealVector n
    ∀ (p₁ p₂ : PrescribedHopfProfiles X Z),
    prescribedModeCoefficients c₁ = prescribedModeCoefficients c₂ →
    PrescribedExactPeriodicProfiles n C F c₁ a p₁ →
    PrescribedExactPeriodicProfiles n C F c₂ a p₂ →
    p₁.mode = p₂.mode ∧ p₁.perturbation = p₂.perturbation ∧
    p₁.modeDerivative =ᵐ[volume] p₂.modeDerivative ∧
    (∀ h, p₁.perturbationDerivative h =ᵐ[volume] p₂.perturbationDerivative h) ∧
    ∀ (G : ℝ → Z → Z) (z : ℝ → Z) (q ω : ℝ) (u : X × ℝ × ℝ) (ε : ℝ),
      prescribedHopfOperator G z q ω p₁ u ε = prescribedHopfOperator G z q ω p₂ u ε

end ForsytheCG
