module

public import RestartedCG.QuarticExamplePeriodicParsevalStatement

@[expose] public section


namespace ForsytheCG

/-- The real part of the first angular Fourier coefficient is the
normalized cosine integral of the physical-time observation used in S.8. -/
def PrescribedPhysicalCosineAmplitude : Prop :=
  ∀ (A : PrescribedPeriodCircle → ℝ) (Ω ε : ℝ),
    Continuous A → 0 < Ω →
    fourierCoeff (fun θ ↦ (A θ : ℂ)) 1 = (ε : ℂ) →
    let T := 2 * Real.pi / Ω
    let a := fun t : ℝ ↦ A ((Ω * t : ℝ) : PrescribedPeriodCircle)
    (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), a (T * θ / (2 * Real.pi)) * Real.cos θ) = ε

end ForsytheCG
