module

public import ProofProject.Definitions
public import RestartedCG.SupplementDyadicStatement

@[expose] public section


open scoped BigOperators Classical

namespace ForsytheCG

open ProofProject

def fourierSpectrumReal : Fin 7 → ℝ := ![-1, 2, 0, 0, 1, 1, 1]
def fourierSpectrumImaginary : Fin 7 → ℝ := ![0, 0, 1, -1, 0, 1, -1]

def fourierSpectrumValue (ω : ℝ) (j : Fin 7) : ℂ :=
  ⟨fourierSpectrumReal j, fourierSpectrumImaginary j * ω⟩

def fourierModeValue (ω : ℝ) (k : ℤ) : ℂ :=
  ⟨0, (k : ℝ) * ω⟩

def fourierNonresonant (k : ℤ) : Prop := k = 0 ∨ 2 ≤ |(k : ℝ)|

/-- Separation of the seven eigenvalues at the quartic crossing from each
other and from the Fourier modes with k = 0 or |k| ≥ 2. -/
def PrescribedFourierSpectrumBounds : Prop :=
  ∀ (d : RestartFourAlgebraicData), IsRestartFourAlgebraicHopfCertificate d →
    let ω := d.omegaStar
    (∀ i, ‖fourierSpectrumValue ω i‖ < 5) ∧
    (∀ i j, i ≠ j → 1 ≤ ‖fourierSpectrumValue ω i - fourierSpectrumValue ω j‖) ∧
    (∀ k, fourierNonresonant k → ∀ j,
      1 + |(k : ℝ)| ≤ ‖fourierModeValue ω k - fourierSpectrumValue ω j‖)

noncomputable def fourierResolvent {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ω : ℝ) (P : Fin 7 → E →L[ℂ] E) (k : ℤ) : E →L[ℂ] E :=
  if fourierNonresonant k then
    ∑ i, (fourierModeValue ω k - fourierSpectrumValue ω i)⁻¹ • P i
  else 0

/-- The nonresonant Fourier inverse and its coefficient bound in the L² and H¹ Parseval norms. The
spectral projectors and their norm estimates refer to the seven-dimensional operator in weight
coordinates. -/
def PrescribedFourierResolvent : Prop :=
  ∀ (d : RestartFourAlgebraicData), IsRestartFourAlgebraicHopfCertificate d →
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J : E →L[ℂ] E) (P : Fin 7 → E →L[ℂ] E),
    let ω := d.omegaStar
    let P₀ := supplementDyadic 18100000
    let Z := fun k : ℤ ↦ fourierModeValue ω k • ContinuousLinearMap.id ℂ E - J
    let R := fourierResolvent ω P
    (∑ i, P i) = ContinuousLinearMap.id ℂ E →
    (∀ i, J.comp (P i) = fourierSpectrumValue ω i • P i) →
    (∀ i, (P i).comp J = fourierSpectrumValue ω i • P i) →
    (∀ i, ‖P i‖ ≤ P₀) →
    (∀ k, fourierNonresonant k →
      ‖R k‖ ≤ 7 * P₀ / (1 + |(k : ℝ)|) ∧
      ∀ y, Z k (R k y) = y ∧ R k (Z k y) = y) ∧
    (∀ y : ℤ → E, Summable (fun k ↦ ‖y k‖ ^ 2) →
      Summable (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) * ‖R k (y k)‖ ^ 2) ∧
      (2 * Real.pi) * (∑' k : ℤ, (1 + (k : ℝ) ^ 2) * ‖R k (y k)‖ ^ 2) ≤
        (7 * P₀) ^ 2 * ((2 * Real.pi) * ∑' k : ℤ, ‖y k‖ ^ 2))

noncomputable def prescribedFourierCrossingSpeed (d : RestartFourAlgebraicData) : ℝ :=
  -deriv (restartFourHopfFunctional d) d.qStar / (1 + 4 * d.omegaStar ^ 2)

/-- The two real rows of the augmented first-harmonic block (S.6.8),
including the estimates on its parameter and frequency corrections. -/
def PrescribedFirstHarmonicParameters : Prop :=
  ∀ (d : RestartFourAlgebraicData), IsRestartFourAlgebraicHopfCertificate d →
    ∀ (imagSlope : ℝ) (y : ℂ),
      let b := prescribedFourierCrossingSpeed d
      ∃! u : ℝ × ℝ,
        -b * u.1 = y.re ∧ -imagSlope * u.1 + u.2 = y.im ∧
        |u.1| ≤ ‖y‖ ∧ |u.2| ≤ (1 + |imagSlope|) * ‖y‖

end ForsytheCG
