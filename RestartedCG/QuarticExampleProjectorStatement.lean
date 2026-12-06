module

public import RestartedCG.QuarticExampleFourierStatement

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- The polynomial projector in the order of the six eigenvalues other
than j. All its factors are polynomials in the same operator J. -/
noncomputable def prescribedPolynomialProjector {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ω : ℝ) (J : E →L[ℂ] E) (j : Fin 7) : E →L[ℂ] E :=
  (List.ofFn fun i : Fin 6 ↦
    let k := j.succAbove i
    (fourierSpectrumValue ω j - fourierSpectrumValue ω k)⁻¹ •
      (J - fourierSpectrumValue ω k • ContinuousLinearMap.id ℂ E)).prod

/-- The actual projector norm estimate from (S.6.4), starting from the
operator norm of J obtained from the smooth field bound in (S.4.8). -/
def PrescribedFourierProjectorNorm : Prop :=
  ∀ (d : RestartFourAlgebraicData), IsRestartFourAlgebraicHopfCertificate d →
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (J : E →L[ℂ] E),
    ‖J‖ ≤ supplementDyadic 3000010 →
      ∀ j, ‖prescribedPolynomialProjector d.omegaStar J j‖ < supplementDyadic 18100000

end ForsytheCG