module

public import RestartedCG.QuarticExampleFourierStatement
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section


namespace ForsytheCG

open ProofProject

abbrev PrescribedComplexState := EuclideanSpace ℂ (Fin 7)

/-- The scalar Jacobian in logarithmic mass perturbations. -/
noncomputable def prescribedScalarJacobian (d : RestartFourAlgebraicData) (q : ℝ) :
    PrescribedComplexState →ₗ[ℂ] PrescribedComplexState :=
  Matrix.toEuclideanLin ((restartFourScalarJacobian d q).map Complex.ofRealHom)

/-- The exact scalar characteristic factorization gives a basis of seven
eigenvectors for the weight-coordinate Jacobian. The intertwiner here
includes the diagonal conversion from logarithmic perturbations to physical
masses before the differential of (S.5.1). The a-coordinate is unchanged. -/
def PrescribedWeightedSpectralBasis : Prop :=
  ∀ d : RestartFourAlgebraicData, IsRestartFourAlgebraicHopfCertificate d →
    ∀ (L : PrescribedComplexState ≃L[ℂ] PrescribedComplexState)
      (J : PrescribedComplexState →L[ℂ] PrescribedComplexState),
    (∀ x, J (L x) = L (prescribedScalarJacobian d d.qStar x)) →
    (∀ x, WithLp.ofLp (L x) 0 = WithLp.ofLp x 0) →
    ∃ b : Module.Basis (Fin 7) ℂ PrescribedComplexState,
      (∀ i, J (b i) = fourierSpectrumValue d.omegaStar i • b i) ∧ WithLp.ofLp (b 2) 0 = 1

end ForsytheCG
