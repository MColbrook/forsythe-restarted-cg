module

public import RestartedCG.QuarticExampleWeightedSpectralBasisStatement
public import RestartedCG.QuarticExampleProjectorStatement

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open ProofProject

/-- The seven polynomial expressions are the rank-one projectors of the
weight-coordinate Jacobian, with the normalized first Hopf coefficient. -/
def PrescribedWeightedSpectralProjectors : Prop :=
  ∀ d : RestartFourAlgebraicData, IsRestartFourAlgebraicHopfCertificate d →
    ∀ (L : PrescribedComplexState ≃L[ℂ] PrescribedComplexState)
      (J : PrescribedComplexState →L[ℂ] PrescribedComplexState),
    let lam := fourierSpectrumValue d.omegaStar
    let P := prescribedPolynomialProjector d.omegaStar J
    (∀ x, J (L x) = L (prescribedScalarJacobian d d.qStar x)) →
    (∀ x, WithLp.ofLp (L x) 0 = WithLp.ofLp x 0) →
    ‖J‖ ≤ supplementDyadic 3000010 →
    ∃ (b : Module.Basis (Fin 7) ℂ PrescribedComplexState)
      (ell : Fin 7 → PrescribedComplexState →L[ℂ] ℂ),
      WithLp.ofLp (b 2) 0 = 1 ∧
      (∀ i j, ell i (b j) = if i = j then 1 else 0) ∧
      (∀ i x, P i x = ell i x • b i) ∧
      (∑ i, P i) = ContinuousLinearMap.id ℂ PrescribedComplexState ∧
      (∀ i, J.comp (P i) = lam i • P i) ∧
      (∀ i, (P i).comp J = lam i • P i) ∧
      (∀ i x, ell i (J x) = lam i * ell i x) ∧
      (∀ i, ‖P i‖ < supplementDyadic 18100000)

end ForsytheCG
