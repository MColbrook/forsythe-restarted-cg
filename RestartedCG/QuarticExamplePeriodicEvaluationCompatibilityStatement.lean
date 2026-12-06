module

public import RestartedCG.QuarticExamplePeriodicEvaluationStatement
public import RestartedCG.QuarticExampleUniformCoefficientsStatement

@[expose] public section


namespace ForsytheCG

/-- The synthesis of a normalized real coefficient sequence has the
prescribed Fourier coefficients, is fixed by the real structure, and
retains the a-coordinate gauge at the first mode. -/
def PrescribedPeriodicEvaluationCompatibility : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E],
    ∀ (κ : E →L[ℝ] E) (a : E →L[ℝ] ℂ),
    (∀ (z : ℂ) (x : E), κ (z • x) = star z • κ x) →
    let X := (realPeriodicFirstMode κ a).ker
    ∀ (f : X) (F : C(PrescribedPeriodCircle, E)),
    HasSum (prescribedH1Harmonic (f.val.val)) F →
    (∀ θ : PrescribedPeriodCircle, κ (F θ) = F θ) ∧
    (∀ k : ℤ, fourierCoeff F k = periodicDecodedCoefficient periodicH1Weight (f.val.val) k) ∧
    a (fourierCoeff F 1) = 0

end ForsytheCG
