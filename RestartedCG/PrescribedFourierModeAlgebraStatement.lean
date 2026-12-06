module

public import RestartedCG.QuarticExampleAugmentedFourierStatement

@[expose] public section


namespace ForsytheCG

noncomputable def prescribedModeCoefficients {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : PrescribedAugmentedFourierData E) (k : ℤ) : E :=
  if k = 1 then c.v else if k = -1 then c.conjugate c.v else 0

noncomputable def prescribedModeDerivative {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (u : ℤ → E) (k : ℤ) : E :=
  ((k : ℂ)*Complex.I) • u k

/-- The physical Fourier operator has the two resonant corrections and
the harmonic profile is in the kernel of the uncorrected operator. -/
def PrescribedFourierModeAlgebra : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (c : PrescribedAugmentedFourierData E),
    (∀ x, c.conjugate (c.Jprime x) = c.Jprime (c.conjugate x)) →
    (∀ k, c.d.omegaStar • prescribedModeDerivative (prescribedModeCoefficients c) k =
      c.J (prescribedModeCoefficients c k)) ∧
    ∀ (h : ℤ → E) (μ ν : ℝ) (k : ℤ),
      c.d.omegaStar • prescribedModeDerivative h k - c.J (h k) -
      μ • c.Jprime (prescribedModeCoefficients c k) +
      ν • prescribedModeDerivative (prescribedModeCoefficients c) k =
      augmentedFourierApply c h μ ν k

end ForsytheCG
