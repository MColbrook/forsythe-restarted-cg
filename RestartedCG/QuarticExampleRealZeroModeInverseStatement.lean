module

public import RestartedCG.QuarticExampleAugmentedFourierStatement
public import RestartedCG.PrescribedComplexVectorCoordinatesStatement

@[expose] public section


namespace ForsytheCG

/-- The zero-mode resolvent restricts to the real state space and gives
the inverse of the real Jacobian with the same norm estimate. -/
def PrescribedRealZeroModeInverse : Prop :=
  ∀ (c : PrescribedAugmentedFourierData (PeriodicComplexVector 7))
    (C : PrescribedComplexVectorCoordinates 7)
    (Jr : PeriodicRealVector 7 →L[ℝ] PeriodicRealVector 7),
    (∀ v, c.conjugate v = C.conj v) →
    (∀ x, c.J (C.ofReal x) = C.ofReal (Jr x)) →
    ∃ B : PeriodicRealVector 7 →L[ℝ] PeriodicRealVector 7,
      ‖B‖ ≤ 7 * supplementDyadic 18100000 ∧
      (∀ x, B (Jr x) = x) ∧ (∀ x, Jr (B x) = x) ∧
      (∀ x, C.ofReal (B x) = -(fourierResolvent c.d.omegaStar c.P 0) (C.ofReal x)) ∧
      ∀ x, C.conj (fourierResolvent c.d.omegaStar c.P 0 x) =
        fourierResolvent c.d.omegaStar c.P 0 (C.conj x)

end ForsytheCG
