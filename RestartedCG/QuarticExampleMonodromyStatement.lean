module

public import RestartedCG.MonodromyPerturbationStatement
public import RestartedCG.ProjectorExponentialStatement

@[expose] public section


open Set

namespace ForsytheCG

/-- The strict monodromy comparison (S.7.4c) at the dyadic coefficient perturbation, for a
realized comparison spectrum. -/
def PrescribedMonodromyComparison : Prop :=
  ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
    ∀ (J : A) (P : Fin 7 → A) (ω T : ℝ) (E X : ℝ → A),
      0 ≤ T → T < 2 → (∑ i, P i) = 1 →
      (∀ i, J * P i = fourierSpectrumValue ω i • P i) →
      (∀ i j, P i * P j = if i = j then P i else 0) → (∀ i, ‖P i‖ ≤ supplementDyadic 18100000) →
      ContinuousOn E (Icc 0 T) → X 0 = 1 →
      (∀ t ∈ Icc 0 T, HasDerivAt X ((J + E t) * X t) t) →
      (∀ t ∈ Icc 0 T, ‖E t‖ ≤ supplementDyadic (-300000000)) →
      ‖X T - NormedSpace.exp (T • J)‖ <
        4 * supplementDyadic 18100009 ^ 2 * supplementDyadic (-300000000) ∧
      ‖X T - NormedSpace.exp (T • J)‖ < supplementDyadic (-263799978)

end ForsytheCG
