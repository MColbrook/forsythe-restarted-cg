module

public import RestartedCG.QuarticExampleMonodromyStatement

@[expose] public section


open Set NormedSpace

namespace ForsytheCG

/-- The one-period bound for the exact fundamental solution and its
inverse used in the Floquet change of coordinates. -/
def PrescribedFloquetFundamentalBounds : Prop :=
  ∀ (R : Type) [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R],
    ∀ (J : R) (P : Fin 7 → R) (ω T : ℝ) (E X Y : ℝ → R),
      0 ≤ T → T < 2 → (∑ i, P i) = 1 →
      (∀ i, J * P i = fourierSpectrumValue ω i • P i) →
      (∀ i j, P i * P j = if i = j then P i else 0) →
      (∀ i, ‖P i‖ ≤ supplementDyadic 18100000) →
      ContinuousOn E (Icc 0 T) → X 0 = 1 →
      (∀ t ∈ Icc 0 T, HasDerivAt X ((J + E t) * X t) t) →
      (∀ t ∈ Icc 0 T, ‖E t‖ ≤ supplementDyadic (-300000000)) →
      (∀ t ∈ Icc 0 T, X t * Y t = 1) →
      ∀ t ∈ Icc 0 T, ‖X t‖ + ‖Y t‖ < supplementDyadic 18100010

end ForsytheCG
