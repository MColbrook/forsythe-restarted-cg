module

public import RestartedCG.FloquetSpectralLocationsStatement
public import RestartedCG.QuarticExampleContractionsStatement

@[expose] public section


open Set Metric NormedSpace

namespace ForsytheCG

/-- Exterior resolvents for the prescribed monodromy and its exponentially
diagonalized comparison, including the uniform Neumann error. -/
def PrescribedFloquetResolvent : Prop :=
  ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A],
  ∀ (T ω : ℝ) (J M : A) (P : Fin 7 → A),
    let M₀ := exp ((T : ℂ) • J)
    let c := fun i ↦ (floquetDiskCentre T i : ℂ)
    let r := floquetDiskRadius
    let X := {z : ℂ | ∀ i, z ∉ ball (c i) (r i)}
    let C := supplementDyadic 18100009
    3/2 < T → T < 2 → |T*ω - 2*Real.pi| ≤ 1/2048 →
    (∑ j, P j) = 1 →
    (∀ j, J * P j = fourierSpectrumValue ω j • P j ∧
          P j * J = fourierSpectrumValue ω j • P j) →
    (∀ i j, P i * P j = if i = j then P i else 0) →
    (∀ j, ‖P j‖ ≤ supplementDyadic 18100000) →
    ‖M-M₀‖ < supplementDyadic (-263799978) →
    ∃ R₀ R : ℂ → A,
      ContinuousOn R₀ X ∧ ContinuousOn R X ∧
      (∀ z ∈ X, (z • (1 : A) - M₀) * R₀ z = 1 ∧ R₀ z * (z • (1 : A) - M₀) = 1 ∧
        (z • (1 : A) - M) * R z = 1 ∧ R z * (z • (1 : A) - M) = 1 ∧
        ‖R₀ z‖ ≤ C ∧ ‖R z‖ ≤ supplementDyadic 18100010 ∧
        ‖R z-R₀ z‖ ≤ 2*C^2*‖M-M₀‖ ∧ ‖R z-R₀ z‖ < 1)

end ForsytheCG
