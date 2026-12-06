module

public import RestartedCG.PrescribedFloquetResolventStatement
public import RestartedCG.FiniteContourSplitStatement

@[expose] public section


open Set Metric NormedSpace

namespace ForsytheCG

/-- Riesz projectors of the actual prescribed monodromy with all four
ranks and no spectrum outside their open disks. -/
def PrescribedFloquetSpectralSplit : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [FiniteDimensional ℂ E] [Nontrivial E],
  ∀ (T ω : ℝ) (J M : E →L[ℂ] E) (Q : Fin 7 → E →L[ℂ] E),
    let M₀ := exp ((T : ℂ) • J)
    let c := fun i ↦ (floquetDiskCentre T i : ℂ)
    let r := floquetDiskRadius
    let X := {z : ℂ | ∀ i, z ∉ ball (c i) (r i)}
    3/2 < T → T < 2 → |T*ω - 2*Real.pi| ≤ 1/2048 →
    (∑ j, Q j) = 1 →
    (∀ j, J * Q j = fourierSpectrumValue ω j • Q j ∧
          Q j * J = fourierSpectrumValue ω j • Q j) →
    (∀ i j, Q i * Q j = if i = j then Q i else 0) →
    (∀ j, Module.finrank ℂ (Q j).toLinearMap.range = 1) →
    (∀ j, ‖Q j‖ ≤ supplementDyadic 18100000) →
    ‖M-M₀‖ < supplementDyadic (-263799978) →
    ∃ R : ℂ → E →L[ℂ] E,
      let P := fun i ↦ normalizedContourIntegral R (c i) (r i)
      ContinuousOn R X ∧
      (∀ z ∈ X, (z • (1 : E →L[ℂ] E)-M)*R z = 1 ∧ R z*(z • (1 : E →L[ℂ] E)-M) = 1 ∧
        ‖R z‖ ≤ supplementDyadic 18100010) ∧
      (∑ i, P i) = 1 ∧ (∀ i, P i * P i = P i ∧ Commute M (P i)) ∧
      (∀ i j, i ≠ j → P i * P j = 0) ∧
      (∀ i, Module.finrank ℂ (P i).toLinearMap.range = ![1,2,3,1] i) ∧
      spectrum ℂ M ⊆ ⋃ i, ball (c i) (r i)

end ForsytheCG
