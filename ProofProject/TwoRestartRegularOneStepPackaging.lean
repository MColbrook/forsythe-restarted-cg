module

public import ProofProject.TwoRestartRegularConfiguration
public import ProofProject.SpectralPositiveHopfCoprime

@[expose] public section


/-!
# Regular packaging for a selected successor

Once the actual successor carrier has been assembled at the localized
positive Hopf point, its regular fields follow from the source collar
and the exact elevation identities. This isolates that algebraic packaging
from the actual-quadratic and characteristic construction.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

/-- The localized positive Hopf selector can be forced to remain in the
complete incoming regular collar. -/
theorem TwoRestartRegularHopfConfiguration.exists_regularPositiveHopfElevationPoint
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    ∃ point : SpectralPositiveHopfElevationPoint configuration.source,
      point.parameter ∈ configuration.regularParameterSet :=
  configuration.source.exists_positiveHopfElevationPoint_in
    configuration.regularParameterSet_mem_nhds

/-- Package an constructed successor as a regular one-step. The displaced point must have been selected inside the incoming
regular collar; no regularity at a merely nearby unspecified point is used. -/
def TwoRestartRegularHopfOneStep.of_selectedPoint
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    (point : SpectralPositiveHopfElevationPoint configuration.source)
    (hregular : point.parameter ∈ configuration.regularParameterSet)
    (step : SpectralElevatableHopfOneStep configuration.source)
    (hparameter : step.target.parameter = point.parameter)
    (hdistance : step.distance = point.epsilon⁻¹) :
    TwoRestartRegularHopfOneStep configuration := by
  have hPAt := step.P_eventuallyEq.self_of_nhds
  have hQAt := step.Q_eventuallyEq.self_of_nhds
  have hP : step.target.P step.target.parameter =
      oneStepElevatedP point.epsilon⁻¹
        (configuration.source.P point.parameter) := by
    simpa [hparameter, hdistance] using hPAt
  have hQ : step.target.Q step.target.parameter =
      oneStepElevatedQ point.epsilon⁻¹
        (configuration.source.Q point.parameter) := by
    simpa [hparameter, hdistance] using hQAt
  have hR : point.epsilon⁻¹ ≠ 0 :=
    inv_ne_zero point.epsilon_pos.ne'
  have hRone : point.epsilon⁻¹ + 1 ≠ 0 := by
    have hRpos : 0 < point.epsilon⁻¹ := inv_pos.mpr point.epsilon_pos
    linarith
  refine
    { step := step
      target_phase_coprime := ?_
      target_P_eval_zero_ne := ?_
      target_Q_eval_zero_ne := ?_ }
  · rw [hP, hQ]
    exact point.elevated_coprime hregular.2.1
  · rw [hP]
    exact oneStepElevatedP_eval_zero_ne hR hregular.2.2.1
  · rw [hQ]
    exact oneStepElevatedQ_eval_zero_ne hRone hregular.2.2.2

end

end ProofProject
