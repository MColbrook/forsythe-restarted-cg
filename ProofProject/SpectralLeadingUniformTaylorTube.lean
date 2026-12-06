module

public import ProofProject.AnalyticFDerivLipschitzTube
public import ProofProject.ParametricQuadraticRemainderTube
public import ProofProject.SpectralCriticalEulerSplitting

@[expose] public section


/-!
# Uniform Taylor tubes for every leading field

The estimates are dimension independent. This module extracts their
analytic input directly from an arbitrary retained source configuration and
identifies the state derivative at the Hopf equilibrium with the fixed
critical Jacobian used by the five-block Euler splitting.
-/

namespace ProofProject

noncomputable section

local notation "SourceState" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))

/-- The leading field, with the parameter
and state kept jointly visible. -/
abbrev spectralLeadingJoint {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) :
    ℝ × SourceState r → SourceState r :=
  scalarHopfLeadingField source.restart_ge_two
    source.P source.Q source.C0 source.germ

/-- One closed parameter-state tube controls the full derivative of every
retained leading field. -/
theorem SpectralElevatableHopfConfiguration.exists_leading_uniformTaylorTube
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    ∃ rho C : ℝ, 0 < rho ∧ 0 ≤ C ∧
      (∀ p ∈ Metric.closedBall
          (source.parameter,
            source.germ.equilibrium source.restart_ge_two source.parameter)
          rho,
        AnalyticAt ℝ (spectralLeadingJoint source) p) ∧
      ∀ p ∈ Metric.closedBall
          (source.parameter,
            source.germ.equilibrium source.restart_ge_two source.parameter)
          rho,
        ∀ q ∈ Metric.closedBall
          (source.parameter,
            source.germ.equilibrium source.restart_ge_two source.parameter)
          rho,
          ‖fderiv ℝ (spectralLeadingJoint source) q -
              fderiv ℝ (spectralLeadingJoint source) p‖ ≤
            C * ‖q - p‖ := by
  apply AnalyticAt.exists_fderiv_lipschitz_closedBall
  simpa only [spectralLeadingJoint, source.hopf_parameter,
    source.hopf_equilibrium_eq, source.hopf_field_eq] using
      source.hopfFamily.field_analyticAt

/-- At the centre of that tube, the state derivative is exactly the
critical Jacobian carried by the source's spectral splitting. -/
theorem SpectralElevatableHopfConfiguration.leading_parametricStateFDeriv_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    parametricStateFDeriv (spectralLeadingJoint source)
        source.parameter
        (source.germ.equilibrium source.restart_ge_two source.parameter) =
      spectralCriticalJacobianCLM source := by
  have hanalytic : AnalyticAt ℝ (spectralLeadingJoint source)
      (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter) := by
    simpa only [spectralLeadingJoint, source.hopf_parameter,
      source.hopf_equilibrium_eq, source.hopf_field_eq] using
        source.hopfFamily.field_analyticAt
  have hslice := fderiv_state_slice_eq_parametricStateFDeriv
    hanalytic.differentiableAt
  have hfixed : fderiv ℝ
      (fun z : SourceState r ↦
        spectralLeadingJoint source (source.parameter, z))
      (source.germ.equilibrium source.restart_ge_two source.parameter) =
        spectralCriticalJacobianCLM source := by
    simpa only [spectralLeadingJoint, source.hopf_parameter,
      source.hopf_equilibrium_eq, source.hopf_field_eq,
      spectralCriticalJacobianCLM,
      LinearMap.coe_toContinuousLinearMap'] using
        source.hopfFamily.hasFDerivAt_state.fderiv
  exact hslice.symm.trans hfixed

end

end ProofProject
