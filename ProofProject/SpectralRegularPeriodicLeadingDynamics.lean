module

public import ProofProject.TwoRestartRegularConfiguration
public import ProofProject.SpectralLeadingUniformTaylorTube
public import ProofProject.SpectralPeriodicOrbitDynamics

@[expose] public section


/-!
# A regular orbit with a uniformly small moving Jacobian

The selected displaced parameter stays on the complete
regular locus, the full physical periodic orbit remains in the fixed
leading-field tube, and its state derivative is uniformly close to the
critical Jacobian used by the Euler dichotomy.
-/

namespace ProofProject

noncomputable section

open Filter Set

local notation "SourceState" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))

set_option maxHeartbeats 1000000 in
/-- A nonzero regular branch member can be selected in a prescribed leading
tube with arbitrarily small state-derivative perturbation. -/
theorem TwoRestartRegularHopfConfiguration.exists_periodicProfile_with_smallDerivative_in_tubes
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    {parameterTube : Set ℝ} {stateTube : Set (SourceState r)}
    (hparameterTube : parameterTube ∈ nhds configuration.source.parameter)
    (hstateTube : stateTube ∈ nhds
      (configuration.source.germ.equilibrium
        configuration.source.restart_ge_two configuration.source.parameter))
    {rho C epsilon : ℝ}
    (hrho : 0 < rho) (hC : 0 ≤ C) (hepsilon : 0 < epsilon)
    (hderiv : ∀ p ∈ Metric.closedBall
          (configuration.source.parameter,
            configuration.source.germ.equilibrium
              configuration.source.restart_ge_two
              configuration.source.parameter) rho,
        ∀ q ∈ Metric.closedBall
          (configuration.source.parameter,
            configuration.source.germ.equilibrium
              configuration.source.restart_ge_two
              configuration.source.parameter) rho,
          ‖fderiv ℝ (spectralLeadingJoint configuration.source) q -
              fderiv ℝ (spectralLeadingJoint configuration.source) p‖ ≤
            C * ‖q - p‖) :
    ∃ periodic : SpectralNonconstantCenteredPeriodicProfile
        configuration.source,
      periodic.orbitParameter ∈ configuration.regularParameterSet ∧
      periodic.orbitParameter ∈ parameterTube ∧
      0 < periodic.orbitTimeScale ∧
      ∀ t : ℝ,
        periodic.physicalOrbitProfile t ∈ stateTube ∧
        (periodic.orbitParameter, periodic.physicalOrbitProfile t) ∈
            Metric.closedBall
              (configuration.source.parameter,
                configuration.source.germ.equilibrium
                  configuration.source.restart_ge_two
                  configuration.source.parameter) rho ∧
        ‖parametricStateFDeriv
              (spectralLeadingJoint configuration.source)
              periodic.orbitParameter (periodic.physicalOrbitProfile t) -
            spectralCriticalJacobianCLM configuration.source‖ <
          epsilon := by
  let source := configuration.source
  let base : ℝ × SourceState r :=
    (source.parameter,
      source.germ.equilibrium source.restart_ge_two source.parameter)
  let collar := min (rho / 2) (epsilon / (2 * (C + 1)))
  have hCplus : 0 < C + 1 := by linarith
  have hcollar : 0 < collar := by
    dsimp [collar]
    positivity
  have hselectedParameterTube :
      configuration.regularParameterSet ∩
          (parameterTube ∩ Metric.ball source.parameter collar) ∈
        nhds source.parameter :=
    inter_mem configuration.regularParameterSet_mem_nhds
      (inter_mem hparameterTube (Metric.ball_mem_nhds _ hcollar))
  have hselectedStateTube :
      stateTube ∩ Metric.ball
          (source.germ.equilibrium source.restart_ge_two source.parameter)
          collar ∈
        nhds (source.germ.equilibrium source.restart_ge_two source.parameter) :=
    inter_mem hstateTube (Metric.ball_mem_nhds _ hcollar)
  obtain ⟨periodic, hparameter, htime, horbit⟩ :=
    source.exists_nonconstantCenteredPeriodicProfile_in_tube
      hselectedParameterTube hselectedStateTube
  refine ⟨periodic, hparameter.1, hparameter.2.1, htime, ?_⟩
  intro t
  have hphysicalTube : periodic.physicalOrbitProfile t ∈ stateTube := by
    simpa only [SpectralNonconstantCenteredPeriodicProfile.physicalOrbitProfile,
      SpectralNonconstantCenteredPeriodicProfile.physicalCenteredProfile,
      SpectralNonconstantCenteredPeriodicProfile.orbitParameter,
      SpectralNonconstantCenteredPeriodicProfile.orbitTimeScale,
      periodicUnitCurveExtensionAtPeriod] using
        (horbit (t / periodic.orbitTimeScale)).1
  have hphysical : periodic.physicalOrbitProfile t ∈
      Metric.ball
        (source.germ.equilibrium source.restart_ge_two source.parameter)
        collar := by
    simpa only [SpectralNonconstantCenteredPeriodicProfile.physicalOrbitProfile,
      SpectralNonconstantCenteredPeriodicProfile.physicalCenteredProfile,
      SpectralNonconstantCenteredPeriodicProfile.orbitParameter,
      SpectralNonconstantCenteredPeriodicProfile.orbitTimeScale,
      periodicUnitCurveExtensionAtPeriod] using
        (horbit (t / periodic.orbitTimeScale)).2
  have hpair : (periodic.orbitParameter,
      periodic.physicalOrbitProfile t) ∈ Metric.ball base collar := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by
      simpa only [Metric.mem_ball,
        SpectralNonconstantCenteredPeriodicProfile.orbitParameter,
        source] using hparameter.2.2,
      by simpa only [Metric.mem_ball, base, source] using hphysical⟩
  have hpairDist : dist
      (periodic.orbitParameter, periodic.physicalOrbitProfile t) base <
        collar := by
    simpa only [Metric.mem_ball] using hpair
  have hcollarRho : collar < rho := by
    have hle : collar ≤ rho / 2 := min_le_left _ _
    linarith
  have hpoint : (periodic.orbitParameter,
      periodic.physicalOrbitProfile t) ∈ Metric.closedBall base rho := by
    rw [Metric.mem_closedBall]
    exact hpairDist.le.trans hcollarRho.le
  refine ⟨hphysicalTube, by simpa only [base, source] using hpoint, ?_⟩
  let point : ℝ × SourceState r :=
    (periodic.orbitParameter, periodic.physicalOrbitProfile t)
  have hbase : base ∈ Metric.closedBall base rho := by
    simp [hrho.le]
  have hfull := hderiv base
    (by simpa only [base, source] using hbase) point
    (by simpa only [point, base, source] using hpoint)
  have hdist : ‖point - base‖ < collar := by
    rw [← dist_eq_norm]
    simpa only [point] using hpairDist
  have hcollarEpsilon : C * collar < epsilon := by
    have hcollarUpper : collar ≤ epsilon / (2 * (C + 1)) :=
      min_le_right _ _
    have hratio : C * (epsilon / (2 * (C + 1))) < epsilon := by
      have hden : 0 < 2 * (C + 1) := by positivity
      rw [show C * (epsilon / (2 * (C + 1))) =
        (C * epsilon) / (2 * (C + 1)) by ring]
      rw [div_lt_iff₀ hden]
      nlinarith
    exact (mul_le_mul_of_nonneg_left hcollarUpper hC).trans_lt hratio
  have hfullLt :
      ‖fderiv ℝ (spectralLeadingJoint source) point -
          fderiv ℝ (spectralLeadingJoint source) base‖ < epsilon := by
    calc
      _ ≤ C * ‖point - base‖ := hfull
      _ ≤ C * collar := mul_le_mul_of_nonneg_left hdist.le hC
      _ < epsilon := hcollarEpsilon
  have hcomp :
      parametricStateFDeriv (spectralLeadingJoint source)
            point.1 point.2 -
          parametricStateFDeriv (spectralLeadingJoint source)
            base.1 base.2 =
        (fderiv ℝ (spectralLeadingJoint source) point -
            fderiv ℝ (spectralLeadingJoint source) base) ∘L
          ContinuousLinearMap.inr ℝ ℝ (SourceState r) := by
    ext v
    simp [parametricStateFDeriv]
  rw [show spectralCriticalJacobianCLM source =
      parametricStateFDeriv (spectralLeadingJoint source)
        base.1 base.2 by
    simpa only [base] using
      source.leading_parametricStateFDeriv_base.symm]
  change ‖parametricStateFDeriv (spectralLeadingJoint source)
      point.1 point.2 -
    parametricStateFDeriv (spectralLeadingJoint source)
      base.1 base.2‖ < epsilon
  rw [hcomp]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt
    (by
      have hinr := ContinuousLinearMap.norm_inr_le_one
        ℝ ℝ (SourceState r)
      calc
        ‖fderiv ℝ (spectralLeadingJoint source) point -
              fderiv ℝ (spectralLeadingJoint source) base‖ *
            ‖ContinuousLinearMap.inr ℝ ℝ (SourceState r)‖ ≤
            ‖fderiv ℝ (spectralLeadingJoint source) point -
              fderiv ℝ (spectralLeadingJoint source) base‖ := by
                simpa only [mul_one] using mul_le_mul_of_nonneg_left hinr
                  (norm_nonneg _)
        _ < epsilon := hfullLt)

/-- Tube-free specialization retained for callers that need only the regular
parameter, leading ball, and small moving derivative. -/
theorem TwoRestartRegularHopfConfiguration.exists_periodicProfile_with_smallDerivative
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    {rho C epsilon : ℝ}
    (hrho : 0 < rho) (hC : 0 ≤ C) (hepsilon : 0 < epsilon)
    (hderiv : ∀ p ∈ Metric.closedBall
          (configuration.source.parameter,
            configuration.source.germ.equilibrium
              configuration.source.restart_ge_two
              configuration.source.parameter) rho,
        ∀ q ∈ Metric.closedBall
          (configuration.source.parameter,
            configuration.source.germ.equilibrium
              configuration.source.restart_ge_two
              configuration.source.parameter) rho,
          ‖fderiv ℝ (spectralLeadingJoint configuration.source) q -
              fderiv ℝ (spectralLeadingJoint configuration.source) p‖ ≤
            C * ‖q - p‖) :
    ∃ periodic : SpectralNonconstantCenteredPeriodicProfile
        configuration.source,
      periodic.orbitParameter ∈ configuration.regularParameterSet ∧
      0 < periodic.orbitTimeScale ∧
      ∀ t : ℝ,
        (periodic.orbitParameter, periodic.physicalOrbitProfile t) ∈
            Metric.closedBall
              (configuration.source.parameter,
                configuration.source.germ.equilibrium
                  configuration.source.restart_ge_two
                  configuration.source.parameter) rho ∧
        ‖parametricStateFDeriv
              (spectralLeadingJoint configuration.source)
              periodic.orbitParameter (periodic.physicalOrbitProfile t) -
            spectralCriticalJacobianCLM configuration.source‖ <
          epsilon := by
  obtain ⟨periodic, hregular, _hparameter, htime, horbit⟩ :=
    configuration.exists_periodicProfile_with_smallDerivative_in_tubes
      (parameterTube := Set.univ) (stateTube := Set.univ)
      univ_mem univ_mem hrho hC hepsilon hderiv
  exact ⟨periodic, hregular, htime, fun t ↦ (horbit t).2⟩

end

end ProofProject
