module

public import ProofProject.RestartFourCurrentRescaledRemainderUniformC1
public import ProofProject.SpectralRestartFourActualConfiguration
public import ProofProject.SpectralVisibleHopfShootingBranchLocalized

@[expose] public section


/-!
# Selecting the orbit inside the displaced tube

The actual restart-four carrier has the same parameter and
absolute equilibrium as the current chart. The localized Hopf theorem
therefore selects its nonconstant periodic member inside any prescribed
joint parameter/state collar.
-/

namespace ProofProject

noncomputable section

open Filter Set

local notation "RestartFourState" => (Fin 7 → ℝ)

set_option maxHeartbeats 4000000

/-- The actual carrier retains the certified parameter. -/
theorem restartFourCurrentActualSpectralConfiguration_parameter
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    (restartFourCurrentActualSpectralConfiguration d hd
      halphaInterior).parameter = d.qStar := by
  simp [restartFourCurrentActualSpectralConfiguration]

/-- The carrier built from the current quadratic jet
has the current leading equilibrium family. -/
theorem restartFourCurrentActualSpectralConfiguration_equilibrium
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint)
    (q : ℝ) :
    (restartFourCurrentActualSpectralConfiguration d hd
      halphaInterior).germ.equilibrium (by omega) q =
        restartFourLeadingEquilibrium d q := by
  simp [restartFourCurrentActualSpectralConfiguration,
    restartFourCurrentActualScalarHopfLeadingGerm,
    ScalarHopfLeadingGerm.withQuadratic_equilibrium,
    restartFour_scalarHopfEquilibrium]

/-- A nonzero branch member can be chosen with its displaced
parameter and its complete absolute periodic orbit in arbitrary metric
balls about the certified current base. -/
theorem exists_restartFourCurrent_nonconstantCenteredPeriodicProfile_in_tube
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint)
    {rho : ℝ} (hrho : 0 < rho) :
    let source := restartFourCurrentActualSpectralConfiguration
      d hd halphaInterior
    ∃ periodic : SpectralNonconstantCenteredPeriodicProfile source,
      source.parameter +
          (periodic.branch.unknown periodic.amplitude).1.1 ∈
        Metric.ball d.qStar rho ∧
      0 < (periodic.branch.unknown periodic.amplitude).1.2 ∧
      ∀ t : ℝ,
        source.germ.equilibrium source.restart_ge_two
              (source.parameter +
                (periodic.branch.unknown periodic.amplitude).1.1) +
            periodicUnitCurveExtension
              (periodic.branch.picardProfile periodic.amplitude) t ∈
          Metric.ball (restartFourLeadingEquilibrium d d.qStar) rho := by
  let source := restartFourCurrentActualSpectralConfiguration
    d hd halphaInterior
  have hparameter : source.parameter = d.qStar := by
    exact restartFourCurrentActualSpectralConfiguration_parameter
      hd halphaInterior
  have hequilibrium : source.germ.equilibrium source.restart_ge_two
      source.parameter = restartFourLeadingEquilibrium d d.qStar := by
    rw [hparameter]
    exact restartFourCurrentActualSpectralConfiguration_equilibrium
      hd halphaInterior d.qStar
  have hU : Metric.ball d.qStar rho ∈ nhds source.parameter := by
    rw [hparameter]
    exact Metric.ball_mem_nhds _ hrho
  have hV : Metric.ball (restartFourLeadingEquilibrium d d.qStar) rho ∈
      nhds (source.germ.equilibrium source.restart_ge_two source.parameter) := by
    rw [hequilibrium]
    exact Metric.ball_mem_nhds _ hrho
  obtain ⟨periodic, hq, htime, horbit⟩ :=
    source.exists_nonconstantCenteredPeriodicProfile_in_tube hU hV
  exact ⟨periodic, hq, htime, horbit⟩

end

end ProofProject
