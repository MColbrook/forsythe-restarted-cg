module

public import ProofProject.SpectralVisibleHopfShootingBranch
public import ProofProject.PeriodicUnitCurveExtension

@[expose] public section


/-!
# Localized selection on the branch

The estimates are valid on a prescribed parameter collar. This file
strengthens the existing Hopf selection by choosing the
nonzero branch member inside any such collar. The selected parameter is
therefore the same displaced parameter used by the exact map.
-/

namespace ProofProject

noncomputable section

open Filter Set

set_option maxHeartbeats 4000000

/-- The nonconstant recovery-visible branch member can be selected with its
physical orbit parameter in any prescribed neighbourhood of the Hopf
parameter. -/
theorem SpectralElevatableHopfConfiguration.exists_nonconstantCenteredPeriodicProfile_in
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {U : Set ℝ} (hU : U ∈ nhds source.parameter) :
    ∃ periodic : SpectralNonconstantCenteredPeriodicProfile source,
      source.parameter +
          (periodic.branch.unknown periodic.amplitude).1.1 ∈ U := by
  obtain ⟨b, hvisible⟩ := source.exists_visibleGenericHopfShootingBranch
  have hperiodic : ∀ᶠ rho in nhdsWithin 0 ({0} : Set ℝ)ᶜ,
      parameterizedShortStepPicardResidualOfContinuous
          (spectralCenteredShootingField source)
          (spectralCenteredShootingField_contDiff_two source).continuous
          (hopfShootingPicardParameters b.v (b.unknown rho, rho),
            b.picardProfile rho) = 0 ∧
        shortStepEndpointEvaluation (b.picardProfile rho) =
          hopfShootingInitial b.v (b.unknown rho, rho) :=
    b.eventually_exact_periodic.filter_mono inf_le_left
  have hcentered : ∀ᶠ rho in nhdsWithin 0 ({0} : Set ℝ)ᶜ,
      ∀ t : UnitTime,
        b.picardProfile rho t =
          (hopfShootingPicardParameters b.v (b.unknown rho, rho)).2 +
          (hopfShootingPicardParameters b.v
            (b.unknown rho, rho)).1.2 •
            ∫ s in (0 : ℝ)..t.1,
              centeredAnalyticHopfField source.hopfFamily
                ((b.unknown rho).1.1,
                  extendUnitCurve (b.picardProfile rho) s) :=
    b.eventually_spectral_centered_picard.filter_mono inf_le_left
  have hdistinct := b.eventually_recovery_phases_distinct hvisible
  have hmuTend : Tendsto (fun rho : ℝ ↦ (b.unknown rho).1.1)
      (nhds 0) (nhds 0) := by
    have hc : Continuous
        (fun w : HopfShootingUnknown (Fin (r + 3) → ℝ) ↦ w.1.1) :=
      continuous_fst.comp continuous_fst
    have h := hc.continuousAt.tendsto.comp b.unknown_tendsto
    change Tendsto
      ((fun w : HopfShootingUnknown (Fin (r + 3) → ℝ) ↦ w.1.1) ∘
        b.unknown) (nhds 0) (nhds 0)
    exact h
  have hparameterTend : Tendsto
      (fun rho : ℝ ↦ source.parameter + (b.unknown rho).1.1)
      (nhds 0) (nhds source.parameter) := by
    simpa only [add_zero] using tendsto_const_nhds.add hmuTend
  have hparameterDomain : ∀ᶠ rho in nhdsWithin 0 ({0} : Set ℝ)ᶜ,
      source.parameter + (b.unknown rho).1.1 ∈ source.parameterDomain :=
    (hparameterTend.eventually source.parameterDomain_mem_nhds).filter_mono
      inf_le_left
  have hparameterU : ∀ᶠ rho in nhdsWithin 0 ({0} : Set ℝ)ᶜ,
      source.parameter + (b.unknown rho).1.1 ∈ U :=
    (hparameterTend.eventually hU).filter_mono inf_le_left
  have hnonzero : ∀ᶠ rho in nhdsWithin 0 ({0} : Set ℝ)ᶜ, rho ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with rho hrho
    simpa only [mem_compl_iff, mem_singleton_iff] using hrho
  obtain ⟨rho, hperiodicAt, hdistinctAt, hcenteredAt, hrho,
      hparameterAt, hparameterUAt⟩ :=
    (hperiodic.and (hdistinct.and (hcentered.and
      (hnonzero.and (hparameterDomain.and hparameterU))))).exists
  let periodic : SpectralNonconstantCenteredPeriodicProfile source :=
    { branch := b
      branch_v_visible := hvisible
      amplitude := rho
      amplitude_ne_zero := hrho
      orbit_parameter_mem := hparameterAt
      exact_periodic := hperiodicAt
      recovery_phases_distinct := hdistinctAt
      centered_picard := hcenteredAt }
  exact ⟨periodic, by simpa only [periodic] using hparameterUAt⟩

/-- The branch member can simultaneously be chosen in a prescribed
parameter collar and with its complete absolute periodic orbit in a
prescribed state neighbourhood. This is the form needed to place inside one fixed positive chart before applying. -/
theorem SpectralElevatableHopfConfiguration.exists_nonconstantCenteredPeriodicProfile_in_tube
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {U : Set ℝ} (hU : U ∈ nhds source.parameter)
    {V : Set (Fin (r + 3) → ℝ)}
    (hV : V ∈ nhds
      (source.germ.equilibrium source.restart_ge_two source.parameter)) :
    ∃ periodic : SpectralNonconstantCenteredPeriodicProfile source,
      source.parameter +
          (periodic.branch.unknown periodic.amplitude).1.1 ∈ U ∧
      0 < (periodic.branch.unknown periodic.amplitude).1.2 ∧
      ∀ t : ℝ,
        source.germ.equilibrium source.restart_ge_two
              (source.parameter +
                (periodic.branch.unknown periodic.amplitude).1.1) +
            periodicUnitCurveExtension
              (periodic.branch.picardProfile periodic.amplitude) t ∈ V := by
  obtain ⟨b, hvisible⟩ := source.exists_visibleGenericHopfShootingBranch
  have hperiodic : ∀ᶠ rho in nhdsWithin 0 ({0} : Set ℝ)ᶜ,
      parameterizedShortStepPicardResidualOfContinuous
          (spectralCenteredShootingField source)
          (spectralCenteredShootingField_contDiff_two source).continuous
          (hopfShootingPicardParameters b.v (b.unknown rho, rho),
            b.picardProfile rho) = 0 ∧
        shortStepEndpointEvaluation (b.picardProfile rho) =
          hopfShootingInitial b.v (b.unknown rho, rho) :=
    b.eventually_exact_periodic.filter_mono inf_le_left
  have hcentered : ∀ᶠ rho in nhdsWithin 0 ({0} : Set ℝ)ᶜ,
      ∀ t : UnitTime,
        b.picardProfile rho t =
          (hopfShootingPicardParameters b.v (b.unknown rho, rho)).2 +
          (hopfShootingPicardParameters b.v
            (b.unknown rho, rho)).1.2 •
            ∫ s in (0 : ℝ)..t.1,
              centeredAnalyticHopfField source.hopfFamily
                ((b.unknown rho).1.1,
                  extendUnitCurve (b.picardProfile rho) s) :=
    b.eventually_spectral_centered_picard.filter_mono inf_le_left
  have hdistinct := b.eventually_recovery_phases_distinct hvisible
  have hmuTend : Tendsto (fun rho : ℝ ↦ (b.unknown rho).1.1)
      (nhds 0) (nhds 0) := by
    have hc : Continuous
        (fun w : HopfShootingUnknown (Fin (r + 3) → ℝ) ↦ w.1.1) :=
      continuous_fst.comp continuous_fst
    have h := hc.continuousAt.tendsto.comp b.unknown_tendsto
    change Tendsto
      ((fun w : HopfShootingUnknown (Fin (r + 3) → ℝ) ↦ w.1.1) ∘
        b.unknown) (nhds 0) (nhds 0)
    exact h
  let qCurve : ℝ → ℝ := fun rho ↦
    source.parameter + (b.unknown rho).1.1
  have hqTend : Tendsto qCurve (nhds 0) (nhds source.parameter) := by
    simpa only [qCurve, add_zero] using tendsto_const_nhds.add hmuTend
  have hparameterDomain : ∀ᶠ rho in nhdsWithin 0 ({0} : Set ℝ)ᶜ,
      qCurve rho ∈ source.parameterDomain :=
    (hqTend.eventually source.parameterDomain_mem_nhds).filter_mono inf_le_left
  have hparameterU : ∀ᶠ rho in nhdsWithin 0 ({0} : Set ℝ)ᶜ,
      qCurve rho ∈ U :=
    (hqTend.eventually hU).filter_mono inf_le_left
  have htimeTend : Tendsto (fun rho : ℝ ↦ (b.unknown rho).1.2)
      (nhds 0) (nhds (hopfBasePeriod b.omega)) := by
    have hc : Continuous
        (fun w : HopfShootingUnknown (Fin (r + 3) → ℝ) ↦ w.1.2) :=
      continuous_snd.comp continuous_fst
    have h := hc.continuousAt.tendsto.comp b.unknown_tendsto
    change Tendsto
      ((fun w : HopfShootingUnknown (Fin (r + 3) → ℝ) ↦ w.1.2) ∘
        b.unknown) (nhds 0) (nhds (hopfBasePeriod b.omega))
    exact h
  have htimeBase : 0 < hopfBasePeriod b.omega := by
    unfold hopfBasePeriod
    exact div_pos (mul_pos (by norm_num) Real.pi_pos) b.omega_pos
  have htimePos : ∀ᶠ rho in nhdsWithin 0 ({0} : Set ℝ)ᶜ,
      0 < (b.unknown rho).1.2 :=
    (htimeTend.eventually (Ioi_mem_nhds htimeBase)).filter_mono inf_le_left
  have hequilibrium : AnalyticAt ℝ
      (source.germ.equilibrium source.restart_ge_two) source.parameter := by
    simpa [source.hopf_parameter, source.hopf_equilibrium_eq] using
      source.hopfFamily.equilibrium_analyticAt
  have heqTend : Tendsto
      (fun rho ↦ source.germ.equilibrium source.restart_ge_two (qCurve rho))
      (nhds 0)
      (nhds (source.germ.equilibrium source.restart_ge_two source.parameter)) :=
    hequilibrium.continuousAt.tendsto.comp hqTend
  have hprofileZero : b.picardProfile 0 = 0 := by
    simp [GenericHopfShootingBranch.picardProfile,
      b.unknown_zero, hopfShootingPicardParameters, hopfShootingInitial]
  have hprofileTend : Tendsto b.picardProfile (nhds 0)
      (nhds (0 : C(UnitTime, Fin (r + 3) → ℝ))) := by
    have h := b.picardProfile_hasDerivAt_harmonic.continuousAt.tendsto
    simpa only [hprofileZero] using h
  obtain ⟨eps, heps, hball⟩ := Metric.mem_nhds_iff.mp hV
  have hhalf : 0 < eps / 2 := half_pos heps
  have heqBall : ∀ᶠ rho in nhds 0,
      source.germ.equilibrium source.restart_ge_two (qCurve rho) ∈
        Metric.ball
          (source.germ.equilibrium source.restart_ge_two source.parameter)
          (eps / 2) :=
    heqTend.eventually (Metric.ball_mem_nhds _ hhalf)
  have hprofileBall : ∀ᶠ rho in nhds 0,
      b.picardProfile rho ∈
        Metric.ball (0 : C(UnitTime, Fin (r + 3) → ℝ)) (eps / 2) :=
    hprofileTend.eventually (Metric.ball_mem_nhds _ hhalf)
  have hnonzero : ∀ᶠ rho in nhdsWithin 0 ({0} : Set ℝ)ᶜ, rho ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with rho hrho
    simpa only [mem_compl_iff, mem_singleton_iff] using hrho
  obtain ⟨rho, hperiodicAt, hdistinctAt, hcenteredAt, hrho,
      hparameterAt, hparameterUAt, htimeAt, heqAt, hprofileAt⟩ :=
    (hperiodic.and (hdistinct.and (hcentered.and
      (hnonzero.and (hparameterDomain.and (hparameterU.and
        (htimePos.and ((heqBall.filter_mono inf_le_left).and
          (hprofileBall.filter_mono inf_le_left))))))))).exists
  let periodic : SpectralNonconstantCenteredPeriodicProfile source :=
    { branch := b
      branch_v_visible := hvisible
      amplitude := rho
      amplitude_ne_zero := hrho
      orbit_parameter_mem := hparameterAt
      exact_periodic := hperiodicAt
      recovery_phases_distinct := hdistinctAt
      centered_picard := hcenteredAt }
  refine ⟨periodic, by simpa only [periodic, qCurve] using hparameterUAt,
    by simpa only [periodic] using htimeAt, ?_⟩
  intro t
  apply hball
  have heqDist : dist
      (source.germ.equilibrium source.restart_ge_two (qCurve rho))
      (source.germ.equilibrium source.restart_ge_two source.parameter) <
        eps / 2 := by
    simpa only [Metric.mem_ball] using heqAt
  have hprofileNorm : ‖b.picardProfile rho‖ < eps / 2 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hprofileAt
  have hpointNorm :
      ‖periodicUnitCurveExtension (b.picardProfile rho) t‖ < eps / 2 := by
    change ‖b.picardProfile rho (unitTimeProj (Int.fract t))‖ < eps / 2
    exact lt_of_le_of_lt
      (ContinuousMap.norm_coe_le_norm (b.picardProfile rho)
        (unitTimeProj (Int.fract t))) hprofileNorm
  have hdist : dist
      (source.germ.equilibrium source.restart_ge_two (qCurve rho) +
        periodicUnitCurveExtension (b.picardProfile rho) t)
      (source.germ.equilibrium source.restart_ge_two source.parameter) < eps := by
    calc
      dist
          (source.germ.equilibrium source.restart_ge_two (qCurve rho) +
            periodicUnitCurveExtension (b.picardProfile rho) t)
          (source.germ.equilibrium source.restart_ge_two source.parameter) ≤
          dist (source.germ.equilibrium source.restart_ge_two (qCurve rho))
              (source.germ.equilibrium source.restart_ge_two source.parameter) +
            ‖periodicUnitCurveExtension (b.picardProfile rho) t‖ := by
              rw [dist_eq_norm, dist_eq_norm]
              rw [show
                source.germ.equilibrium source.restart_ge_two (qCurve rho) +
                      periodicUnitCurveExtension (b.picardProfile rho) t -
                    source.germ.equilibrium source.restart_ge_two
                      source.parameter =
                  (source.germ.equilibrium source.restart_ge_two (qCurve rho) -
                    source.germ.equilibrium source.restart_ge_two
                      source.parameter) +
                    periodicUnitCurveExtension (b.picardProfile rho) t by
                      abel]
              exact norm_add_le _ _
      _ < eps / 2 + eps / 2 := add_lt_add heqDist hpointNorm
      _ = eps := by ring
  simpa only [periodic, qCurve, Metric.mem_ball] using hdist

/-- The shooting branch can always be selected with a positive physical period. -/
theorem SpectralElevatableHopfConfiguration.exists_nonconstantCenteredPeriodicProfile_timeScale_pos
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    ∃ periodic : SpectralNonconstantCenteredPeriodicProfile source,
      0 < (periodic.branch.unknown periodic.amplitude).1.2 := by
  obtain ⟨periodic, _hparameter, htime, _horbit⟩ :=
    source.exists_nonconstantCenteredPeriodicProfile_in_tube
      (U := Set.univ) (V := Set.univ) univ_mem univ_mem
  exact ⟨periodic, htime⟩

end

end ProofProject
