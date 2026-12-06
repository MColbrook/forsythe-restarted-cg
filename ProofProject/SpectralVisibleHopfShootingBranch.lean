module

public import ProofProject.SpectralHopfShootingInvertibility
public import ProofProject.GenericHopfShootingBranchWithBase
public import ProofProject.ShortStepPicardSolution

@[expose] public section


/-!
# Visible local periodic profiles for a configuration

This is the precise output needed before the nonautonomous shadowing argument: the selected generic shooting branch retains an oriented
Hopf vector visible in recovery coordinate zero, its small nonzero profiles
are exact periodic Picard curves, and locally the global shooting field is
the centered source field.
-/

namespace ProofProject

noncomputable section

open Filter Set

set_option maxHeartbeats 4000000

/-- The source configuration has a generic shooting branch whose sine
direction is visible in recovery coordinate zero. -/
theorem SpectralElevatableHopfConfiguration.exists_visibleGenericHopfShootingBranch
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    ∃ b : GenericHopfShootingBranch
        (spectralCenteredShootingField source)
        (spectralCenteredShootingField_contDiff_two source)
        (spectralCenteredShootingField_zero source),
      b.v 0 ≠ 0 := by
  obtain ⟨u, v, hnonzero, hvVisible, hu, hv, hinv⟩ :=
    source.exists_hopfShootingInvertibilityData
  let G := spectralCenteredShootingField source
  let hG := spectralCenteredShootingField_contDiff_two source
  let hface : ∀ mu : ℝ, G (mu, 0) = 0 :=
    spectralCenteredShootingField_zero source
  have huField : fderiv ℝ (fun x : Fin (r + 3) → ℝ ↦ G (0, x)) 0 u =
      -(source.hopfFamily.linearData.frequency • v) := by
    rw [show fderiv ℝ (fun x : Fin (r + 3) → ℝ ↦ G (0, x)) 0 =
      source.hopfFamily.linearData.linearization.toLin'.toContinuousLinearMap by
        simpa only [G] using
          spectralCenteredShootingField_state_fderiv source]
    change source.hopfFamily.linearData.linearization.mulVec u = _
    simpa only [neg_smul] using hu
  have hvField : fderiv ℝ (fun x : Fin (r + 3) → ℝ ↦ G (0, x)) 0 v =
      source.hopfFamily.linearData.frequency • u := by
    rw [show fderiv ℝ (fun x : Fin (r + 3) → ℝ ↦ G (0, x)) 0 =
      source.hopfFamily.linearData.linearization.toLin'.toContinuousLinearMap by
        simpa only [G] using
          spectralCenteredShootingField_state_fderiv source]
    change source.hopfFamily.linearData.linearization.mulVec v = _
    exact hv
  obtain ⟨b, _hbu, hbv, _hbomega⟩ :=
    exists_genericHopfShootingBranch_with_base G hG hface u v
      source.hopfFamily.linearData.frequency
      source.hopfFamily.linearData.frequency_pos huField hvField
      (finitePiDotSL u) (finitePiDotSL v)
      (by simpa only [G, hG, hface] using hinv)
  refine ⟨b, ?_⟩
  rw [hbv]
  exact hvVisible

/-- Coordinate zero distinguishes opposite phases for every sufficiently
small nonzero profile on a visible source branch. -/
theorem GenericHopfShootingBranch.eventually_recovery_phases_distinct
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (b : GenericHopfShootingBranch
      (spectralCenteredShootingField source)
      (spectralCenteredShootingField_contDiff_two source)
      (spectralCenteredShootingField_zero source))
    (hvisible : b.v 0 ≠ 0) :
    ∀ᶠ rho in nhdsWithin 0 ({0} : Set ℝ)ᶜ,
      b.picardProfile rho genericHopfPhaseZero 0 ≠
        b.picardProfile rho genericHopfPhaseHalf 0 := by
  let observable : (Fin (r + 3) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) 0
  have hobservable : observable b.v ≠ 0 := by
    simpa only [observable, ContinuousLinearMap.proj_apply] using hvisible
  simpa only [observable, ContinuousLinearMap.proj_apply] using
    b.eventually_observable_phases_distinct observable hobservable

/-- Along a sufficiently small source branch, the chosen global
representative agrees pointwise on the whole extended profile with the
centered source germ. -/
theorem GenericHopfShootingBranch.eventually_spectral_field_eq_centered
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (b : GenericHopfShootingBranch
      (spectralCenteredShootingField source)
      (spectralCenteredShootingField_contDiff_two source)
      (spectralCenteredShootingField_zero source)) :
    ∀ᶠ rho in nhds 0, ∀ s : ℝ,
      spectralCenteredShootingField source
          ((b.unknown rho).1.1, extendUnitCurve (b.picardProfile rho) s) =
        centeredAnalyticHopfField source.hopfFamily
          ((b.unknown rho).1.1, extendUnitCurve (b.picardProfile rho) s) := by
  have heq := globalCenteredAnalyticHopfField_eventuallyEq source.hopfFamily
  change {p : ℝ × (Fin (r + 3) → ℝ) |
      spectralCenteredShootingField source p =
        centeredAnalyticHopfField source.hopfFamily p} ∈
    nhds ((0 : ℝ), (0 : Fin (r + 3) → ℝ)) at heq
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp heq
  have hmuTend : Tendsto (fun rho : ℝ ↦ (b.unknown rho).1.1)
      (nhds 0) (nhds 0) := by
    have hc : Continuous
        (fun w : HopfShootingUnknown (Fin (r + 3) → ℝ) ↦ w.1.1) :=
      continuous_fst.comp continuous_fst
    have h := hc.continuousAt.tendsto.comp b.unknown_tendsto
    change Tendsto
      ((fun w : HopfShootingUnknown (Fin (r + 3) → ℝ) ↦ w.1.1) ∘ b.unknown)
      (nhds 0) (nhds 0)
    exact h
  have hprofileZero : b.picardProfile 0 = 0 := by
    simp [GenericHopfShootingBranch.picardProfile,
      b.unknown_zero, hopfShootingPicardParameters, hopfShootingInitial]
  have hprofileTend : Tendsto b.picardProfile (nhds 0)
      (nhds (0 : C(UnitTime, Fin (r + 3) → ℝ))) := by
    have h := b.picardProfile_hasDerivAt_harmonic.continuousAt.tendsto
    simpa only [hprofileZero] using h
  obtain ⟨eps, heps, hball⟩ := Metric.mem_nhds_iff.mp hV
  have hprofileBall : ∀ᶠ rho in nhds 0,
      b.picardProfile rho ∈
        Metric.ball (0 : C(UnitTime, Fin (r + 3) → ℝ)) eps :=
    hprofileTend.eventually (Metric.ball_mem_nhds _ heps)
  filter_upwards [hmuTend.eventually hU, hprofileBall]
    with rho hmu hz s
  have hcurveNorm : ‖b.picardProfile rho‖ < eps := by
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hpointNorm :
      ‖extendUnitCurve (b.picardProfile rho) s‖ < eps := by
    change ‖b.picardProfile rho (unitTimeProj s)‖ < eps
    exact lt_of_le_of_lt
      (ContinuousMap.norm_coe_le_norm (b.picardProfile rho) (unitTimeProj s))
      hcurveNorm
  have hstateMem : extendUnitCurve (b.picardProfile rho) s ∈ V := by
    apply hball
    simpa [Metric.mem_ball, dist_eq_norm] using hpointNorm
  exact hUV ⟨hmu, hstateMem⟩

/-- The selected profiles solve the integral equation for the centered source field, not merely for its chosen global germ extension. -/
theorem GenericHopfShootingBranch.eventually_spectral_centered_picard
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (b : GenericHopfShootingBranch
      (spectralCenteredShootingField source)
      (spectralCenteredShootingField_contDiff_two source)
      (spectralCenteredShootingField_zero source)) :
    ∀ᶠ rho in nhds 0, ∀ t : UnitTime,
      b.picardProfile rho t =
        (hopfShootingPicardParameters b.v (b.unknown rho, rho)).2 +
        (hopfShootingPicardParameters b.v (b.unknown rho, rho)).1.2 •
          ∫ s in (0 : ℝ)..t.1,
            centeredAnalyticHopfField source.hopfFamily
              ((b.unknown rho).1.1,
                extendUnitCurve (b.picardProfile rho) s) := by
  let G := spectralCenteredShootingField source
  let hG := spectralCenteredShootingField_contDiff_two source
  have hagree := b.eventually_spectral_field_eq_centered
  filter_upwards [b.eventually_exact_periodic, hagree]
    with rho hperiodic heq t
  let p := hopfShootingPicardParameters b.v (b.unknown rho, rho)
  have hglobal :=
    (parameterizedShortStepPicardResidual_eq_zero_iff
      G hG.continuous p.1.1 p.1.2 p.2 (b.picardProfile rho)).1
      (by simpa only [G, hG, p,
        GenericHopfShootingBranch.picardProfile] using hperiodic.1) t
  calc
    b.picardProfile rho t = p.2 + p.1.2 •
        ∫ s in (0 : ℝ)..t.1,
          G (p.1.1, extendUnitCurve (b.picardProfile rho) s) := hglobal
    _ = p.2 + p.1.2 •
        ∫ s in (0 : ℝ)..t.1,
          centeredAnalyticHopfField source.hopfFamily
            ((b.unknown rho).1.1,
              extendUnitCurve (b.picardProfile rho) s) := by
      have hmu : p.1.1 = (b.unknown rho).1.1 := by rfl
      congr 2
      apply intervalIntegral.integral_congr
      intro s _hs
      rw [hmu]
      exact heq s
    _ = _ := by rfl

/-- A single nonzero member of the branch, retaining exactly the data
needed at the entrance to the nonautonomous shadowing argument. -/
structure SpectralNonconstantCenteredPeriodicProfile
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) where
  branch : GenericHopfShootingBranch
    (spectralCenteredShootingField source)
    (spectralCenteredShootingField_contDiff_two source)
    (spectralCenteredShootingField_zero source)
  branch_v_visible : branch.v 0 ≠ 0
  amplitude : ℝ
  amplitude_ne_zero : amplitude ≠ 0
  orbit_parameter_mem :
    source.parameter + (branch.unknown amplitude).1.1 ∈
      source.parameterDomain
  exact_periodic :
    parameterizedShortStepPicardResidualOfContinuous
        (spectralCenteredShootingField source)
        (spectralCenteredShootingField_contDiff_two source).continuous
        (hopfShootingPicardParameters branch.v
          (branch.unknown amplitude, amplitude),
          branch.picardProfile amplitude) = 0 ∧
      shortStepEndpointEvaluation (branch.picardProfile amplitude) =
        hopfShootingInitial branch.v
          (branch.unknown amplitude, amplitude)
  recovery_phases_distinct :
    branch.picardProfile amplitude genericHopfPhaseZero 0 ≠
      branch.picardProfile amplitude genericHopfPhaseHalf 0
  centered_picard : ∀ t : UnitTime,
    branch.picardProfile amplitude t =
      (hopfShootingPicardParameters branch.v
        (branch.unknown amplitude, amplitude)).2 +
      (hopfShootingPicardParameters branch.v
        (branch.unknown amplitude, amplitude)).1.2 •
        ∫ s in (0 : ℝ)..t.1,
          centeredAnalyticHopfField source.hopfFamily
            ((branch.unknown amplitude).1.1,
              extendUnitCurve (branch.picardProfile amplitude) s)

/-- Every configuration has a concrete nonzero,
recovery-visible, exact periodic profile for its centered field. -/
theorem SpectralElevatableHopfConfiguration.exists_nonconstantCenteredPeriodicProfile
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    Nonempty (SpectralNonconstantCenteredPeriodicProfile source) := by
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
          (hopfShootingPicardParameters b.v (b.unknown rho, rho)).1.2 •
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
      ((fun w : HopfShootingUnknown (Fin (r + 3) → ℝ) ↦ w.1.1) ∘ b.unknown)
      (nhds 0) (nhds 0)
    exact h
  have hparameterTend : Tendsto
      (fun rho : ℝ ↦ source.parameter + (b.unknown rho).1.1)
      (nhds 0) (nhds source.parameter) := by
    simpa only [add_zero] using tendsto_const_nhds.add hmuTend
  have hparameter : ∀ᶠ rho in nhdsWithin 0 ({0} : Set ℝ)ᶜ,
      source.parameter + (b.unknown rho).1.1 ∈ source.parameterDomain :=
    (hparameterTend.eventually source.parameterDomain_mem_nhds).filter_mono
      inf_le_left
  have hnonzero : ∀ᶠ rho in nhdsWithin 0 ({0} : Set ℝ)ᶜ, rho ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with rho hrho
    simpa only [mem_compl_iff, mem_singleton_iff] using hrho
  obtain ⟨rho, hperiodicAt, hdistinctAt, hcenteredAt, hrho,
      hparameterAt⟩ :=
    (hperiodic.and
      (hdistinct.and (hcentered.and (hnonzero.and hparameter)))).exists
  exact ⟨{
    branch := b
    branch_v_visible := hvisible
    amplitude := rho
    amplitude_ne_zero := hrho
    orbit_parameter_mem := hparameterAt
    exact_periodic := hperiodicAt
    recovery_phases_distinct := hdistinctAt
    centered_picard := hcenteredAt }⟩

end

end ProofProject
