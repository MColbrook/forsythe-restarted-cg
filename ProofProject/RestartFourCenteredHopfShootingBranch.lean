module

public import ProofProject.RestartFourHopfShootingAssembly
public import ProofProject.RestartFourCenteredRealHopfBranch
public import ProofProject.FullStepPicardProfileLinearization

@[expose] public section


/-!
# The oriented restart-four Hopf shooting branch

The visible real Hopf pair supplied by the spectral construction may have its
visible zeroth coordinate in either member. A quarter-turn of the real Hopf
plane changes `(u,v)` to `(-v,u)` and therefore makes the second member
visible without changing the spectral functions or their crossing speed.

This module gives that orientation, applies the certified shooting-block
inverse, and invokes amplitude division to obtain a local branch of exact raw
zeros. Near the base point those zeros are exact periodic Picard curves for
the certified auxiliary centered field. That field is the globally extended
germ of the leading family with the two quadratic coefficient functions
`beta` and `qTwo` set to zero; this module does not identify its nonlinear
periodic curves with those of a leading field carrying different quadratic
coefficients.
-/

namespace ProofProject

noncomputable section

open Filter

local notation "RestartFourState" => (Fin 7 → ℝ)

/-- A differentiable real Hopf branch oriented so that the shooting
amplitude direction `v₀` is visible in recovery-root coordinate zero. -/
structure RestartFourOrientedCenteredHopfBranchData
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d) where
  u₀ : RestartFourState
  v₀ : RestartFourState
  base_nonzero : u₀ ≠ 0 ∨ v₀ ≠ 0
  v₀_visible : v₀ 0 ≠ 0
  base_u_equation :
    (restartFourScalarJacobian d d.qStar).mulVec u₀ =
      (-d.omegaStar) • v₀
  base_v_equation :
    (restartFourScalarJacobian d d.qStar).mulVec v₀ =
      d.omegaStar • u₀
  sigma : ℝ → ℝ
  omega : ℝ → ℝ
  u : ℝ → RestartFourState
  v : ℝ → RestartFourState
  dsigma : ℝ
  domega : ℝ
  du : RestartFourState
  dv : RestartFourState
  sigma_zero : sigma 0 = 0
  omega_zero : omega 0 = d.omegaStar
  u_zero : u 0 = u₀
  v_zero : v 0 = v₀
  sigma_hasDerivAt : HasDerivAt sigma dsigma 0
  omega_hasDerivAt : HasDerivAt omega domega 0
  u_hasDerivAt : HasDerivAt u du 0
  v_hasDerivAt : HasDerivAt v dv 0
  u_eventually_eigenpair : ∀ᶠ mu in nhds 0,
    restartFourGlobalCenteredStateOperatorFamily d hd mu (u mu) =
      sigma mu • u mu - omega mu • v mu
  v_eventually_eigenpair : ∀ᶠ mu in nhds 0,
    restartFourGlobalCenteredStateOperatorFamily d hd mu (v mu) =
      omega mu • u mu + sigma mu • v mu
  dsigma_eq_crossingSpeed : dsigma = restartFourHopfCrossingSpeed d

/-- Orient any visible centered real Hopf branch by a quarter-turn if its
second base vector is not already visible. -/
theorem restartFour_orient_centeredRealHopfBranchData
    {d : RestartFourAlgebraicData}
    {hd : IsRestartFourAlgebraicHopfCertificate d}
    (b : RestartFourCenteredRealHopfBranchData d hd) :
    Nonempty (RestartFourOrientedCenteredHopfBranchData d hd) := by
  by_cases hvVisible : b.v₀ 0 ≠ 0
  · exact ⟨⟨b.u₀, b.v₀, b.base_nonzero, hvVisible,
      b.base_u_equation, b.base_v_equation,
      b.sigma, b.omega, b.u, b.v, b.dsigma, b.domega, b.du, b.dv,
      b.sigma_zero, b.omega_zero, b.u_zero, b.v_zero,
      b.sigma_hasDerivAt, b.omega_hasDerivAt,
      b.u_hasDerivAt, b.v_hasDerivAt,
      b.u_eventually_eigenpair, b.v_eventually_eigenpair,
      b.dsigma_eq_crossingSpeed⟩⟩
  · have huVisible : b.u₀ 0 ≠ 0 := b.base_visible.resolve_right hvVisible
    have hnonzero : -b.v₀ ≠ 0 ∨ b.u₀ ≠ 0 := by
      right
      intro hu
      exact huVisible (congrFun hu 0)
    have huBase :
        (restartFourScalarJacobian d d.qStar).mulVec (-b.v₀) =
          (-d.omegaStar) • b.u₀ := by
      rw [Matrix.mulVec_neg, b.base_v_equation]
      module
    have hvBase :
        (restartFourScalarJacobian d d.qStar).mulVec b.u₀ =
          d.omegaStar • (-b.v₀) := by
      rw [b.base_u_equation]
      module
    have huEventually : ∀ᶠ mu in nhds 0,
        restartFourGlobalCenteredStateOperatorFamily d hd mu (-b.v mu) =
          b.sigma mu • (-b.v mu) - b.omega mu • b.u mu := by
      filter_upwards [b.v_eventually_eigenpair] with mu hmu
      rw [map_neg, hmu]
      module
    have hvEventually : ∀ᶠ mu in nhds 0,
        restartFourGlobalCenteredStateOperatorFamily d hd mu (b.u mu) =
          b.omega mu • (-b.v mu) + b.sigma mu • b.u mu := by
      filter_upwards [b.u_eventually_eigenpair] with mu hmu
      rw [hmu]
      module
    refine ⟨⟨-b.v₀, b.u₀, hnonzero, huVisible,
      huBase, hvBase, b.sigma, b.omega, (fun mu ↦ -b.v mu), b.u,
      b.dsigma, b.domega, -b.dv, b.du,
      b.sigma_zero, b.omega_zero, ?_, b.u_zero,
      b.sigma_hasDerivAt, b.omega_hasDerivAt,
      b.v_hasDerivAt.neg, b.u_hasDerivAt,
      huEventually, hvEventually, b.dsigma_eq_crossingSpeed⟩⟩
    simpa only using congrArg Neg.neg b.v_zero

/-- Canonical choice of the visible shooting orientation. -/
def restartFourOrientedCenteredHopfBranchData
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    RestartFourOrientedCenteredHopfBranchData d hd :=
  Classical.choice <|
    restartFour_orient_centeredRealHopfBranchData
      (restartFourCenteredRealHopfBranchData d hd)

/-- The restart-four raw shooting equation using the oriented visible
amplitude direction and the two Euclidean Hopf-plane gauges. -/
def restartFourCenteredHopfShootingRaw
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (b : RestartFourOrientedCenteredHopfBranchData d hd) :
    HopfShootingUnknown RestartFourState × ℝ →
      HopfShootingTarget RestartFourState :=
  hopfShootingRaw
    (restartFourCertifiedCenteredField d hd)
    (restartFourCertifiedCenteredField_contDiff_two hd)
    (by simpa only using restartFourCertifiedCenteredField_zero hd 0)
    (hopfBasePeriod d.omegaStar) b.v₀
    (finitePiDotSL b.u₀) (finitePiDotSL b.v₀)

/-- The oriented spectral data discharge the entire certified derivative
inverse for the amplitude-divided shooting equation. -/
theorem restartFour_centeredHopfShooting_dividedDerivative_isInvertible
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (b : RestartFourOrientedCenteredHopfBranchData d hd) :
    (fderiv ℝ
        (amplitudeDividedEquation
          (restartFourCenteredHopfShootingRaw d hd b))
        (0, (((0, hopfBasePeriod d.omegaStar), 0) :
          HopfShootingUnknown RestartFourState)) ∘L
      ContinuousLinearMap.inr ℝ ℝ
        (HopfShootingUnknown RestartFourState)).IsInvertible := by
  apply restartFour_amplitudeDividedHopfShooting_isInvertible_of_branch
    hd b.u₀ b.v₀ b.du b.dv b.sigma b.omega b.u b.v
      b.dsigma b.domega b.base_nonzero b.base_u_equation
      b.base_v_equation b.sigma_hasDerivAt b.omega_hasDerivAt
      b.u_hasDerivAt b.v_hasDerivAt b.sigma_zero b.omega_zero
      b.u_zero b.v_zero b.dsigma_eq_crossingSpeed
  filter_upwards [b.u_eventually_eigenpair, b.v_eventually_eigenpair]
    with mu hu hv
  exact ⟨hu, hv⟩

/-- The divided shooting equation vanishes at the oriented Hopf base. -/
theorem restartFour_centeredHopfShooting_dividedEquation_base
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (b : RestartFourOrientedCenteredHopfBranchData d hd) :
    amplitudeDividedEquation
        (restartFourCenteredHopfShootingRaw d hd b)
        (0, (((0, hopfBasePeriod d.omegaStar), 0) :
          HopfShootingUnknown RestartFourState)) = 0 := by
  unfold restartFourCenteredHopfShootingRaw
  rw [amplitudeDividedEquation_hopfShooting_base]
  have hvKer :=
    (realHopfPair_mem_restartFourHopfKernel
      b.u₀ b.v₀ b.base_u_equation b.base_v_equation).2
  have hvFix : restartFourCertifiedFullReturn d hd b.v₀ = b.v₀ :=
    (restartFourCertifiedFullReturn_fixed_iff_hopfKernel hd b.v₀).2 hvKer
  change
    (restartFourCertifiedFullReturn d hd b.v₀ - b.v₀, (0, 0)) = 0
  rw [hvFix]
  simp

/-- A local amplitude-parametrized shooting branch for the certified
zero-quadratic auxiliary centered field.  Its raw equations vanish
identically near zero, and near the same base it represents exact periodic
Picard curves for that field. -/
structure RestartFourCenteredHopfShootingBranch
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d) where
  spectral : RestartFourOrientedCenteredHopfBranchData d hd
  unknown : ℝ → HopfShootingUnknown RestartFourState
  unknown_zero :
    unknown 0 = ((0, hopfBasePeriod d.omegaStar), 0)
  unknown_contDiffAt : ContDiffAt ℝ 1 unknown 0
  raw_zero : ∀ᶠ r in nhds 0,
    restartFourCenteredHopfShootingRaw d hd spectral (unknown r, r) = 0
  exact_periodic : ∀ᶠ r in nhds 0,
    parameterizedShortStepPicardResidualOfContinuous
        (restartFourCertifiedCenteredField d hd)
        (restartFourCertifiedCenteredField_contDiff_two hd).continuous
        (hopfShootingPicardParameters spectral.v₀ (unknown r, r),
          globalFullStepPicardCurve
            (restartFourCertifiedCenteredField d hd)
            (restartFourCertifiedCenteredField_contDiff_two hd)
            (by simpa only using restartFourCertifiedCenteredField_zero hd 0)
            (hopfBasePeriod d.omegaStar)
            (hopfShootingPicardParameters spectral.v₀ (unknown r, r))) = 0 ∧
      shortStepEndpointEvaluation
          (globalFullStepPicardCurve
            (restartFourCertifiedCenteredField d hd)
            (restartFourCertifiedCenteredField_contDiff_two hd)
            (by simpa only using restartFourCertifiedCenteredField_zero hd 0)
            (hopfBasePeriod d.omegaStar)
            (hopfShootingPicardParameters spectral.v₀ (unknown r, r))) =
        hopfShootingInitial spectral.v₀ (unknown r, r)

/-- The canonical oriented restart-four data produce a local exact
amplitude-parametrized periodic Picard branch. -/
theorem restartFour_exists_centeredHopfShootingBranch
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    Nonempty (RestartFourCenteredHopfShootingBranch d hd) := by
  let b := restartFourOrientedCenteredHopfBranchData d hd
  let G := restartFourCertifiedCenteredField d hd
  let hG : ContDiff ℝ 2 G := restartFourCertifiedCenteredField_contDiff_two hd
  let hzero : G (0, 0) = 0 := by
    simpa only [G] using restartFourCertifiedCenteredField_zero hd 0
  let T := hopfBasePeriod d.omegaStar
  let raw := restartFourCenteredHopfShootingRaw d hd b
  have hraw : ContDiff ℝ 2 raw := by
    exact hopfShootingRaw_contDiff G hG hzero T b.v₀
      (finitePiDotSL b.u₀) (finitePiDotSL b.v₀)
  have hface : ∀ w : HopfShootingUnknown RestartFourState, raw (w, 0) = 0 := by
    intro w
    exact hopfShootingRaw_zeroAmplitude G hG hzero T b.v₀
      (finitePiDotSL b.u₀) (finitePiDotSL b.v₀) w
  have hbase : amplitudeDividedEquation raw
      (0, (((0, T), 0) : HopfShootingUnknown RestartFourState)) = 0 := by
    simpa only [raw, T] using
      restartFour_centeredHopfShooting_dividedEquation_base hd b
  have hinv :
      (fderiv ℝ (amplitudeDividedEquation raw)
          (0, (((0, T), 0) : HopfShootingUnknown RestartFourState)) ∘L
        ContinuousLinearMap.inr ℝ ℝ
          (HopfShootingUnknown RestartFourState)).IsInvertible := by
    simpa only [raw, T] using
      restartFour_centeredHopfShooting_dividedDerivative_isInvertible hd b
  obtain ⟨w, hwZero, hwSmooth, hwRaw⟩ :=
    exists_implicit_raw_zero_branch_of_amplitude_division
      hraw hface hbase hinv
  have hwTend : Tendsto w (nhds 0)
      (nhds (((0, T), 0) : HopfShootingUnknown RestartFourState)) := by
    have h := hwSmooth.continuousAt.tendsto
    simpa only [hwZero] using h
  have hwrTend : Tendsto (fun r : ℝ ↦ (w r, r)) (nhds 0)
      (nhds (((((0, T), 0) : HopfShootingUnknown RestartFourState), 0))) :=
    hwTend.prodMk_nhds tendsto_id
  have hnear := hwrTend.eventually <|
    hopfShootingRaw_zero_eventually_exact_periodic
      G hG hzero T (fun mu ↦ restartFourCertifiedCenteredField_zero hd mu)
      b.v₀ (finitePiDotSL b.u₀) (finitePiDotSL b.v₀)
  have hperiodic : ∀ᶠ r in nhds 0,
      parameterizedShortStepPicardResidualOfContinuous G hG.continuous
          (hopfShootingPicardParameters b.v₀ (w r, r),
            globalFullStepPicardCurve G hG hzero T
              (hopfShootingPicardParameters b.v₀ (w r, r))) = 0 ∧
        shortStepEndpointEvaluation
            (globalFullStepPicardCurve G hG hzero T
              (hopfShootingPicardParameters b.v₀ (w r, r))) =
          hopfShootingInitial b.v₀ (w r, r) := by
    filter_upwards [hwRaw, hnear] with r hr hlocal
    exact hlocal hr
  exact ⟨⟨b, w, by simpa only [T] using hwZero, hwSmooth,
    by simpa only [raw] using hwRaw,
    by simpa only [G, hG, hzero, T] using hperiodic⟩⟩

/-- Canonical choice of the local centered Hopf shooting branch. -/
def restartFourCenteredHopfShootingBranch
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    RestartFourCenteredHopfShootingBranch d hd :=
  Classical.choice (restartFour_exists_centeredHopfShootingBranch hd)

/-- The shooting unknowns tend to the zero-parameter, base-period,
zero-correction point. -/
theorem RestartFourCenteredHopfShootingBranch.unknown_tendsto
    {d : RestartFourAlgebraicData}
    {hd : IsRestartFourAlgebraicHopfCertificate d}
    (b : RestartFourCenteredHopfShootingBranch d hd) :
    Tendsto b.unknown (nhds 0)
      (nhds (((0, hopfBasePeriod d.omegaStar), 0) :
        HopfShootingUnknown RestartFourState)) := by
  have h := b.unknown_contDiffAt.continuousAt.tendsto
  simpa only [b.unknown_zero] using h

/-- The selected full-step Picard profile along the amplitude branch.  This
is a profile for the certified zero-quadratic auxiliary centered field. -/
def RestartFourCenteredHopfShootingBranch.picardProfile
    {d : RestartFourAlgebraicData}
    {hd : IsRestartFourAlgebraicHopfCertificate d}
    (b : RestartFourCenteredHopfShootingBranch d hd) (r : ℝ) :
    C(UnitTime, RestartFourState) :=
  globalFullStepPicardCurve
    (restartFourCertifiedCenteredField d hd)
    (restartFourCertifiedCenteredField_contDiff_two hd)
    (by simpa only using restartFourCertifiedCenteredField_zero hd 0)
    (hopfBasePeriod d.omegaStar)
    (hopfShootingPicardParameters b.spectral.v₀ (b.unknown r, r))

/-- The Picard profile has the harmonic Hopf profile as its exact first
amplitude derivative. -/
theorem RestartFourCenteredHopfShootingBranch.picardProfile_hasDerivAt_harmonic
    {d : RestartFourAlgebraicData}
    {hd : IsRestartFourAlgebraicHopfCertificate d}
    (b : RestartFourCenteredHopfShootingBranch d hd) :
    HasDerivAt b.picardProfile
      (hopfHarmonicUnitTimeCurve b.spectral.u₀ b.spectral.v₀) 0 := by
  let G := restartFourCertifiedCenteredField d hd
  let hG : ContDiff ℝ 2 G := restartFourCertifiedCenteredField_contDiff_two hd
  let hzero : G (0, 0) = 0 := by
    simpa only [G] using restartFourCertifiedCenteredField_zero hd 0
  let T := hopfBasePeriod d.omegaStar
  let w' : HopfShootingUnknown RestartFourState := deriv b.unknown 0
  have hw : HasDerivAt b.unknown w' 0 :=
    b.unknown_contDiffAt.differentiableAt (by norm_num) |>.hasDerivAt
  let fstCLM : HopfShootingUnknown RestartFourState →L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearMap.fst ℝ (ℝ × ℝ) RestartFourState
  have hmh : HasDerivAt (fun r : ℝ ↦ (b.unknown r).1) w'.1 0 := by
    have h := fstCLM.hasFDerivAt.comp_hasDerivAt 0 hw
    change HasDerivAt (fun r : ℝ ↦ fstCLM (b.unknown r)) (fstCLM w') 0
    exact h
  let sndCLM : HopfShootingUnknown RestartFourState →L[ℝ] RestartFourState :=
    ContinuousLinearMap.snd ℝ (ℝ × ℝ) RestartFourState
  have hy : HasDerivAt (fun r : ℝ ↦ (b.unknown r).2) w'.2 0 := by
    have h := sndCLM.hasFDerivAt.comp_hasDerivAt 0 hw
    change HasDerivAt (fun r : ℝ ↦ sndCLM (b.unknown r)) (sndCLM w') 0
    exact h
  have hvy : HasDerivAt
      (fun r : ℝ ↦ b.spectral.v₀ + (b.unknown r).2) w'.2 0 := by
    exact hy.const_add b.spectral.v₀
  have hinitial : HasDerivAt
      (fun r : ℝ ↦ r • (b.spectral.v₀ + (b.unknown r).2))
      b.spectral.v₀ 0 := by
    apply hasDerivAt_pi.2
    intro i
    have hyi := hasDerivAt_pi.1 hy i
    have hsum := hyi.const_add (b.spectral.v₀ i)
    have hmul := (hasDerivAt_id (x := (0 : ℝ))).mul hsum
    convert! hmul using 1 <;>
      simp [Pi.smul_apply, smul_eq_mul, b.unknown_zero]
  have hp : HasDerivAt
      (fun r : ℝ ↦ hopfShootingPicardParameters b.spectral.v₀
        (b.unknown r, r)) (w'.1, b.spectral.v₀) 0 := by
    simpa only [hopfShootingPicardParameters, hopfShootingInitial] using
      hmh.prodMk hinitial
  have hpzero :
      hopfShootingPicardParameters b.spectral.v₀ (b.unknown 0, 0) =
        (((0, T), 0) : ShortStepParameters RestartFourState) := by
    simp [b.unknown_zero, T, hopfShootingPicardParameters,
      hopfShootingInitial]
  let A : RestartFourState →L[ℝ] RestartFourState :=
    fderiv ℝ (fun x : RestartFourState ↦ G (0, x)) 0
  have hu : A b.spectral.u₀ = -(d.omegaStar • b.spectral.v₀) := by
    rw [show A =
      (Module.End.toContinuousLinearMap RestartFourState)
        (restartFourScalarJacobian d d.qStar).toLin' by
      simpa only [A, G] using restartFourCertifiedCenteredField_state_fderiv hd]
    change (restartFourScalarJacobian d d.qStar).mulVec b.spectral.u₀ = _
    simpa only [neg_smul] using b.spectral.base_u_equation
  have hv : A b.spectral.v₀ = d.omegaStar • b.spectral.u₀ := by
    rw [show A =
      (Module.End.toContinuousLinearMap RestartFourState)
        (restartFourScalarJacobian d d.qStar).toLin' by
      simpa only [A, G] using restartFourCertifiedCenteredField_state_fderiv hd]
    change (restartFourScalarJacobian d d.qStar).mulVec b.spectral.v₀ = _
    exact b.spectral.base_v_equation
  have hlinear :
      (1 - T • continuousCurveVolterra A)
          (hopfHarmonicUnitTimeCurve b.spectral.u₀ b.spectral.v₀) =
        ContinuousMap.const UnitTime b.spectral.v₀ := by
    exact hopfHarmonicUnitTimeCurve_linearPicard A
      b.spectral.u₀ b.spectral.v₀ d.omegaStar
      (restartFourOmegaStar_pos hd) hu hv
  change HasDerivAt
    (fun r : ℝ ↦ globalFullStepPicardCurve G hG hzero T
      (hopfShootingPicardParameters b.spectral.v₀ (b.unknown r, r)))
    (hopfHarmonicUnitTimeCurve b.spectral.u₀ b.spectral.v₀) 0
  exact globalFullStepPicardCurve_comp_hasDerivAt_of_linearPicard
    G hG hzero T
    (fun mu ↦ restartFourCertifiedCenteredField_zero hd mu)
    (fun r : ℝ ↦ hopfShootingPicardParameters b.spectral.v₀
      (b.unknown r, r)) w'.1 b.spectral.v₀ hp hpzero
    (hopfHarmonicUnitTimeCurve b.spectral.u₀ b.spectral.v₀)
    (by simpa only [A] using hlinear)

/-- The amplitude-normalized Picard profiles converge, through nonzero
amplitudes, to the explicit harmonic profile in the uniform curve norm. -/
theorem RestartFourCenteredHopfShootingBranch.normalizedPicardProfile_tendsto_harmonic
    {d : RestartFourAlgebraicData}
    {hd : IsRestartFourAlgebraicHopfCertificate d}
    (b : RestartFourCenteredHopfShootingBranch d hd) :
    Tendsto (fun r : ℝ ↦ r⁻¹ • b.picardProfile r)
      (nhdsWithin 0 ({0} : Set ℝ)ᶜ)
      (nhds (hopfHarmonicUnitTimeCurve b.spectral.u₀ b.spectral.v₀)) := by
  have h := b.picardProfile_hasDerivAt_harmonic.tendsto_slope_zero
  have hzero : b.picardProfile 0 = 0 := by
    simp [RestartFourCenteredHopfShootingBranch.picardProfile,
      b.unknown_zero, hopfShootingPicardParameters, hopfShootingInitial]
  simpa only [zero_add, hzero, sub_zero] using h

/-- Phase zero in normalized unit time. -/
def restartFourHopfPhaseZero : UnitTime :=
  ⟨0, by constructor <;> norm_num⟩

/-- The half-period phase in normalized unit time. -/
def restartFourHopfPhaseHalf : UnitTime :=
  ⟨1 / 2, by constructor <;> norm_num⟩

/-- The oriented harmonic profile has distinct recovery-root coordinate zero
at phase zero and at the half-period phase. -/
theorem RestartFourCenteredHopfShootingBranch.harmonic_phaseZero_ne_phaseHalf
    {d : RestartFourAlgebraicData}
    {hd : IsRestartFourAlgebraicHopfCertificate d}
    (b : RestartFourCenteredHopfShootingBranch d hd) :
    (hopfHarmonicUnitTimeCurve b.spectral.u₀ b.spectral.v₀
        restartFourHopfPhaseZero) 0 ≠
      (hopfHarmonicUnitTimeCurve b.spectral.u₀ b.spectral.v₀
        restartFourHopfPhaseHalf) 0 := by
  intro heq
  apply b.spectral.v₀_visible
  have hangle : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
  simp only [hopfHarmonicUnitTimeCurve_apply, hopfHarmonicRealCurve,
    restartFourHopfPhaseZero, restartFourHopfPhaseHalf,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul] at heq
  rw [show 2 * Real.pi * (0 : ℝ) = 0 by ring,
    hangle, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi] at heq
  norm_num at heq ⊢
  linarith

/-- For every sufficiently small nonzero amplitude, the normalized selected
profile retains the distinct phase-zero and half-period recovery
coordinates of its harmonic limit. -/
theorem RestartFourCenteredHopfShootingBranch.eventually_normalizedProfile_phases_distinct
    {d : RestartFourAlgebraicData}
    {hd : IsRestartFourAlgebraicHopfCertificate d}
    (b : RestartFourCenteredHopfShootingBranch d hd) :
    ∀ᶠ r in nhdsWithin 0 ({0} : Set ℝ)ᶜ,
      (r⁻¹ • b.picardProfile r) restartFourHopfPhaseZero 0 ≠
        (r⁻¹ • b.picardProfile r) restartFourHopfPhaseHalf 0 := by
  let evalZero : C(UnitTime, RestartFourState) → ℝ :=
    fun z ↦ z restartFourHopfPhaseZero 0
  let evalHalf : C(UnitTime, RestartFourState) → ℝ :=
    fun z ↦ z restartFourHopfPhaseHalf 0
  have hevalZero : Continuous evalZero := by
    dsimp only [evalZero]
    fun_prop
  have hevalHalf : Continuous evalHalf := by
    dsimp only [evalHalf]
    fun_prop
  have hzero := hevalZero.continuousAt.tendsto.comp
    b.normalizedPicardProfile_tendsto_harmonic
  have hhalf := hevalHalf.continuousAt.tendsto.comp
    b.normalizedPicardProfile_tendsto_harmonic
  have hdiff : Tendsto
      (fun r : ℝ ↦
        (r⁻¹ • b.picardProfile r) restartFourHopfPhaseZero 0 -
          (r⁻¹ • b.picardProfile r) restartFourHopfPhaseHalf 0)
      (nhdsWithin 0 ({0} : Set ℝ)ᶜ)
      (nhds
        ((hopfHarmonicUnitTimeCurve b.spectral.u₀ b.spectral.v₀
            restartFourHopfPhaseZero) 0 -
          (hopfHarmonicUnitTimeCurve b.spectral.u₀ b.spectral.v₀
            restartFourHopfPhaseHalf) 0)) := by
    simpa only [evalZero, evalHalf, Function.comp_apply] using hzero.sub hhalf
  have hlimitNe :
      (hopfHarmonicUnitTimeCurve b.spectral.u₀ b.spectral.v₀
          restartFourHopfPhaseZero) 0 -
        (hopfHarmonicUnitTimeCurve b.spectral.u₀ b.spectral.v₀
          restartFourHopfPhaseHalf) 0 ≠ 0 :=
    sub_ne_zero.mpr b.harmonic_phaseZero_ne_phaseHalf
  filter_upwards [hdiff.eventually_ne hlimitNe] with r hr
  exact sub_ne_zero.mp hr

/-- The unnormalized exact Picard profiles themselves have distinct
recovery-root values at those two phases for all sufficiently small nonzero
amplitudes. -/
theorem RestartFourCenteredHopfShootingBranch.eventually_picardProfile_phases_distinct
    {d : RestartFourAlgebraicData}
    {hd : IsRestartFourAlgebraicHopfCertificate d}
    (b : RestartFourCenteredHopfShootingBranch d hd) :
    ∀ᶠ r in nhdsWithin 0 ({0} : Set ℝ)ᶜ,
      b.picardProfile r restartFourHopfPhaseZero 0 ≠
        b.picardProfile r restartFourHopfPhaseHalf 0 := by
  filter_upwards [b.eventually_normalizedProfile_phases_distinct]
    with r hr
  intro heq
  apply hr
  change r⁻¹ * b.picardProfile r restartFourHopfPhaseZero 0 =
    r⁻¹ * b.picardProfile r restartFourHopfPhaseHalf 0
  rw [heq]

/-- Along the oriented branch, the direction before multiplication by the
amplitude retains a nonzero recovery-root coordinate zero. -/
theorem RestartFourCenteredHopfShootingBranch.eventually_visible_direction
    {d : RestartFourAlgebraicData}
    {hd : IsRestartFourAlgebraicHopfCertificate d}
    (b : RestartFourCenteredHopfShootingBranch d hd) :
    ∀ᶠ r in nhds 0, (b.spectral.v₀ + (b.unknown r).2) 0 ≠ 0 := by
  have hyTend : Tendsto (fun r : ℝ ↦ (b.unknown r).2) (nhds 0)
      (nhds (0 : RestartFourState)) := by
    have h := continuous_snd.continuousAt.tendsto.comp b.unknown_tendsto
    change Tendsto (Prod.snd ∘ b.unknown) (nhds 0)
      (nhds (0 : RestartFourState))
    exact h
  have hcoordTend : Tendsto (fun r : ℝ ↦ (b.spectral.v₀ + (b.unknown r).2) 0)
      (nhds 0) (nhds (b.spectral.v₀ 0)) := by
    have heval : Continuous (fun z : RestartFourState ↦ z 0) :=
      continuous_apply 0
    have hadd : Tendsto (fun r : ℝ ↦ b.spectral.v₀ + (b.unknown r).2)
        (nhds 0) (nhds (b.spectral.v₀ + 0)) :=
      tendsto_const_nhds.add hyTend
    change Tendsto
      ((fun z : RestartFourState ↦ z 0) ∘
        fun r : ℝ ↦ b.spectral.v₀ + (b.unknown r).2)
      (nhds 0) (nhds (b.spectral.v₀ 0))
    simpa only [Pi.add_apply, Pi.zero_apply, add_zero] using
      heval.continuousAt.tendsto.comp hadd
  exact hcoordTend.eventually_ne b.spectral.v₀_visible

/-- Every sufficiently small nonzero amplitude on the canonical branch has
nonzero recovery-root coordinate zero in its initial state. -/
theorem RestartFourCenteredHopfShootingBranch.eventually_initial_visible
    {d : RestartFourAlgebraicData}
    {hd : IsRestartFourAlgebraicHopfCertificate d}
    (b : RestartFourCenteredHopfShootingBranch d hd) :
    ∀ᶠ r in nhds 0, r ≠ 0 →
      (hopfShootingInitial b.spectral.v₀ (b.unknown r, r)) 0 ≠ 0 := by
  filter_upwards [b.eventually_visible_direction] with r hvis hr
  simp only [hopfShootingInitial, Pi.smul_apply, smul_eq_mul]
  exact mul_ne_zero hr hvis

end

end ProofProject
