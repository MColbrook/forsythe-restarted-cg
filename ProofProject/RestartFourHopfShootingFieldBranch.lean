module

public import ProofProject.RestartFourHopfShootingFieldAssembly
public import ProofProject.RestartFourCenteredHopfShootingBranch

@[expose] public section


/-!
# A reusable restart-four periodic branch for any certified-Jacobian field

This module separates the nonlinear field from the restart-four spectral
certificate.  An equilibrium-face `C²` field with the certified base
Jacobian and the oriented local eigenpair equations has a local exact Picard
periodic branch.  Its amplitude-normalized profiles converge to the explicit
harmonic mode, hence recovery-root coordinate zero differs at phases zero
and one half for all sufficiently small nonzero amplitudes.
-/

namespace ProofProject

noncomputable section

open Filter Set

local notation "RestartFourState" => (Fin 7 → ℝ)

/-- The raw restart-four shooting map for a field sharing the certified base
Jacobian. -/
def restartFourFieldHopfShootingRaw
    {d : RestartFourAlgebraicData}
    {hd : IsRestartFourAlgebraicHopfCertificate d}
    (G : ℝ × RestartFourState → RestartFourState)
    (hG : ContDiff ℝ 2 G)
    (hface : ∀ mu : ℝ, G (mu, 0) = 0)
    (b : RestartFourOrientedCenteredHopfBranchData d hd) :
    HopfShootingUnknown RestartFourState × ℝ →
      HopfShootingTarget RestartFourState :=
  hopfShootingRaw G hG (by simpa only using hface 0)
    (hopfBasePeriod d.omegaStar) b.v₀
    (finitePiDotSL b.u₀) (finitePiDotSL b.v₀)

/-- A local exact periodic branch for an arbitrary restart-four field with
the certified base state derivative. -/
structure RestartFourFieldHopfShootingBranch
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (G : ℝ × RestartFourState → RestartFourState)
    (hG : ContDiff ℝ 2 G)
    (hface : ∀ mu : ℝ, G (mu, 0) = 0)
    (hstate : fderiv ℝ (fun x : RestartFourState ↦ G (0, x)) 0 =
      (Module.End.toContinuousLinearMap RestartFourState)
        (restartFourScalarJacobian d d.qStar).toLin') where
  spectral : RestartFourOrientedCenteredHopfBranchData d hd
  unknown : ℝ → HopfShootingUnknown RestartFourState
  unknown_zero :
    unknown 0 = ((0, hopfBasePeriod d.omegaStar), 0)
  unknown_contDiffAt : ContDiffAt ℝ 1 unknown 0
  raw_zero : ∀ᶠ r in nhds 0,
    restartFourFieldHopfShootingRaw G hG hface spectral (unknown r, r) = 0
  exact_periodic : ∀ᶠ r in nhds 0,
    parameterizedShortStepPicardResidualOfContinuous G hG.continuous
        (hopfShootingPicardParameters spectral.v₀ (unknown r, r),
          globalFullStepPicardCurve G hG (by simpa only using hface 0)
            (hopfBasePeriod d.omegaStar)
            (hopfShootingPicardParameters spectral.v₀ (unknown r, r))) = 0 ∧
      shortStepEndpointEvaluation
          (globalFullStepPicardCurve G hG (by simpa only using hface 0)
            (hopfBasePeriod d.omegaStar)
            (hopfShootingPicardParameters spectral.v₀ (unknown r, r))) =
        hopfShootingInitial spectral.v₀ (unknown r, r)

/-- The field-generic implicit branch theorem. -/
theorem restartFour_exists_fieldHopfShootingBranch
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (G : ℝ × RestartFourState → RestartFourState)
    (hG : ContDiff ℝ 2 G)
    (hface : ∀ mu : ℝ, G (mu, 0) = 0)
    (hstate : fderiv ℝ (fun x : RestartFourState ↦ G (0, x)) 0 =
      (Module.End.toContinuousLinearMap RestartFourState)
        (restartFourScalarJacobian d d.qStar).toLin')
    (b : RestartFourOrientedCenteredHopfBranchData d hd)
    (hpairs : ∀ᶠ mu in nhds 0,
      parameterizedStateFDeriv G mu (b.u mu) =
          b.sigma mu • b.u mu - b.omega mu • b.v mu ∧
      parameterizedStateFDeriv G mu (b.v mu) =
          b.omega mu • b.u mu + b.sigma mu • b.v mu) :
    Nonempty (RestartFourFieldHopfShootingBranch
      d hd G hG hface hstate) := by
  let hzero : G (0, 0) = 0 := by simpa only using hface 0
  let T := hopfBasePeriod d.omegaStar
  let raw := restartFourFieldHopfShootingRaw G hG hface b
  have hraw : ContDiff ℝ 2 raw := by
    exact hopfShootingRaw_contDiff G hG hzero T b.v₀
      (finitePiDotSL b.u₀) (finitePiDotSL b.v₀)
  have hrawFace : ∀ w : HopfShootingUnknown RestartFourState,
      raw (w, 0) = 0 := by
    intro w
    exact hopfShootingRaw_zeroAmplitude G hG hzero T b.v₀
      (finitePiDotSL b.u₀) (finitePiDotSL b.v₀) w
  have huField : fderiv ℝ (fun x : RestartFourState ↦ G (0, x)) 0 b.u₀ =
      -(d.omegaStar • b.v₀) := by
    rw [hstate]
    change (restartFourScalarJacobian d d.qStar).mulVec b.u₀ = _
    simpa only [neg_smul] using b.base_u_equation
  have hvField : fderiv ℝ (fun x : RestartFourState ↦ G (0, x)) 0 b.v₀ =
      d.omegaStar • b.u₀ := by
    rw [hstate]
    change (restartFourScalarJacobian d d.qStar).mulVec b.v₀ = _
    exact b.base_v_equation
  have hbase : amplitudeDividedEquation raw
      (0, (((0, T), 0) : HopfShootingUnknown RestartFourState)) = 0 := by
    simpa only [raw, T, restartFourFieldHopfShootingRaw] using
      amplitudeDividedEquation_hopfShooting_hopf_base
        G hG hzero b.u₀ b.v₀ d.omegaStar
          (restartFourOmegaStar_pos hd) huField hvField
          (finitePiDotSL b.u₀) (finitePiDotSL b.v₀)
  have hinv :
      (fderiv ℝ (amplitudeDividedEquation raw)
          (0, (((0, T), 0) : HopfShootingUnknown RestartFourState)) ∘L
        ContinuousLinearMap.inr ℝ ℝ
          (HopfShootingUnknown RestartFourState)).IsInvertible := by
    simpa only [raw, T, restartFourFieldHopfShootingRaw] using
      restartFour_amplitudeDividedHopfShooting_isInvertible_of_field_branch
        hd G hG hface hstate b.u₀ b.v₀ b.du b.dv
          b.sigma b.omega b.u b.v b.dsigma b.domega
          b.base_nonzero b.base_u_equation b.base_v_equation
          b.sigma_hasDerivAt b.omega_hasDerivAt
          b.u_hasDerivAt b.v_hasDerivAt b.sigma_zero b.omega_zero
          b.u_zero b.v_zero b.dsigma_eq_crossingSpeed hpairs
  obtain ⟨w, hwZero, hwSmooth, hwRaw⟩ :=
    exists_implicit_raw_zero_branch_of_amplitude_division
      hraw hrawFace hbase hinv
  have hwTend : Tendsto w (nhds 0)
      (nhds (((0, T), 0) : HopfShootingUnknown RestartFourState)) := by
    have h := hwSmooth.continuousAt.tendsto
    simpa only [hwZero] using h
  have hwrTend : Tendsto (fun r : ℝ ↦ (w r, r)) (nhds 0)
      (nhds (((((0, T), 0) : HopfShootingUnknown RestartFourState), 0))) :=
    hwTend.prodMk_nhds tendsto_id
  have hnear := hwrTend.eventually <|
    hopfShootingRaw_zero_eventually_exact_periodic
      G hG hzero T hface b.v₀
        (finitePiDotSL b.u₀) (finitePiDotSL b.v₀)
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
    by simpa only [hzero, T] using hperiodic⟩⟩

theorem RestartFourFieldHopfShootingBranch.unknown_tendsto
    {d : RestartFourAlgebraicData}
    {hd : IsRestartFourAlgebraicHopfCertificate d}
    {G : ℝ × RestartFourState → RestartFourState}
    {hG : ContDiff ℝ 2 G} {hface : ∀ mu : ℝ, G (mu, 0) = 0}
    {hstate : fderiv ℝ (fun x : RestartFourState ↦ G (0, x)) 0 =
      (Module.End.toContinuousLinearMap RestartFourState)
        (restartFourScalarJacobian d d.qStar).toLin'}
    (b : RestartFourFieldHopfShootingBranch d hd G hG hface hstate) :
    Tendsto b.unknown (nhds 0)
      (nhds (((0, hopfBasePeriod d.omegaStar), 0) :
        HopfShootingUnknown RestartFourState)) := by
  have h := b.unknown_contDiffAt.continuousAt.tendsto
  simpa only [b.unknown_zero] using h

/-- The selected full-step Picard profile along a field-generic branch. -/
def RestartFourFieldHopfShootingBranch.picardProfile
    {d : RestartFourAlgebraicData}
    {hd : IsRestartFourAlgebraicHopfCertificate d}
    {G : ℝ × RestartFourState → RestartFourState}
    {hG : ContDiff ℝ 2 G} {hface : ∀ mu : ℝ, G (mu, 0) = 0}
    {hstate : fderiv ℝ (fun x : RestartFourState ↦ G (0, x)) 0 =
      (Module.End.toContinuousLinearMap RestartFourState)
        (restartFourScalarJacobian d d.qStar).toLin'}
    (b : RestartFourFieldHopfShootingBranch d hd G hG hface hstate)
    (r : ℝ) : C(UnitTime, RestartFourState) :=
  globalFullStepPicardCurve G hG (by simpa only using hface 0)
    (hopfBasePeriod d.omegaStar)
    (hopfShootingPicardParameters b.spectral.v₀ (b.unknown r, r))

/-- The exact first amplitude derivative of the nonlinear profile is the
explicit harmonic Hopf profile. -/
theorem RestartFourFieldHopfShootingBranch.picardProfile_hasDerivAt_harmonic
    {d : RestartFourAlgebraicData}
    {hd : IsRestartFourAlgebraicHopfCertificate d}
    {G : ℝ × RestartFourState → RestartFourState}
    {hG : ContDiff ℝ 2 G} {hface : ∀ mu : ℝ, G (mu, 0) = 0}
    {hstate : fderiv ℝ (fun x : RestartFourState ↦ G (0, x)) 0 =
      (Module.End.toContinuousLinearMap RestartFourState)
        (restartFourScalarJacobian d d.qStar).toLin'}
    (b : RestartFourFieldHopfShootingBranch d hd G hG hface hstate) :
    HasDerivAt b.picardProfile
      (hopfHarmonicUnitTimeCurve b.spectral.u₀ b.spectral.v₀) 0 := by
  let hzero : G (0, 0) = 0 := by simpa only using hface 0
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
    rw [show A = (Module.End.toContinuousLinearMap RestartFourState)
        (restartFourScalarJacobian d d.qStar).toLin' by
      simpa only [A] using hstate]
    change (restartFourScalarJacobian d d.qStar).mulVec b.spectral.u₀ = _
    simpa only [neg_smul] using b.spectral.base_u_equation
  have hv : A b.spectral.v₀ = d.omegaStar • b.spectral.u₀ := by
    rw [show A = (Module.End.toContinuousLinearMap RestartFourState)
        (restartFourScalarJacobian d d.qStar).toLin' by
      simpa only [A] using hstate]
    change (restartFourScalarJacobian d d.qStar).mulVec b.spectral.v₀ = _
    exact b.spectral.base_v_equation
  have hlinear :
      (1 - T • continuousCurveVolterra A)
          (hopfHarmonicUnitTimeCurve b.spectral.u₀ b.spectral.v₀) =
        ContinuousMap.const UnitTime b.spectral.v₀ :=
    hopfHarmonicUnitTimeCurve_linearPicard A
      b.spectral.u₀ b.spectral.v₀ d.omegaStar
      (restartFourOmegaStar_pos hd) hu hv
  change HasDerivAt
    (fun r : ℝ ↦ globalFullStepPicardCurve G hG hzero T
      (hopfShootingPicardParameters b.spectral.v₀ (b.unknown r, r)))
    (hopfHarmonicUnitTimeCurve b.spectral.u₀ b.spectral.v₀) 0
  exact globalFullStepPicardCurve_comp_hasDerivAt_of_linearPicard
    G hG hzero T hface
    (fun r : ℝ ↦ hopfShootingPicardParameters b.spectral.v₀
      (b.unknown r, r)) w'.1 b.spectral.v₀ hp hpzero
    (hopfHarmonicUnitTimeCurve b.spectral.u₀ b.spectral.v₀)
    (by simpa only [A] using hlinear)

theorem RestartFourFieldHopfShootingBranch.normalizedPicardProfile_tendsto_harmonic
    {d : RestartFourAlgebraicData}
    {hd : IsRestartFourAlgebraicHopfCertificate d}
    {G : ℝ × RestartFourState → RestartFourState}
    {hG : ContDiff ℝ 2 G} {hface : ∀ mu : ℝ, G (mu, 0) = 0}
    {hstate : fderiv ℝ (fun x : RestartFourState ↦ G (0, x)) 0 =
      (Module.End.toContinuousLinearMap RestartFourState)
        (restartFourScalarJacobian d d.qStar).toLin'}
    (b : RestartFourFieldHopfShootingBranch d hd G hG hface hstate) :
    Tendsto (fun r : ℝ ↦ r⁻¹ • b.picardProfile r)
      (nhdsWithin 0 ({0} : Set ℝ)ᶜ)
      (nhds (hopfHarmonicUnitTimeCurve b.spectral.u₀ b.spectral.v₀)) := by
  have h := b.picardProfile_hasDerivAt_harmonic.tendsto_slope_zero
  have hzero : b.picardProfile 0 = 0 := by
    simp [RestartFourFieldHopfShootingBranch.picardProfile,
      b.unknown_zero, hopfShootingPicardParameters, hopfShootingInitial]
  simpa only [zero_add, hzero, sub_zero] using h

theorem RestartFourFieldHopfShootingBranch.harmonic_phaseZero_ne_phaseHalf
    {d : RestartFourAlgebraicData}
    {hd : IsRestartFourAlgebraicHopfCertificate d}
    {G : ℝ × RestartFourState → RestartFourState}
    {hG : ContDiff ℝ 2 G} {hface : ∀ mu : ℝ, G (mu, 0) = 0}
    {hstate : fderiv ℝ (fun x : RestartFourState ↦ G (0, x)) 0 =
      (Module.End.toContinuousLinearMap RestartFourState)
        (restartFourScalarJacobian d d.qStar).toLin'}
    (b : RestartFourFieldHopfShootingBranch d hd G hG hface hstate) :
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

/-- The actual profiles, not merely their normalized limits, have distinct
recovery-root coordinate zero at two phases for all small nonzero amplitudes. -/
theorem RestartFourFieldHopfShootingBranch.eventually_picardProfile_phases_distinct
    {d : RestartFourAlgebraicData}
    {hd : IsRestartFourAlgebraicHopfCertificate d}
    {G : ℝ × RestartFourState → RestartFourState}
    {hG : ContDiff ℝ 2 G} {hface : ∀ mu : ℝ, G (mu, 0) = 0}
    {hstate : fderiv ℝ (fun x : RestartFourState ↦ G (0, x)) 0 =
      (Module.End.toContinuousLinearMap RestartFourState)
        (restartFourScalarJacobian d d.qStar).toLin'}
    (b : RestartFourFieldHopfShootingBranch d hd G hG hface hstate) :
    ∀ᶠ r in nhdsWithin 0 ({0} : Set ℝ)ᶜ,
      b.picardProfile r restartFourHopfPhaseZero 0 ≠
        b.picardProfile r restartFourHopfPhaseHalf 0 := by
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
  have hnormalized : ∀ᶠ r in nhdsWithin 0 ({0} : Set ℝ)ᶜ,
      (r⁻¹ • b.picardProfile r) restartFourHopfPhaseZero 0 ≠
        (r⁻¹ • b.picardProfile r) restartFourHopfPhaseHalf 0 := by
    filter_upwards [hdiff.eventually_ne hlimitNe] with r hr
    exact sub_ne_zero.mp hr
  filter_upwards [hnormalized] with r hr
  intro heq
  apply hr
  change r⁻¹ * b.picardProfile r restartFourHopfPhaseZero 0 =
    r⁻¹ * b.picardProfile r restartFourHopfPhaseHalf 0
  rw [heq]

end

end ProofProject
