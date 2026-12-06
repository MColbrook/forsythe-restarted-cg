module

public import ProofProject.FullStepReturnHopfFixed
public import ProofProject.FullStepPicardProfileLinearization

@[expose] public section


/-!
# A dimension-independent local Hopf shooting branch

This packages the reusable part of the finite-dimensional shooting argument
without referring to the restart-four certificate.  Once the divided
shooting derivative is invertible, it produces a smooth amplitude branch of
exact periodic Picard curves.  The profile linearization is the explicit
harmonic Hopf mode.
-/

namespace ProofProject

noncomputable section

open Filter Set

variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

/-- A local shooting branch based at an arbitrary real Hopf pair. -/
structure GenericHopfShootingBranch
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hface : ∀ mu : ℝ, G (mu, 0) = 0) where
  u : E
  v : E
  omega : ℝ
  omega_pos : 0 < omega
  u_equation :
    fderiv ℝ (fun x : E ↦ G (0, x)) 0 u = -(omega • v)
  v_equation :
    fderiv ℝ (fun x : E ↦ G (0, x)) 0 v = omega • u
  gaugeOne : E →L[ℝ] ℝ
  gaugeTwo : E →L[ℝ] ℝ
  unknown : ℝ → HopfShootingUnknown E
  unknown_zero :
    unknown 0 = ((0, hopfBasePeriod omega), 0)
  unknown_contDiffAt : ContDiffAt ℝ 1 unknown 0
  raw_zero : ∀ᶠ r in nhds 0,
    hopfShootingRaw G hG (by simpa only using hface 0)
      (hopfBasePeriod omega) v gaugeOne gaugeTwo (unknown r, r) = 0

/-- Invertibility of the divided finite-dimensional shooting equation gives
a smooth local branch through the prescribed Hopf pair. -/
theorem exists_genericHopfShootingBranch
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hface : ∀ mu : ℝ, G (mu, 0) = 0)
    (u v : E) (omega : ℝ) (homega : 0 < omega)
    (hu : fderiv ℝ (fun x : E ↦ G (0, x)) 0 u = -(omega • v))
    (hv : fderiv ℝ (fun x : E ↦ G (0, x)) 0 v = omega • u)
    (ℓ₁ ℓ₂ : E →L[ℝ] ℝ)
    (hinv :
      (fderiv ℝ (amplitudeDividedEquation
          (hopfShootingRaw G hG (by simpa only using hface 0)
            (hopfBasePeriod omega) v ℓ₁ ℓ₂))
          (0, (((0, hopfBasePeriod omega), 0) : HopfShootingUnknown E)) ∘L
        ContinuousLinearMap.inr ℝ ℝ
          (HopfShootingUnknown E)).IsInvertible) :
    Nonempty (GenericHopfShootingBranch G hG hface) := by
  let hzero : G (0, 0) = 0 := by simpa only using hface 0
  let T := hopfBasePeriod omega
  let raw := hopfShootingRaw G hG hzero T v ℓ₁ ℓ₂
  have hraw : ContDiff ℝ 2 raw :=
    hopfShootingRaw_contDiff G hG hzero T v ℓ₁ ℓ₂
  have hrawFace : ∀ w : HopfShootingUnknown E, raw (w, 0) = 0 := by
    intro w
    exact hopfShootingRaw_zeroAmplitude G hG hzero T v ℓ₁ ℓ₂ w
  have hbase : amplitudeDividedEquation raw
      (0, (((0, T), 0) : HopfShootingUnknown E)) = 0 := by
    simpa only [raw, T] using
      amplitudeDividedEquation_hopfShooting_hopf_base
        G hG hzero u v omega homega hu hv ℓ₁ ℓ₂
  have hinv' :
      (fderiv ℝ (amplitudeDividedEquation raw)
          (0, (((0, T), 0) : HopfShootingUnknown E)) ∘L
        ContinuousLinearMap.inr ℝ ℝ
          (HopfShootingUnknown E)).IsInvertible := by
    simpa only [raw, T, hzero] using hinv
  obtain ⟨w, hwZero, hwSmooth, hwRaw⟩ :=
    exists_implicit_raw_zero_branch_of_amplitude_division
      hraw hrawFace hbase hinv'
  exact ⟨{
    u := u
    v := v
    omega := omega
    omega_pos := homega
    u_equation := hu
    v_equation := hv
    gaugeOne := ℓ₁
    gaugeTwo := ℓ₂
    unknown := w
    unknown_zero := by simpa only [T] using hwZero
    unknown_contDiffAt := hwSmooth
    raw_zero := by simpa only [raw, T, hzero] using hwRaw }⟩

theorem GenericHopfShootingBranch.unknown_tendsto
    {G : ℝ × E → E} {hG : ContDiff ℝ 2 G}
    {hface : ∀ mu : ℝ, G (mu, 0) = 0}
    (b : GenericHopfShootingBranch G hG hface) :
    Tendsto b.unknown (nhds 0)
      (nhds (((0, hopfBasePeriod b.omega), 0) :
        HopfShootingUnknown E)) := by
  have h := b.unknown_contDiffAt.continuousAt.tendsto
  simpa only [b.unknown_zero] using h

/-- The full-step Picard profile selected by a generic shooting branch. -/
def GenericHopfShootingBranch.picardProfile
    {G : ℝ × E → E} {hG : ContDiff ℝ 2 G}
    {hface : ∀ mu : ℝ, G (mu, 0) = 0}
    (b : GenericHopfShootingBranch G hG hface)
    (r : ℝ) : C(UnitTime, E) :=
  globalFullStepPicardCurve G hG (by simpa only using hface 0)
    (hopfBasePeriod b.omega)
    (hopfShootingPicardParameters b.v (b.unknown r, r))

/-- The raw branch consists locally of exact periodic Picard curves. -/
theorem GenericHopfShootingBranch.eventually_exact_periodic
    {G : ℝ × E → E} {hG : ContDiff ℝ 2 G}
    {hface : ∀ mu : ℝ, G (mu, 0) = 0}
    (b : GenericHopfShootingBranch G hG hface) :
    ∀ᶠ r in nhds 0,
      parameterizedShortStepPicardResidualOfContinuous G hG.continuous
          (hopfShootingPicardParameters b.v (b.unknown r, r),
            b.picardProfile r) = 0 ∧
        shortStepEndpointEvaluation (b.picardProfile r) =
          hopfShootingInitial b.v (b.unknown r, r) := by
  let hzero : G (0, 0) = 0 := by simpa only using hface 0
  let T := hopfBasePeriod b.omega
  have hwrTend : Tendsto (fun r : ℝ ↦ (b.unknown r, r)) (nhds 0)
      (nhds (((((0, T), 0) : HopfShootingUnknown E), 0))) := by
    exact b.unknown_tendsto.prodMk_nhds tendsto_id
  have hnear := hwrTend.eventually <|
    hopfShootingRaw_zero_eventually_exact_periodic
      G hG hzero T hface b.v b.gaugeOne b.gaugeTwo
  filter_upwards [b.raw_zero, hnear] with r hraw hlocal
  have hexact := hlocal (by simpa only [hzero, T] using hraw)
  simpa only [GenericHopfShootingBranch.picardProfile, hzero, T] using hexact

/-- The first amplitude derivative of the selected nonlinear profile is the
explicit harmonic Hopf curve. -/
theorem GenericHopfShootingBranch.picardProfile_hasDerivAt_harmonic
    {G : ℝ × E → E} {hG : ContDiff ℝ 2 G}
    {hface : ∀ mu : ℝ, G (mu, 0) = 0}
    (b : GenericHopfShootingBranch G hG hface) :
    HasDerivAt b.picardProfile
      (hopfHarmonicUnitTimeCurve b.u b.v) 0 := by
  let hzero : G (0, 0) = 0 := by simpa only using hface 0
  let T := hopfBasePeriod b.omega
  let w' : HopfShootingUnknown E := deriv b.unknown 0
  have hw : HasDerivAt b.unknown w' 0 :=
    b.unknown_contDiffAt.differentiableAt (by norm_num) |>.hasDerivAt
  let fstCLM : HopfShootingUnknown E →L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearMap.fst ℝ (ℝ × ℝ) E
  have hmh : HasDerivAt (fun r : ℝ ↦ (b.unknown r).1) w'.1 0 := by
    have h := fstCLM.hasFDerivAt.comp_hasDerivAt 0 hw
    change HasDerivAt (fun r : ℝ ↦ fstCLM (b.unknown r)) (fstCLM w') 0
    exact h
  let sndCLM : HopfShootingUnknown E →L[ℝ] E :=
    ContinuousLinearMap.snd ℝ (ℝ × ℝ) E
  have hy : HasDerivAt (fun r : ℝ ↦ (b.unknown r).2) w'.2 0 := by
    have h := sndCLM.hasFDerivAt.comp_hasDerivAt 0 hw
    change HasDerivAt (fun r : ℝ ↦ sndCLM (b.unknown r)) (sndCLM w') 0
    exact h
  have hinitial : HasDerivAt
      (fun r : ℝ ↦ r • (b.v + (b.unknown r).2)) b.v 0 := by
    have hsum := hy.const_add b.v
    have hmul := (hasDerivAt_id (x := (0 : ℝ))).smul hsum
    convert hmul using 1
    · rfl
    · simp [b.unknown_zero]
  have hp : HasDerivAt
      (fun r : ℝ ↦ hopfShootingPicardParameters b.v
        (b.unknown r, r)) (w'.1, b.v) 0 := by
    simpa only [hopfShootingPicardParameters, hopfShootingInitial] using
      hmh.prodMk hinitial
  have hpzero :
      hopfShootingPicardParameters b.v (b.unknown 0, 0) =
        (((0, T), 0) : ShortStepParameters E) := by
    simp [b.unknown_zero, T, hopfShootingPicardParameters,
      hopfShootingInitial]
  let A : E →L[ℝ] E := fderiv ℝ (fun x : E ↦ G (0, x)) 0
  have hlinear :
      (1 - T • continuousCurveVolterra A)
          (hopfHarmonicUnitTimeCurve b.u b.v) =
        ContinuousMap.const UnitTime b.v := by
    exact hopfHarmonicUnitTimeCurve_linearPicard A b.u b.v b.omega
      b.omega_pos (by simpa only [A] using b.u_equation)
        (by simpa only [A] using b.v_equation)
  change HasDerivAt
    (fun r : ℝ ↦ globalFullStepPicardCurve G hG hzero T
      (hopfShootingPicardParameters b.v (b.unknown r, r)))
    (hopfHarmonicUnitTimeCurve b.u b.v) 0
  exact globalFullStepPicardCurve_comp_hasDerivAt_of_linearPicard
    G hG hzero T hface
    (fun r : ℝ ↦ hopfShootingPicardParameters b.v (b.unknown r, r))
    w'.1 b.v hp hpzero (hopfHarmonicUnitTimeCurve b.u b.v)
    (by simpa only [A] using hlinear)

/-- After division by the nonzero amplitude, the nonlinear profiles converge
in the uniform curve norm to the harmonic Hopf profile. -/
theorem GenericHopfShootingBranch.normalizedPicardProfile_tendsto_harmonic
    {G : ℝ × E → E} {hG : ContDiff ℝ 2 G}
    {hface : ∀ mu : ℝ, G (mu, 0) = 0}
    (b : GenericHopfShootingBranch G hG hface) :
    Tendsto (fun r : ℝ ↦ r⁻¹ • b.picardProfile r)
      (nhdsWithin 0 ({0} : Set ℝ)ᶜ)
      (nhds (hopfHarmonicUnitTimeCurve b.u b.v)) := by
  have h := b.picardProfile_hasDerivAt_harmonic.tendsto_slope_zero
  have hzero : b.picardProfile 0 = 0 := by
    simp [GenericHopfShootingBranch.picardProfile, b.unknown_zero,
      hopfShootingPicardParameters, hopfShootingInitial]
  simpa only [zero_add, hzero, sub_zero] using h

/-- Phase zero in normalized unit time. -/
def genericHopfPhaseZero : UnitTime :=
  ⟨0, by constructor <;> norm_num⟩

/-- The opposite half-period phase in normalized unit time. -/
def genericHopfPhaseHalf : UnitTime :=
  ⟨1 / 2, by constructor <;> norm_num⟩

/-- Any linear observable which sees the shooting direction distinguishes the
two opposite phases of the harmonic limit. -/
theorem GenericHopfShootingBranch.harmonic_observable_phaseZero_ne_phaseHalf
    {G : ℝ × E → E} {hG : ContDiff ℝ 2 G}
    {hface : ∀ mu : ℝ, G (mu, 0) = 0}
    (b : GenericHopfShootingBranch G hG hface)
    (observable : E →L[ℝ] ℝ) (hvisible : observable b.v ≠ 0) :
    observable (hopfHarmonicUnitTimeCurve b.u b.v genericHopfPhaseZero) ≠
      observable
        (hopfHarmonicUnitTimeCurve b.u b.v genericHopfPhaseHalf) := by
  intro heq
  apply hvisible
  have hangle : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
  simp only [hopfHarmonicUnitTimeCurve_apply, hopfHarmonicRealCurve,
    genericHopfPhaseZero, genericHopfPhaseHalf, map_add, map_smul,
    smul_eq_mul] at heq
  rw [show 2 * Real.pi * (0 : ℝ) = 0 by ring,
    hangle, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi] at heq
  norm_num at heq ⊢
  linarith

/-- The actual small-amplitude periodic profiles, not only their harmonic
linearization, are nonconstant in every observable which sees `v`. -/
theorem GenericHopfShootingBranch.eventually_observable_phases_distinct
    {G : ℝ × E → E} {hG : ContDiff ℝ 2 G}
    {hface : ∀ mu : ℝ, G (mu, 0) = 0}
    (b : GenericHopfShootingBranch G hG hface)
    (observable : E →L[ℝ] ℝ) (hvisible : observable b.v ≠ 0) :
    ∀ᶠ r in nhdsWithin 0 ({0} : Set ℝ)ᶜ,
      observable (b.picardProfile r genericHopfPhaseZero) ≠
        observable (b.picardProfile r genericHopfPhaseHalf) := by
  let evalZero : C(UnitTime, E) → ℝ :=
    fun z ↦ observable (z genericHopfPhaseZero)
  let evalHalf : C(UnitTime, E) → ℝ :=
    fun z ↦ observable (z genericHopfPhaseHalf)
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
        observable ((r⁻¹ • b.picardProfile r) genericHopfPhaseZero) -
          observable ((r⁻¹ • b.picardProfile r) genericHopfPhaseHalf))
      (nhdsWithin 0 ({0} : Set ℝ)ᶜ)
      (nhds
        (observable
            (hopfHarmonicUnitTimeCurve b.u b.v genericHopfPhaseZero) -
          observable
            (hopfHarmonicUnitTimeCurve b.u b.v genericHopfPhaseHalf))) := by
    simpa only [evalZero, evalHalf, Function.comp_apply] using hzero.sub hhalf
  have hlimitNe :
      observable (hopfHarmonicUnitTimeCurve b.u b.v genericHopfPhaseZero) -
          observable
            (hopfHarmonicUnitTimeCurve b.u b.v genericHopfPhaseHalf) ≠ 0 :=
    sub_ne_zero.mpr
      (b.harmonic_observable_phaseZero_ne_phaseHalf observable hvisible)
  have hnormalized : ∀ᶠ r in nhdsWithin 0 ({0} : Set ℝ)ᶜ,
      observable ((r⁻¹ • b.picardProfile r) genericHopfPhaseZero) ≠
        observable ((r⁻¹ • b.picardProfile r) genericHopfPhaseHalf) := by
    filter_upwards [hdiff.eventually_ne hlimitNe] with r hr
    exact sub_ne_zero.mp hr
  filter_upwards [hnormalized] with r hr
  intro heq
  apply hr
  simp only [ContinuousMap.smul_apply, map_smul, smul_eq_mul]
  rw [heq]

end

end ProofProject
