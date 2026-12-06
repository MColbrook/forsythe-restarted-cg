module

public import ProofProject.SpectralCenteredRealHopfBranch
public import ProofProject.GenericHopfShootingBranch

@[expose] public section


/-!
# Hopf shooting invertibility

The varying real eigenpair, nonzero crossing, fixed-space gauges,
and quotient range separation assemble into exactly the divided shooting
inverse consumed by the generic local branch theorem.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 4000000

/-- A complete source real-Hopf branch supplies the exact inverse of the
amplitude-divided shooting derivative. -/
theorem SpectralCenteredRealHopfBranchData.amplitudeDividedShooting_isInvertible
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (b : SpectralCenteredRealHopfBranchData source) :
    let G := spectralCenteredShootingField source
    let hG := spectralCenteredShootingField_contDiff_two source
    let hzero : G (0, 0) = 0 :=
      spectralCenteredShootingField_zero source 0
    let T := hopfBasePeriod source.hopfFamily.linearData.frequency
    (fderiv ℝ
        (amplitudeDividedEquation
          (hopfShootingRaw G hG hzero T b.v₀
            (finitePiDotSL b.u₀) (finitePiDotSL b.v₀)))
        (0, (((0, T), 0) :
          HopfShootingUnknown (Fin (r + 3) → ℝ))) ∘L
      ContinuousLinearMap.inr ℝ ℝ
        (HopfShootingUnknown (Fin (r + 3) → ℝ))).IsInvertible := by
  dsimp only
  let G := spectralCenteredShootingField source
  let hG : ContDiff ℝ 2 G :=
    spectralCenteredShootingField_contDiff_two source
  let hzero : G (0, 0) = 0 := by simp [G]
  let omega₀ := source.hopfFamily.linearData.frequency
  let T := hopfBasePeriod omega₀
  let R := fullStepReturnLinearization G hG hzero T
  let K := fullStepReturnParameterLinearization G hG hzero T b.v₀
  have homegaPos : 0 < omega₀ := source.hopfFamily.linearData.frequency_pos
  have homegaNe : omega₀ ≠ 0 := homegaPos.ne'
  have hangle : omega₀ * T = 2 * Real.pi := by
    dsimp [T, hopfBasePeriod]
    field_simp
  have hcos : Real.cos (omega₀ * T) = 1 := by
    rw [hangle]
    simp
  have hsin : Real.sin (omega₀ * T) = 0 := by
    rw [hangle]
    simp
  have hT : T ≠ 0 := by
    dsimp [T, hopfBasePeriod]
    exact div_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) homegaNe
  have hface : ∀ mu : ℝ, G (mu, 0) = 0 := by
    intro mu
    simp [G]
  have huField₀ :
      fderiv ℝ (fun x : Fin (r + 3) → ℝ ↦ G (0, x)) 0 b.u₀ =
        -(omega₀ • b.v₀) := by
    rw [show fderiv ℝ (fun x : Fin (r + 3) → ℝ ↦ G (0, x)) 0 =
      source.hopfFamily.linearData.linearization.toLin'.toContinuousLinearMap by
        simpa only [G] using
          spectralCenteredShootingField_state_fderiv source]
    change source.hopfFamily.linearData.linearization.mulVec b.u₀ = _
    simpa only [omega₀, neg_smul] using b.base_u_equation
  have hvField₀ :
      fderiv ℝ (fun x : Fin (r + 3) → ℝ ↦ G (0, x)) 0 b.v₀ =
        omega₀ • b.u₀ := by
    rw [show fderiv ℝ (fun x : Fin (r + 3) → ℝ ↦ G (0, x)) 0 =
      source.hopfFamily.linearData.linearization.toLin'.toContinuousLinearMap by
        simpa only [G] using
          spectralCenteredShootingField_state_fderiv source]
    change source.hopfFamily.linearData.linearization.mulVec b.v₀ = _
    simpa only [omega₀] using b.base_v_equation
  have hpairs : ∀ᶠ mu in nhds 0,
      fderiv ℝ (fun x : Fin (r + 3) → ℝ ↦ G (mu, x)) 0 (b.u mu) =
          b.sigma mu • b.u mu - b.omega mu • b.v mu ∧
      fderiv ℝ (fun x : Fin (r + 3) → ℝ ↦ G (mu, x)) 0 (b.v mu) =
          b.omega mu • b.u mu + b.sigma mu • b.v mu := by
    filter_upwards [b.u_eventually_eigenpair,
      b.v_eventually_eigenpair] with mu hu hv
    constructor
    · simpa only [G, spectralCenteredStateOperatorFamily,
        parameterizedStateFDeriv] using hu
    · simpa only [G, spectralCenteredStateOperatorFamily,
        parameterizedStateFDeriv] using hv
  have hKparameter :
      K (1, 0) =
        (T * b.dsigma) • b.v₀ + (T * b.domega) • b.u₀ -
          (R - 1) b.dv := by
    exact fullStepReturnParameterLinearization_parameter_eq_hopfDrift_sub_range
      G hG hzero T hface b.sigma b.omega b.u b.v b.u₀ b.v₀
      b.du b.dv b.dsigma b.domega omega₀
      b.sigma_hasDerivAt b.omega_hasDerivAt
      b.u_hasDerivAt b.v_hasDerivAt
      b.sigma_zero b.omega_zero b.u_zero b.v_zero hcos hsin
      (hpairs.mono fun _ h ↦ h.1) (hpairs.mono fun _ h ↦ h.2)
  have hKperiod : K (0, 1) = omega₀ • b.u₀ := by
    exact fullStepReturnParameterLinearization_period_eq_hopfFirst
      G hG hzero T omega₀ hface b.u₀ b.v₀ huField₀ hvField₀ hcos hsin
  have hRsource : R = spectralFullReturn source := by rfl
  have hplane : HopfPlaneCoefficientsSeparateRange R b.u₀ b.v₀ := by
    rw [hRsource]
    exact source.hopfPlaneCoefficientsSeparateRange
      b.u₀ b.v₀ b.base_nonzero b.base_u_equation b.base_v_equation
  have hKtransverse : HopfParameterColumnsTransverse R K :=
    hopfParameterColumnsTransverse_of_realCrossing
      R K b.u₀ b.v₀ b.dv T b.dsigma b.domega omega₀
      hKparameter hKperiod hplane hT b.dsigma_ne_zero homegaNe
  have hgauges : HopfGaugesSeparateFixedSpace R
      (finitePiDotSL b.u₀) (finitePiDotSL b.v₀) := by
    rw [hRsource]
    exact source.hopfGaugesSeparate_of_realHopfPair
      b.u₀ b.v₀ b.base_nonzero b.base_u_equation b.base_v_equation
  exact amplitudeDividedEquation_hopfShooting_isInvertible
    G hG hzero T b.v₀ (finitePiDotSL b.u₀) (finitePiDotSL b.v₀)
      (by simpa only [R, K] using hKtransverse)
      (by simpa only [R] using hgauges)

/-- Concrete source shooting data in the exact interface consumed by
`exists_genericHopfShootingBranch`. -/
theorem SpectralElevatableHopfConfiguration.exists_hopfShootingInvertibilityData
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    ∃ u v : Fin (r + 3) → ℝ,
      (u ≠ 0 ∨ v ≠ 0) ∧
      v 0 ≠ 0 ∧
      source.hopfFamily.linearData.linearization.mulVec u =
        (-source.hopfFamily.linearData.frequency) • v ∧
      source.hopfFamily.linearData.linearization.mulVec v =
        source.hopfFamily.linearData.frequency • u ∧
      let G := spectralCenteredShootingField source
      let hG := spectralCenteredShootingField_contDiff_two source
      let hzero : G (0, 0) = 0 :=
        spectralCenteredShootingField_zero source 0
      let T := hopfBasePeriod source.hopfFamily.linearData.frequency
      (fderiv ℝ
          (amplitudeDividedEquation
            (hopfShootingRaw G hG hzero T v
              (finitePiDotSL u) (finitePiDotSL v)))
          (0, (((0, T), 0) :
            HopfShootingUnknown (Fin (r + 3) → ℝ))) ∘L
        ContinuousLinearMap.inr ℝ ℝ
          (HopfShootingUnknown (Fin (r + 3) → ℝ))).IsInvertible := by
  let b := Classical.choice source.exists_centeredRealHopfBranchData
  refine ⟨b.u₀, b.v₀, b.base_nonzero, b.base_v_visible,
    b.base_u_equation, b.base_v_equation, ?_⟩
  exact b.amplitudeDividedShooting_isInvertible

/-- Immediate consumption by the generic shooting theorem: every source
configuration has a local exact nonconstant periodic shooting branch. -/
theorem SpectralElevatableHopfConfiguration.exists_genericHopfShootingBranch
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    Nonempty (GenericHopfShootingBranch
      (spectralCenteredShootingField source)
      (spectralCenteredShootingField_contDiff_two source)
      (spectralCenteredShootingField_zero source)) := by
  obtain ⟨u, v, hnonzero, _hvisible, hu, hv, hinv⟩ :=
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
  exact _root_.ProofProject.exists_genericHopfShootingBranch G hG hface u v
    source.hopfFamily.linearData.frequency
    source.hopfFamily.linearData.frequency_pos huField hvField
    (finitePiDotSL u) (finitePiDotSL v)
    (by simpa only [G, hG, hface] using hinv)

end

end ProofProject
