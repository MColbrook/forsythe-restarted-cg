module

public import ProofProject.SixNodeOneFaceRegularSquare
public import ProofProject.SixNodeOneFaceEndpointIncidence
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnNormalCrossing
public import ProofProject.SixNodeSignedSourceRootOuterNormalCrossingPromotion

@[expose] public section


/-!
# One-face pair squares from normal-crossing charts

At a rank-one collision, ordinary pair-submersion division is unavailable.
This module gives the rank-one replacement: two horizontal
normal-crossing charts give the usual one-face pair square. In the deleted
orientation, the same chart supplies the scalar face division needed for
the endpoint reduced colon.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 6000000

variable {Pₗ Pᵤ : Type}
  [NormedAddCommGroup Pₗ] [NormedSpace ℝ Pₗ] [FiniteDimensional ℝ Pₗ]
  [NormedAddCommGroup Pᵤ] [NormedSpace ℝ Pᵤ] [FiniteDimensional ℝ Pᵤ]

/-- Two one-face normal-crossing charts give the returned-normal pair-square
package without a rank-two hypothesis. -/
theorem
    nonempty_sixNodeOneFaceReturnedNormalPairSquareData_of_normalCrossingCharts
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {rho sigma : ℝ}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma)
    {lowerHorizontal upperHorizontal :
      SixNodeOneFaceWeightChartSpace alpha → ℝ}
    (lowerChart : HorizontalNormalCrossingChartData (P := Pₗ)
      (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
      (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
      lowerHorizontal (sixNodeOneFaceWeightChartOrigin alpha))
    (upperChart : HorizontalNormalCrossingChartData (P := Pᵤ)
      (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
      (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
      upperHorizontal (sixNodeOneFaceWeightChartOrigin alpha)) :
    Nonempty (SixNodeOneFaceReturnedNormalPairSquareData
      lam base alpha pivot) := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let lowerZ := sixNodeOneFaceCurrentLowerMovingNormal
    lam base alpha pivot
  let lowerS := sixNodeOneFaceCurrentUpperMovingNormal
    lam base alpha pivot
  let lowerF : SixNodeOneFaceWeightChartSpace alpha → ℝ := fun p ↦
    sixNodeOneFaceReturnedLowerMovingNormal lam base alpha pivot p -
      lowerZ p
  let upperZ := sixNodeOneFaceCurrentUpperMovingNormal
    lam base alpha pivot
  let upperS := sixNodeOneFaceCurrentLowerMovingNormal
    lam base alpha pivot
  let upperF : SixNodeOneFaceWeightChartSpace alpha → ℝ := fun p ↦
    sixNodeOneFaceReturnedUpperMovingNormal lam base alpha pivot p -
      upperZ p
  obtain ⟨hlowerCurrent, hupperCurrent⟩ :=
    analyticAt_sixNodeOneFaceCurrentMovingNormals
      (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
        henergyNext hK hrs
  obtain ⟨hlowerReturned, hupperReturned⟩ :=
    analyticAt_sixNodeOneFaceReturnedMovingNormals
      (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
        henergyNext hfixed hK hrs
  have hlowerF : ContDiffAt ℝ 8 lowerF origin := by
    exact (hlowerReturned.sub hlowerCurrent).contDiffAt
  have hupperF : ContDiffAt ℝ 8 upperF origin := by
    exact (hupperReturned.sub hupperCurrent).contDiffAt
  have hcorner := eventually_sixNodeOneFaceMovingNormalIncrement_cornerJets
    (alpha := alpha) (pivot := pivot) hlam hap hbaseAlpha hbaseRetained
      hsum hdet henergy hdetNext henergyNext hK hrs
  have hlowerCorner : ∀ᶠ p in nhds origin,
      lowerZ p = 0 → lowerS p = 0 →
        lowerF p = 0 ∧ fderiv ℝ lowerF p = 0 := by
    filter_upwards [hcorner] with p hp
    intro hlower hupper
    have hout := hp hlower hupper
    exact ⟨hout.1.1, hout.1.2.fderiv⟩
  have hupperCorner : ∀ᶠ p in nhds origin,
      upperZ p = 0 → upperS p = 0 →
        upperF p = 0 ∧ fderiv ℝ upperF p = 0 := by
    filter_upwards [hcorner] with p hp
    intro hupper hlower
    have hout := hp hlower hupper
    exact ⟨hout.2.1, hout.2.2.fderiv⟩
  obtain ⟨lowerQuad, lowerCross, lowerResidual,
      hlowerQuad, hlowerCross, hlowerResidual, hlowerSquare⟩ :=
    exists_contDiffAt_pair_sq_decomposition_of_normalCrossing_chart
      (P := Pₗ × ℝ)
      lowerChart.chart_contDiffAt lowerChart.chart_hasFDerivAt
        lowerChart.chart_base hlowerF lowerChart.unit_contDiffAt
          lowerChart.shear_contDiffAt lowerChart.unit_ne
            lowerChart.primary_eq lowerChart.opposite_eq
              (by simpa only [lowerZ, lowerS, lowerF] using hlowerCorner)
  obtain ⟨upperQuad, upperCross, upperResidual,
      hupperQuad, hupperCross, hupperResidual, hupperSquare⟩ :=
    exists_contDiffAt_pair_sq_decomposition_of_normalCrossing_chart
      (P := Pᵤ × ℝ)
      upperChart.chart_contDiffAt upperChart.chart_hasFDerivAt
        upperChart.chart_base hupperF upperChart.unit_contDiffAt
          upperChart.shear_contDiffAt upperChart.unit_ne
            upperChart.primary_eq upperChart.opposite_eq
              (by simpa only [upperZ, upperS, upperF] using hupperCorner)
  exact ⟨{
    lowerQuad := lowerQuad
    lowerCross := lowerCross
    lowerResidual := lowerResidual
    upperQuad := upperQuad
    upperCross := upperCross
    upperResidual := upperResidual
    lowerQuad_contDiffAt := hlowerQuad
    lowerCross_contDiffAt := hlowerCross
    lowerResidual_contDiffAt := hlowerResidual
    upperQuad_contDiffAt := hupperQuad
    upperCross_contDiffAt := hupperCross
    upperResidual_contDiffAt := hupperResidual
    lower_square := by
      simpa only [lowerF, lowerZ, lowerS] using hlowerSquare
    upper_square := by
      simpa only [upperF, upperZ, upperS] using hupperSquare }⟩

/-- In the upper-deleted orientation, a lower-primary normal-crossing chart
promotes the lower pure transverse coefficient to the one-face reduced
colon, without any rank-two data. -/
theorem exists_sixNodeOneFaceLowerResidual_reducedColon_of_upperDeleted_of_normalCrossing
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {rho sigma : ℝ}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) (hsigma : sigma = lam alpha)
    (square : SixNodeOneFaceReturnedNormalPairSquareData
      lam base alpha pivot)
    (lowerChart : HorizontalNormalCrossingChartData (P := ℝ)
      (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
      (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.2)
      (sixNodeOneFaceWeightChartOrigin alpha)) :
    ∃ colonAmp colonPrimary : SixNodeOneFaceWeightChartSpace alpha → ℝ,
      ContDiffAt ℝ 2 colonAmp (sixNodeOneFaceWeightChartOrigin alpha) ∧
      ContDiffAt ℝ 3 colonPrimary
        (sixNodeOneFaceWeightChartOrigin alpha) ∧
      ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
        square.lowerResidual p = p.2 * colonAmp p +
          sixNodeOneFaceCurrentLowerMovingNormal
            lam base alpha pivot p * colonPrimary p := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let z := sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
  let s := sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
  let f : SixNodeOneFaceWeightChartSpace alpha → ℝ := fun p ↦
    sixNodeOneFaceReturnedLowerMovingNormal lam base alpha pivot p - z p
  obtain ⟨hzA, _hsA⟩ := analyticAt_sixNodeOneFaceCurrentMovingNormals
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
      henergyNext hK hrs
  have hz4 : ContDiffAt ℝ 4 z origin := by
    simpa only [z, origin] using hzA.contDiffAt
  have hz0 : z origin = 0 := by
    have hzero := sixNodeOneFace_movingNormals_origin_eq_zero
      (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
        henergyNext hfixed hK hrs
    simpa only [z, origin] using hzero.1
  have hincidence :=
    eventually_sixNodeOneFaceReturnedLowerMovingNormal_eq_zero_on_zeroAmplitude
      (alpha := alpha) (pivot := pivot) hlam hap hbaseAlpha hsum hdet
        henergy hdetNext henergyNext hK hrs hsigma
  have hfstT : Tendsto
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.1)
      (nhds origin) (nhds 0) := by
    have hc : ContinuousAt
        (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.1) origin := by
      fun_prop
    simpa [origin, sixNodeOneFaceWeightChartOrigin] using hc.tendsto
  have hincidenceFull := hfstT.eventually hincidence
  have hface : ∀ᶠ p in nhds origin,
      p.2 = 0 → z p = 0 → f p = 0 := by
    filter_upwards [hincidenceFull] with p hp
    intro hamp hz
    have hpEq : p = (p.1, 0) := Prod.ext rfl hamp
    rw [hpEq] at hz ⊢
    have hr := hp (by simpa only [z] using hz)
    dsimp only [f]
    rw [hr, show z (p.1, 0) = 0 by simpa only using hz]
    ring
  have hresidualFace : ∀ᶠ p in nhds origin,
      p.2 = 0 → z p = 0 → square.lowerResidual p = 0 :=
    eventually_residual_eq_zero_on_horizontal_primary_face_of_normalCrossing_chart
      (P := ℝ) (f := f) (primary := z) (opposite := s)
      (horizontal := fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.2)
      (residual := square.lowerResidual) (unit := lowerChart.unit)
      (shear := lowerChart.shear) (quad := square.lowerQuad)
      (cross := square.lowerCross)
      (lowerChart.chart_contDiffAt.of_le (by norm_num))
      lowerChart.chart_hasFDerivAt lowerChart.chart_base
      square.lowerResidual_contDiffAt lowerChart.unit_contDiffAt
      lowerChart.unit_ne lowerChart.horizontal_eq lowerChart.primary_eq
      lowerChart.opposite_eq hface
      (by simpa only [f, z, s] using square.lower_square)
  let face : sixNodeOneFaceRetainedTangent alpha →
      SixNodeOneFaceWeightChartSpace alpha := fun v ↦ (v, 0)
  have hfaceT : Tendsto face (nhds 0) (nhds origin) := by
    have hc : ContinuousAt face 0 := by fun_prop
    simpa [face, origin, sixNodeOneFaceWeightChartOrigin] using hc.tendsto
  have hzeroRaw := hfaceT.eventually hresidualFace
  have hzero : ∀ᶠ v : sixNodeOneFaceRetainedTangent alpha in nhds 0,
      z (v, 0) = 0 → square.lowerResidual (v, 0) = 0 := by
    filter_upwards [hzeroRaw] with v hv
    intro hzv
    exact hv rfl hzv
  obtain ⟨v, hv⟩ := lowerChart.exists_face_primary_fderiv_eq_one
  exact exists_reducedColon_of_face_scalar_submersion
    square.lowerResidual_contDiffAt hz4 hz0
      (by simpa only [z, origin, sixNodeOneFaceWeightChartOrigin] using hv)
      (by simpa only [z] using hzero)

/-- Reflected counterpart: in the lower-deleted orientation, an
upper-primary normal-crossing chart supplies the upper reduced colon. -/
theorem exists_sixNodeOneFaceUpperResidual_reducedColon_of_lowerDeleted_of_normalCrossing
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {rho sigma : ℝ}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) (hrho : rho = lam alpha)
    (square : SixNodeOneFaceReturnedNormalPairSquareData
      lam base alpha pivot)
    (upperChart : HorizontalNormalCrossingChartData (P := ℝ)
      (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
      (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.2)
      (sixNodeOneFaceWeightChartOrigin alpha)) :
    ∃ colonAmp colonPrimary : SixNodeOneFaceWeightChartSpace alpha → ℝ,
      ContDiffAt ℝ 2 colonAmp (sixNodeOneFaceWeightChartOrigin alpha) ∧
      ContDiffAt ℝ 3 colonPrimary
        (sixNodeOneFaceWeightChartOrigin alpha) ∧
      ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
        square.upperResidual p = p.2 * colonAmp p +
          sixNodeOneFaceCurrentUpperMovingNormal
            lam base alpha pivot p * colonPrimary p := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let z := sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
  let s := sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
  let f : SixNodeOneFaceWeightChartSpace alpha → ℝ := fun p ↦
    sixNodeOneFaceReturnedUpperMovingNormal lam base alpha pivot p - z p
  obtain ⟨_hzA, hsA⟩ := analyticAt_sixNodeOneFaceCurrentMovingNormals
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
      henergyNext hK hrs
  have hz4 : ContDiffAt ℝ 4 z origin := by
    simpa only [z, origin] using hsA.contDiffAt
  have hz0 : z origin = 0 := by
    have hzero := sixNodeOneFace_movingNormals_origin_eq_zero
      (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
        henergyNext hfixed hK hrs
    simpa only [z, origin] using hzero.2.1
  have hincidence :=
    eventually_sixNodeOneFaceReturnedUpperMovingNormal_eq_zero_on_zeroAmplitude
      (alpha := alpha) (pivot := pivot) hlam hap hbaseAlpha hsum hdet
        henergy hdetNext henergyNext hK hrs hrho
  have hfstT : Tendsto
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.1)
      (nhds origin) (nhds 0) := by
    have hc : ContinuousAt
        (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.1) origin := by
      fun_prop
    simpa [origin, sixNodeOneFaceWeightChartOrigin] using hc.tendsto
  have hincidenceFull := hfstT.eventually hincidence
  have hface : ∀ᶠ p in nhds origin,
      p.2 = 0 → z p = 0 → f p = 0 := by
    filter_upwards [hincidenceFull] with p hp
    intro hamp hz
    have hpEq : p = (p.1, 0) := Prod.ext rfl hamp
    rw [hpEq] at hz ⊢
    have hr := hp (by simpa only [z] using hz)
    dsimp only [f]
    rw [hr, show z (p.1, 0) = 0 by simpa only using hz]
    ring
  have hresidualFace : ∀ᶠ p in nhds origin,
      p.2 = 0 → z p = 0 → square.upperResidual p = 0 :=
    eventually_residual_eq_zero_on_horizontal_primary_face_of_normalCrossing_chart
      (P := ℝ) (f := f) (primary := z) (opposite := s)
      (horizontal := fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.2)
      (residual := square.upperResidual) (unit := upperChart.unit)
      (shear := upperChart.shear) (quad := square.upperQuad)
      (cross := square.upperCross)
      (upperChart.chart_contDiffAt.of_le (by norm_num))
      upperChart.chart_hasFDerivAt upperChart.chart_base
      square.upperResidual_contDiffAt upperChart.unit_contDiffAt
      upperChart.unit_ne upperChart.horizontal_eq upperChart.primary_eq
      upperChart.opposite_eq hface
      (by simpa only [f, z, s] using square.upper_square)
  let face : sixNodeOneFaceRetainedTangent alpha →
      SixNodeOneFaceWeightChartSpace alpha := fun v ↦ (v, 0)
  have hfaceT : Tendsto face (nhds 0) (nhds origin) := by
    have hc : ContinuousAt face 0 := by fun_prop
    simpa [face, origin, sixNodeOneFaceWeightChartOrigin] using hc.tendsto
  have hzeroRaw := hfaceT.eventually hresidualFace
  have hzero : ∀ᶠ v : sixNodeOneFaceRetainedTangent alpha in nhds 0,
      z (v, 0) = 0 → square.upperResidual (v, 0) = 0 := by
    filter_upwards [hzeroRaw] with v hv
    intro hzv
    exact hv rfl hzv
  obtain ⟨v, hv⟩ := upperChart.exists_face_primary_fderiv_eq_one
  exact exists_reducedColon_of_face_scalar_submersion
    square.upperResidual_contDiffAt hz4 hz0
      (by simpa only [z, origin, sixNodeOneFaceWeightChartOrigin] using hv)
      (by simpa only [z] using hzero)

end

end ProofProject
