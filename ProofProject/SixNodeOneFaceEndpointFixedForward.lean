module

public import ProofProject.SixNodeOneFaceEndpointColonAdapter
public import ProofProject.SixNodeOneFaceFixedMultiplierBarrier
public import ProofProject.SixNodeOneFaceFixedForwardCompactness

@[expose] public section


/-!
# Conditional endpoint fixed-forward germs

This is the final analytic adapter after reduced-colon promotion.  It keeps
only the two base coefficient signs as explicit inputs.
-/

namespace ProofProject

noncomputable section

open Filter

/-- Fixed-forward germ when the lower returned normal is the endpoint-colon
side and the upper returned normal is the ordinary transverse side. -/
theorem nonempty_sixNodeOneFaceRawFixedForwardGermData_of_lowerEndpointColon
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {m : ℝ}
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hsum : ∑ i : Fin 6, base i = 1) (hm : m < 1)
    (square : SixNodeOneFaceReturnedNormalPairSquareData
      lam base alpha pivot)
    (hlower : ContinuousAt
      (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hupper : ContinuousAt
      (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hlowerZero : sixNodeOneFaceCurrentLowerMovingNormal
      lam base alpha pivot (sixNodeOneFaceWeightChartOrigin alpha) = 0)
    (hupperZero : sixNodeOneFaceCurrentUpperMovingNormal
      lam base alpha pivot (sixNodeOneFaceWeightChartOrigin alpha) = 0)
    {colonAmp colonPrimary : SixNodeOneFaceWeightChartSpace alpha → ℝ}
    (hcolonAmp : ContDiffAt ℝ 2 colonAmp
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hcolonPrimary : ContinuousAt colonPrimary
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hcolon : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      square.lowerResidual p = p.2 * colonAmp p +
        sixNodeOneFaceCurrentLowerMovingNormal
          lam base alpha pivot p * colonPrimary p)
    (hlowerCoefficient : 0 < fderiv ℝ colonAmp
      (sixNodeOneFaceWeightChartOrigin alpha) (0, 1))
    (hupperCoefficient : 0 < square.upperResidual
      (sixNodeOneFaceWeightChartOrigin alpha)) :
    Nonempty (SixNodeOneFaceRawFixedForwardGermData lam base m) := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let lower := sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
  let upper := sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
  obtain ⟨lowerR, lowerQ, hlowerR, hlowerQ, hlowerR0,
      hlowerQ0, hlowerJet⟩ :=
    exists_sixNodeOneFaceLowerReturnedNormal_amplitudeColon_of_witness
      square hlower hupper hlowerZero hupperZero hcolonAmp
        hcolonPrimary hcolon
  have hlowerQPos : 0 < lowerQ origin := by
    rw [hlowerQ0]
    exact hlowerCoefficient
  have hlowerBarrier :=
    eventually_fixedMultiplier_forward_of_oneFaceIntrinsicSquareJet
      (x₀ := origin)
      (F := sixNodeOneFaceReturnedLowerMovingNormal lam base alpha pivot)
      (z := lower) (s := upper) (d := fun p ↦ p.2 ^ 2)
      (L := lowerR) (a := fun _ ↦ 0) (cross := fun _ ↦ 0)
      (q := lowerQ)
      (by simpa only [lower, origin] using hlower)
      (by simpa only [lower, origin] using hlowerZero)
      (by simpa only [upper, origin] using hupper)
      (by simpa only [upper, origin] using hupperZero)
      hlowerR hlowerR0 continuousAt_const continuousAt_const
      hlowerQ.continuousAt hlowerQPos hm (by
        filter_upwards [hlowerJet] with p hp
        rw [hp]
        ring)
  have hupperJet : ∀ᶠ p in nhds origin,
      sixNodeOneFaceReturnedUpperMovingNormal lam base alpha pivot p =
        upper p * 1 + upper p ^ 2 * square.upperQuad p +
          upper p * lower p * square.upperCross p +
            1 * lower p ^ 2 * square.upperResidual p := by
    filter_upwards [square.upper_square] with p hp
    dsimp only [lower, upper]
    nlinarith
  have hupperBarrier :=
    eventually_fixedMultiplier_forward_of_oneFaceIntrinsicSquareJet
      (x₀ := origin)
      (F := sixNodeOneFaceReturnedUpperMovingNormal lam base alpha pivot)
      (z := upper) (s := lower) (d := fun _ ↦ (1 : ℝ))
      (L := fun _ ↦ (1 : ℝ)) (a := square.upperQuad)
      (cross := square.upperCross) (q := square.upperResidual)
      (by simpa only [upper, origin] using hupper)
      (by simpa only [upper, origin] using hupperZero)
      (by simpa only [lower, origin] using hlower)
      (by simpa only [lower, origin] using hlowerZero)
      continuousAt_const rfl
      square.upperQuad_contDiffAt.continuousAt
      square.upperCross_contDiffAt.continuousAt
      square.upperResidual_contDiffAt.continuousAt hupperCoefficient hm
      hupperJet
  refine ⟨{
    alpha := alpha
    pivot := pivot
    base_alpha := hbaseAlpha
    alpha_ne_pivot := hap
    base_sum := hsum
    lower_forward := ?_
    upper_forward := ?_ }⟩
  · filter_upwards [hlowerBarrier] with p hp
    exact hp (sq_nonneg p.2)
  · filter_upwards [hupperBarrier] with p hp
    exact hp zero_le_one

/-- Reflected fixed-forward germ when the upper returned normal is the
endpoint-colon side and the lower returned normal is ordinary transverse. -/
theorem nonempty_sixNodeOneFaceRawFixedForwardGermData_of_upperEndpointColon
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {m : ℝ}
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hsum : ∑ i : Fin 6, base i = 1) (hm : m < 1)
    (square : SixNodeOneFaceReturnedNormalPairSquareData
      lam base alpha pivot)
    (hlower : ContinuousAt
      (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hupper : ContinuousAt
      (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hlowerZero : sixNodeOneFaceCurrentLowerMovingNormal
      lam base alpha pivot (sixNodeOneFaceWeightChartOrigin alpha) = 0)
    (hupperZero : sixNodeOneFaceCurrentUpperMovingNormal
      lam base alpha pivot (sixNodeOneFaceWeightChartOrigin alpha) = 0)
    {colonAmp colonPrimary : SixNodeOneFaceWeightChartSpace alpha → ℝ}
    (hcolonAmp : ContDiffAt ℝ 2 colonAmp
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hcolonPrimary : ContinuousAt colonPrimary
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hcolon : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      square.upperResidual p = p.2 * colonAmp p +
        sixNodeOneFaceCurrentUpperMovingNormal
          lam base alpha pivot p * colonPrimary p)
    (hupperCoefficient : 0 < fderiv ℝ colonAmp
      (sixNodeOneFaceWeightChartOrigin alpha) (0, 1))
    (hlowerCoefficient : 0 < square.lowerResidual
      (sixNodeOneFaceWeightChartOrigin alpha)) :
    Nonempty (SixNodeOneFaceRawFixedForwardGermData lam base m) := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let lower := sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
  let upper := sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
  obtain ⟨upperR, upperQ, hupperR, hupperQ, hupperR0,
      hupperQ0, hupperJet⟩ :=
    exists_sixNodeOneFaceUpperReturnedNormal_amplitudeColon_of_witness
      square hlower hupper hlowerZero hupperZero hcolonAmp
        hcolonPrimary hcolon
  have hupperQPos : 0 < upperQ origin := by
    rw [hupperQ0]
    exact hupperCoefficient
  have hupperBarrier :=
    eventually_fixedMultiplier_forward_of_oneFaceIntrinsicSquareJet
      (x₀ := origin)
      (F := sixNodeOneFaceReturnedUpperMovingNormal lam base alpha pivot)
      (z := upper) (s := lower) (d := fun p ↦ p.2 ^ 2)
      (L := upperR) (a := fun _ ↦ 0) (cross := fun _ ↦ 0)
      (q := upperQ)
      (by simpa only [upper, origin] using hupper)
      (by simpa only [upper, origin] using hupperZero)
      (by simpa only [lower, origin] using hlower)
      (by simpa only [lower, origin] using hlowerZero)
      hupperR hupperR0 continuousAt_const continuousAt_const
      hupperQ.continuousAt hupperQPos hm (by
        filter_upwards [hupperJet] with p hp
        rw [hp]
        ring)
  have hlowerJet : ∀ᶠ p in nhds origin,
      sixNodeOneFaceReturnedLowerMovingNormal lam base alpha pivot p =
        lower p * 1 + lower p ^ 2 * square.lowerQuad p +
          lower p * upper p * square.lowerCross p +
            1 * upper p ^ 2 * square.lowerResidual p := by
    filter_upwards [square.lower_square] with p hp
    dsimp only [lower, upper]
    nlinarith
  have hlowerBarrier :=
    eventually_fixedMultiplier_forward_of_oneFaceIntrinsicSquareJet
      (x₀ := origin)
      (F := sixNodeOneFaceReturnedLowerMovingNormal lam base alpha pivot)
      (z := lower) (s := upper) (d := fun _ ↦ (1 : ℝ))
      (L := fun _ ↦ (1 : ℝ)) (a := square.lowerQuad)
      (cross := square.lowerCross) (q := square.lowerResidual)
      (by simpa only [lower, origin] using hlower)
      (by simpa only [lower, origin] using hlowerZero)
      (by simpa only [upper, origin] using hupper)
      (by simpa only [upper, origin] using hupperZero)
      continuousAt_const rfl
      square.lowerQuad_contDiffAt.continuousAt
      square.lowerCross_contDiffAt.continuousAt
      square.lowerResidual_contDiffAt.continuousAt hlowerCoefficient hm
      hlowerJet
  refine ⟨{
    alpha := alpha
    pivot := pivot
    base_alpha := hbaseAlpha
    alpha_ne_pivot := hap
    base_sum := hsum
    lower_forward := ?_
    upper_forward := ?_ }⟩
  · filter_upwards [hlowerBarrier] with p hp
    exact hp zero_le_one
  · filter_upwards [hupperBarrier] with p hp
    exact hp (sq_nonneg p.2)

/-! Explicit composition wrapper for callers that already have the reduced
colon witness. -/
theorem nonempty_sixNodeOneFaceRawFixedForwardGermData_of_reducedColon
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {m : ℝ}
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hsum : ∑ i : Fin 6, base i = 1) (hm : m < 1)
    (square : SixNodeOneFaceReturnedNormalPairSquareData
      lam base alpha pivot)
    (hlower : ContinuousAt
      (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hupper : ContinuousAt
      (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hlowerZero : sixNodeOneFaceCurrentLowerMovingNormal
      lam base alpha pivot (sixNodeOneFaceWeightChartOrigin alpha) = 0)
    (hupperZero : sixNodeOneFaceCurrentUpperMovingNormal
      lam base alpha pivot (sixNodeOneFaceWeightChartOrigin alpha) = 0)
    {colonAmp colonPrimary : SixNodeOneFaceWeightChartSpace alpha → ℝ}
    (hcolonAmp : ContDiffAt ℝ 2 colonAmp
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hcolonPrimary : ContinuousAt colonPrimary
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hcolon : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      square.lowerResidual p = p.2 * colonAmp p +
        sixNodeOneFaceCurrentLowerMovingNormal
          lam base alpha pivot p * colonPrimary p)
    (hlowerCoefficient : 0 < fderiv ℝ colonAmp
      (sixNodeOneFaceWeightChartOrigin alpha) (0, 1))
    (hupperCoefficient : 0 < square.upperResidual
      (sixNodeOneFaceWeightChartOrigin alpha)) :
    Nonempty (SixNodeOneFaceRawFixedForwardGermData lam base m) := by
  exact nonempty_sixNodeOneFaceRawFixedForwardGermData_of_lowerEndpointColon
    hbaseAlpha hap hsum hm square hlower hupper hlowerZero hupperZero
      hcolonAmp hcolonPrimary hcolon hlowerCoefficient hupperCoefficient

/-- Explicit reflected composition wrapper for callers with an upper
reduced-colon witness. -/
theorem nonempty_sixNodeOneFaceRawFixedForwardGermData_of_reflectedReducedColon
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {m : ℝ}
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hsum : ∑ i : Fin 6, base i = 1) (hm : m < 1)
    (square : SixNodeOneFaceReturnedNormalPairSquareData
      lam base alpha pivot)
    (hlower : ContinuousAt
      (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hupper : ContinuousAt
      (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hlowerZero : sixNodeOneFaceCurrentLowerMovingNormal
      lam base alpha pivot (sixNodeOneFaceWeightChartOrigin alpha) = 0)
    (hupperZero : sixNodeOneFaceCurrentUpperMovingNormal
      lam base alpha pivot (sixNodeOneFaceWeightChartOrigin alpha) = 0)
    {colonAmp colonPrimary : SixNodeOneFaceWeightChartSpace alpha → ℝ}
    (hcolonAmp : ContDiffAt ℝ 2 colonAmp
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hcolonPrimary : ContinuousAt colonPrimary
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hcolon : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      square.upperResidual p = p.2 * colonAmp p +
        sixNodeOneFaceCurrentUpperMovingNormal
          lam base alpha pivot p * colonPrimary p)
    (hupperCoefficient : 0 < fderiv ℝ colonAmp
      (sixNodeOneFaceWeightChartOrigin alpha) (0, 1))
    (hlowerCoefficient : 0 < square.lowerResidual
      (sixNodeOneFaceWeightChartOrigin alpha)) :
    Nonempty (SixNodeOneFaceRawFixedForwardGermData lam base m) := by
  exact nonempty_sixNodeOneFaceRawFixedForwardGermData_of_upperEndpointColon
    hbaseAlpha hap hsum hm square hlower hupper hlowerZero hupperZero
      hcolonAmp hcolonPrimary hcolon hupperCoefficient hlowerCoefficient

end

end ProofProject
