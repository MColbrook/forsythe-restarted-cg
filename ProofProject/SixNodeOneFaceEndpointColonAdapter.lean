module

public import ProofProject.SixNodeOneFaceRegularSquare
public import ProofProject.SixNodeOneFaceFixedForwardCompactness
public import ProofProject.SixNodeOneFaceFixedMultiplierBarrier
public import ProofProject.SixNodeSignedSourceColonBasePromotion

@[expose] public section


/-!
# Endpoint-colon promotion for the one-face normals

This module performs the formal part of colon-ideal identity in the one-loss chart. A
chosen reduced-colon witness for the pure transverse coefficient is promoted,
using signed-amplitude evenness, to the required amplitude-square factor. It
also retains the exact base value of the promoted coefficient.
-/

namespace ProofProject

noncomputable section

open Filter

/-- Lower one-face endpoint-colon promotion.  The only geometric
input left is the displayed reduced-colon representation of
`square.lowerResidual`. -/
theorem exists_sixNodeOneFaceLowerReturnedNormal_amplitudeColon_of_witness
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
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
          lam base alpha pivot p * colonPrimary p) :
    ∃ R q : SixNodeOneFaceWeightChartSpace alpha → ℝ,
      ContinuousAt R (sixNodeOneFaceWeightChartOrigin alpha) ∧
      Continuous q ∧
      R (sixNodeOneFaceWeightChartOrigin alpha) = 1 ∧
      q (sixNodeOneFaceWeightChartOrigin alpha) =
        fderiv ℝ colonAmp (sixNodeOneFaceWeightChartOrigin alpha) (0, 1) ∧
      ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
        sixNodeOneFaceReturnedLowerMovingNormal lam base alpha pivot p =
          sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot p * R p +
            p.2 ^ 2 *
              sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot p ^ 2 * q p := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let F := sixNodeOneFaceReturnedLowerMovingNormal lam base alpha pivot
  let z := sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
  let s := sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
  have hFEven : (fun p : SixNodeOneFaceWeightChartSpace alpha ↦
      F (p.1, -p.2)) =ᶠ[nhds origin] F := by
    filter_upwards [] with p
    exact (sixNodeOneFace_movingNormals_neg
      lam base alpha pivot p.1 p.2).2.2.1
  have hzEven : (fun p : SixNodeOneFaceWeightChartSpace alpha ↦
      z (p.1, -p.2)) =ᶠ[nhds origin] z := by
    filter_upwards [] with p
    exact (sixNodeOneFace_movingNormals_neg
      lam base alpha pivot p.1 p.2).1
  have hsEven : (fun p : SixNodeOneFaceWeightChartSpace alpha ↦
      s (p.1, -p.2)) =ᶠ[nhds origin] s := by
    filter_upwards [] with p
    exact (sixNodeOneFace_movingNormals_neg
      lam base alpha pivot p.1 p.2).2.1
  have hsquare : ∀ᶠ p in nhds origin,
      F p - z p = z p ^ 2 * square.lowerQuad p +
        z p * s p * square.lowerCross p +
          s p ^ 2 * square.lowerResidual p := by
    simpa only [F, z, s, origin] using square.lower_square
  exact exists_continuousAt_even_quadratic_sq_colon_with_transverse_base
    (p₀ := (0 : sixNodeOneFaceRetainedTangent alpha))
    (F := F) (z := z) (s := s)
    (quad := square.lowerQuad) (cross := square.lowerCross)
    (b := square.lowerResidual) (a := colonAmp) (c := colonPrimary)
    (by simpa [sixNodeOneFaceWeightChartOrigin, z, origin] using hlower)
    (by simpa [sixNodeOneFaceWeightChartOrigin, s, origin] using hupper)
    square.lowerQuad_contDiffAt.continuousAt
    square.lowerCross_contDiffAt.continuousAt
    hcolonAmp hcolonPrimary
    (by simpa [sixNodeOneFaceWeightChartOrigin, z, origin] using hlowerZero)
    (by simpa [sixNodeOneFaceWeightChartOrigin, s, origin] using hupperZero)
    hsquare hcolon hFEven hzEven hsEven

/-- Reflected upper one-face endpoint-colon promotion. -/
theorem exists_sixNodeOneFaceUpperReturnedNormal_amplitudeColon_of_witness
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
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
          lam base alpha pivot p * colonPrimary p) :
    ∃ R q : SixNodeOneFaceWeightChartSpace alpha → ℝ,
      ContinuousAt R (sixNodeOneFaceWeightChartOrigin alpha) ∧
      Continuous q ∧
      R (sixNodeOneFaceWeightChartOrigin alpha) = 1 ∧
      q (sixNodeOneFaceWeightChartOrigin alpha) =
        fderiv ℝ colonAmp (sixNodeOneFaceWeightChartOrigin alpha) (0, 1) ∧
      ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
        sixNodeOneFaceReturnedUpperMovingNormal lam base alpha pivot p =
          sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot p * R p +
            p.2 ^ 2 *
              sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot p ^ 2 * q p := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let F := sixNodeOneFaceReturnedUpperMovingNormal lam base alpha pivot
  let z := sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
  let s := sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
  have hFEven : (fun p : SixNodeOneFaceWeightChartSpace alpha ↦
      F (p.1, -p.2)) =ᶠ[nhds origin] F := by
    filter_upwards [] with p
    exact (sixNodeOneFace_movingNormals_neg
      lam base alpha pivot p.1 p.2).2.2.2
  have hzEven : (fun p : SixNodeOneFaceWeightChartSpace alpha ↦
      z (p.1, -p.2)) =ᶠ[nhds origin] z := by
    filter_upwards [] with p
    exact (sixNodeOneFace_movingNormals_neg
      lam base alpha pivot p.1 p.2).2.1
  have hsEven : (fun p : SixNodeOneFaceWeightChartSpace alpha ↦
      s (p.1, -p.2)) =ᶠ[nhds origin] s := by
    filter_upwards [] with p
    exact (sixNodeOneFace_movingNormals_neg
      lam base alpha pivot p.1 p.2).1
  have hsquare : ∀ᶠ p in nhds origin,
      F p - z p = z p ^ 2 * square.upperQuad p +
        z p * s p * square.upperCross p +
          s p ^ 2 * square.upperResidual p := by
    simpa only [F, z, s, origin] using square.upper_square
  exact exists_continuousAt_even_quadratic_sq_colon_with_transverse_base
    (p₀ := (0 : sixNodeOneFaceRetainedTangent alpha))
    (F := F) (z := z) (s := s)
    (quad := square.upperQuad) (cross := square.upperCross)
    (b := square.upperResidual) (a := colonAmp) (c := colonPrimary)
    (by simpa [sixNodeOneFaceWeightChartOrigin, z, origin] using hupper)
    (by simpa [sixNodeOneFaceWeightChartOrigin, s, origin] using hlower)
    square.upperQuad_contDiffAt.continuousAt
    square.upperCross_contDiffAt.continuousAt
    hcolonAmp hcolonPrimary
    (by simpa [sixNodeOneFaceWeightChartOrigin, z, origin] using hupperZero)
    (by simpa [sixNodeOneFaceWeightChartOrigin, s, origin] using hlowerZero)
    hsquare hcolon hFEven hzEven hsEven

/-- The paired reduced-colon witnesses, with their two positive transverse
derivatives, already give the one-face fixed-forward germ. Thus a
completion provider need not retain any of the auxiliary square coefficients
or promoted functions. -/
theorem nonempty_sixNodeOneFaceRawFixedForwardGermData_of_colonWitnesses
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
    {lowerColonAmp lowerColonPrimary upperColonAmp upperColonPrimary :
      SixNodeOneFaceWeightChartSpace alpha → ℝ}
    (hlowerColonAmp : ContDiffAt ℝ 2 lowerColonAmp
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hlowerColonPrimary : ContinuousAt lowerColonPrimary
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hupperColonAmp : ContDiffAt ℝ 2 upperColonAmp
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hupperColonPrimary : ContinuousAt upperColonPrimary
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hlowerColon : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      square.lowerResidual p = p.2 * lowerColonAmp p +
        sixNodeOneFaceCurrentLowerMovingNormal
          lam base alpha pivot p * lowerColonPrimary p)
    (hupperColon : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      square.upperResidual p = p.2 * upperColonAmp p +
        sixNodeOneFaceCurrentUpperMovingNormal
          lam base alpha pivot p * upperColonPrimary p)
    (hlowerPos : 0 < fderiv ℝ lowerColonAmp
      (sixNodeOneFaceWeightChartOrigin alpha) (0, 1))
    (hupperPos : 0 < fderiv ℝ upperColonAmp
      (sixNodeOneFaceWeightChartOrigin alpha) (0, 1)) :
    Nonempty (SixNodeOneFaceRawFixedForwardGermData lam base m) := by
  obtain ⟨lowerR, lowerQ, hlowerR, hlowerQ, hlowerR0,
      hlowerQ0, hlowerForm⟩ :=
    exists_sixNodeOneFaceLowerReturnedNormal_amplitudeColon_of_witness
      square hlower hupper hlowerZero hupperZero hlowerColonAmp
        hlowerColonPrimary hlowerColon
  obtain ⟨upperR, upperQ, hupperR, hupperQ, hupperR0,
      hupperQ0, hupperForm⟩ :=
    exists_sixNodeOneFaceUpperReturnedNormal_amplitudeColon_of_witness
      square hlower hupper hlowerZero hupperZero hupperColonAmp
        hupperColonPrimary hupperColon
  have hlowerQPos : 0 < lowerQ (sixNodeOneFaceWeightChartOrigin alpha) := by
    rw [hlowerQ0]
    exact hlowerPos
  have hupperQPos : 0 < upperQ (sixNodeOneFaceWeightChartOrigin alpha) := by
    rw [hupperQ0]
    exact hupperPos
  have hlowerForward :=
    eventually_fixedMultiplier_forward_of_oneFaceIntrinsicSquareJet
      (x₀ := sixNodeOneFaceWeightChartOrigin alpha)
      (F := sixNodeOneFaceReturnedLowerMovingNormal lam base alpha pivot)
      (z := sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
      (s := sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
      (d := fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.2 ^ 2)
      (L := lowerR) (a := fun _ ↦ 0) (cross := fun _ ↦ 0)
      (q := lowerQ) hlower hlowerZero hupper hupperZero
      hlowerR hlowerR0 continuousAt_const continuousAt_const
      hlowerQ.continuousAt hlowerQPos hm (by
        filter_upwards [hlowerForm] with p hp
        rw [hp]
        ring)
  have hupperForward :=
    eventually_fixedMultiplier_forward_of_oneFaceIntrinsicSquareJet
      (x₀ := sixNodeOneFaceWeightChartOrigin alpha)
      (F := sixNodeOneFaceReturnedUpperMovingNormal lam base alpha pivot)
      (z := sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
      (s := sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
      (d := fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.2 ^ 2)
      (L := upperR) (a := fun _ ↦ 0) (cross := fun _ ↦ 0)
      (q := upperQ) hupper hupperZero hlower hlowerZero
      hupperR hupperR0 continuousAt_const continuousAt_const
      hupperQ.continuousAt hupperQPos hm (by
        filter_upwards [hupperForm] with p hp
        rw [hp]
        ring)
  refine ⟨{
    alpha := alpha
    pivot := pivot
    base_alpha := hbaseAlpha
    alpha_ne_pivot := hap
    base_sum := hsum
    lower_forward := ?_
    upper_forward := ?_ }⟩
  · filter_upwards [hlowerForward] with p hp
    exact hp (sq_nonneg p.2)
  · filter_upwards [hupperForward] with p hp
    exact hp (sq_nonneg p.2)

end

end ProofProject
