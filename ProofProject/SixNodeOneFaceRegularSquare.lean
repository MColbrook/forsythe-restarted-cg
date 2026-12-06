module

public import ProofProject.SixNodeOneFaceMovingNormalJets
public import ProofProject.SmoothPairSubmersionSquareDivision

@[expose] public section


/-!
# Rank-two square division in the one-face signed chart

At a one-loss fixed state whose two moving normals have ordinary rank two,
the collision-safe nearby corner jets give a pair-square expansion
for both returned-normal increments. This is the analytic part of the
one-face fixed-forward argument; the endpoint-face colon and the positive
transverse coefficient are kept separate.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 4000000

/-- Two horizontal tangent vectors normalizing the lower/upper moving-normal
pair in the one-face chart. -/
structure SixNodeOneFaceMovingNormalPairSubmersionData
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6) where
  upperVector : sixNodeOneFaceRetainedTangent alpha
  lowerVector : sixNodeOneFaceRetainedTangent alpha
  upper_upper :
    fderiv ℝ
      (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
        (sixNodeOneFaceWeightChartOrigin alpha) (upperVector, 0) = 1
  upper_lower :
    fderiv ℝ
      (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
        (sixNodeOneFaceWeightChartOrigin alpha) (lowerVector, 0) = 0
  lower_upper :
    fderiv ℝ
      (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
        (sixNodeOneFaceWeightChartOrigin alpha) (upperVector, 0) = 0
  lower_lower :
    fderiv ℝ
      (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
        (sixNodeOneFaceWeightChartOrigin alpha) (lowerVector, 0) = 1

/-- Pair-square expansions of the two returned-normal increments. -/
structure SixNodeOneFaceReturnedNormalPairSquareData
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6) where
  lowerQuad : SixNodeOneFaceWeightChartSpace alpha → ℝ
  lowerCross : SixNodeOneFaceWeightChartSpace alpha → ℝ
  lowerResidual : SixNodeOneFaceWeightChartSpace alpha → ℝ
  upperQuad : SixNodeOneFaceWeightChartSpace alpha → ℝ
  upperCross : SixNodeOneFaceWeightChartSpace alpha → ℝ
  upperResidual : SixNodeOneFaceWeightChartSpace alpha → ℝ
  lowerQuad_contDiffAt : ContDiffAt ℝ 4 lowerQuad
    (sixNodeOneFaceWeightChartOrigin alpha)
  lowerCross_contDiffAt : ContDiffAt ℝ 4 lowerCross
    (sixNodeOneFaceWeightChartOrigin alpha)
  lowerResidual_contDiffAt : ContDiffAt ℝ 4 lowerResidual
    (sixNodeOneFaceWeightChartOrigin alpha)
  upperQuad_contDiffAt : ContDiffAt ℝ 4 upperQuad
    (sixNodeOneFaceWeightChartOrigin alpha)
  upperCross_contDiffAt : ContDiffAt ℝ 4 upperCross
    (sixNodeOneFaceWeightChartOrigin alpha)
  upperResidual_contDiffAt : ContDiffAt ℝ 4 upperResidual
    (sixNodeOneFaceWeightChartOrigin alpha)
  lower_square : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
    sixNodeOneFaceReturnedLowerMovingNormal lam base alpha pivot p -
          sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot p =
      sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot p ^ 2 *
          lowerQuad p +
        sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot p *
            sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot p *
          lowerCross p +
        sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot p ^ 2 *
          lowerResidual p
  upper_square : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
    sixNodeOneFaceReturnedUpperMovingNormal lam base alpha pivot p -
          sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot p =
      sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot p ^ 2 *
          upperQuad p +
        sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot p *
            sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot p *
          upperCross p +
        sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot p ^ 2 *
          upperResidual p

/-- Ordinary rank two of the moving-normal pair produces the complete
pair-square expansions from the nearby fixed-locus corner jets. -/
theorem
    nonempty_sixNodeOneFaceReturnedNormalPairSquareData_of_pairSubmersion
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
    (rankTwo : SixNodeOneFaceMovingNormalPairSubmersionData
      lam base alpha pivot) :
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
  have hlowerF : AnalyticAt ℝ lowerF origin := by
    exact hlowerReturned.sub hlowerCurrent
  have hupperF : AnalyticAt ℝ upperF origin := by
    exact hupperReturned.sub hupperCurrent
  have hnorm0 := sixNodeOneFace_movingNormals_origin_eq_zero
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
      henergyNext hfixed hK hrs
  have hcorner := eventually_sixNodeOneFaceMovingNormalIncrement_cornerJets
    (alpha := alpha) (pivot := pivot) hlam hap hbaseAlpha hbaseRetained
      hsum hdet henergy hdetNext henergyNext hK hrs
  dsimp only at hcorner
  have hlowerCorner : ∀ᶠ p in nhds origin,
      lowerS p = 0 → lowerZ p = 0 →
        lowerF p = 0 ∧ fderiv ℝ lowerF p = 0 := by
    filter_upwards [hcorner] with p hp
    intro hupper hlower
    have hp' := hp hlower hupper
    exact ⟨hp'.1.1, hp'.1.2.fderiv⟩
  have hupperCorner : ∀ᶠ p in nhds origin,
      upperS p = 0 → upperZ p = 0 →
        upperF p = 0 ∧ fderiv ℝ upperF p = 0 := by
    filter_upwards [hcorner] with p hp
    intro hlower hupper
    have hp' := hp hlower hupper
    exact ⟨hp'.2.1, hp'.2.2.fderiv⟩
  obtain ⟨lowerQuad, lowerCross, lowerResidual,
      hlowerQuad, hlowerCross, hlowerResidual, hlowerSquare⟩ :=
    exists_contDiffAt_pair_sq_decomposition_of_pair_submersion
      (n := 4) (normalS := lowerS) (normalZ := lowerZ) (f := lowerF)
      hupperCurrent.contDiffAt hlowerCurrent.contDiffAt
      (by simpa only [lowerS, origin] using hnorm0.2.1)
      (by simpa only [lowerZ, origin] using hnorm0.1)
      (by simpa only [lowerS, origin] using rankTwo.upper_upper)
      (by simpa only [lowerS, origin] using rankTwo.upper_lower)
      (by simpa only [lowerZ, origin] using rankTwo.lower_upper)
      (by simpa only [lowerZ, origin] using rankTwo.lower_lower)
      hlowerF.contDiffAt
      hlowerCorner
  obtain ⟨upperQuad, upperCross, upperResidual,
      hupperQuad, hupperCross, hupperResidual, hupperSquare⟩ :=
    exists_contDiffAt_pair_sq_decomposition_of_pair_submersion
      (n := 4) (normalS := upperS) (normalZ := upperZ) (f := upperF)
      hlowerCurrent.contDiffAt hupperCurrent.contDiffAt
      (by simpa only [upperS, origin] using hnorm0.1)
      (by simpa only [upperZ, origin] using hnorm0.2.1)
      (by simpa only [upperS, origin] using rankTwo.lower_lower)
      (by simpa only [upperS, origin] using rankTwo.lower_upper)
      (by simpa only [upperZ, origin] using rankTwo.upper_lower)
      (by simpa only [upperZ, origin] using rankTwo.upper_upper)
      hupperF.contDiffAt
      hupperCorner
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

end

end ProofProject
