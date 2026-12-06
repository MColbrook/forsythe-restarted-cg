module

public import ProofProject.SixNodeOneFaceEndpointIncidence
public import ProofProject.SixNodeOneFaceRankTwoRegularSquare
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnDirectColon
public import ProofProject.PairSubmersionSquareCancellation

@[expose] public section


/-!
# Reduced endpoint colon on a rank-two one-face stratum

Face incidence and pair-submersion cancellation make the pure transverse
square coefficient vanish on the primary-normal sheet.  Scalar submersion
division then supplies the reduced-colon witness.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 5000000

/-- Reduced-colon witness for the lower returned normal when the deleted
spectral node is the upper recovered root. -/
theorem exists_sixNodeOneFaceLowerResidual_reducedColon_of_upperDeleted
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
    (rankTwo : SixNodeOneFaceMovingNormalPairSubmersionData
      lam base alpha pivot)
    (square : SixNodeOneFaceReturnedNormalPairSquareData
      lam base alpha pivot) :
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
  obtain ⟨hzA, hsA⟩ := analyticAt_sixNodeOneFaceCurrentMovingNormals
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
      henergyNext hK hrs
  have hz4 : ContDiffAt ℝ 4 z origin := by
    simpa only [z, origin] using hzA.contDiffAt
  have hs4 : ContDiffAt ℝ 4 s origin := by
    simpa only [s, origin] using hsA.contDiffAt
  have hzero := sixNodeOneFace_movingNormals_origin_eq_zero
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
      henergyNext hfixed hK hrs
  have hz0 : z origin = 0 := by simpa only [z, origin] using hzero.1
  have hs0 : s origin = 0 := by simpa only [s, origin] using hzero.2.1
  let face : sixNodeOneFaceRetainedTangent alpha →
      SixNodeOneFaceWeightChartSpace alpha := fun v ↦ (v, 0)
  have hfaceT : Tendsto face (nhds 0) (nhds origin) := by
    have hc : ContinuousAt face 0 := by fun_prop
    simpa [face, origin, sixNodeOneFaceWeightChartOrigin] using hc.tendsto
  have hsquareFace := hfaceT.eventually square.lower_square
  have hincidence :=
    eventually_sixNodeOneFaceReturnedLowerMovingNormal_eq_zero_on_zeroAmplitude
      (alpha := alpha) (pivot := pivot) hlam hap hbaseAlpha hsum hdet
        henergy hdetNext henergyNext hK hrs hsigma
  have hproduct : ∀ᶠ v : sixNodeOneFaceRetainedTangent alpha in nhds 0,
      z (v, 0) = 0 → s (v, 0) ^ 2 * square.lowerResidual (v, 0) = 0 := by
    filter_upwards [hsquareFace, hincidence] with v hv hface
    intro hzv
    have hreturned : sixNodeOneFaceReturnedLowerMovingNormal
        lam base alpha pivot (v, 0) = 0 := hface (by simpa only [z] using hzv)
    dsimp only [face] at hv
    rw [hreturned, show sixNodeOneFaceCurrentLowerMovingNormal
        lam base alpha pivot (v, 0) = 0 by simpa only [z] using hzv] at hv
    simp only [zero_sub, neg_zero, pow_two, zero_mul, zero_add] at hv
    simpa only [s, pow_two] using hv.symm
  have hface4 : ContDiffAt ℝ 4 face 0 := by
    fun_prop
  have hfaceF : HasFDerivAt face
      (ContinuousLinearMap.inl ℝ
        (sixNodeOneFaceRetainedTangent alpha) ℝ) 0 := by
    simpa only [face] using
      (hasFDerivAt_prodMk_left (𝕜 := ℝ)
        (0 : sixNodeOneFaceRetainedTangent alpha) (0 : ℝ))
  have hsFace1 : ContDiffAt ℝ 1 (fun v ↦ s (v, 0)) 0 := by
    have hs4' : ContDiffAt ℝ 4 s (face 0) := by
      simpa [face, origin, sixNodeOneFaceWeightChartOrigin] using hs4
    have hcomp : ContDiffAt ℝ 4 (fun v ↦ s (v, 0)) 0 := by
      simpa only [Function.comp_def, face] using hs4'.comp 0 hface4
    exact hcomp.of_le (by norm_num)
  have hzFace1 : ContDiffAt ℝ 1 (fun v ↦ z (v, 0)) 0 := by
    have hz4' : ContDiffAt ℝ 4 z (face 0) := by
      simpa [face, origin, sixNodeOneFaceWeightChartOrigin] using hz4
    have hcomp : ContDiffAt ℝ 4 (fun v ↦ z (v, 0)) 0 := by
      simpa only [Function.comp_def, face] using hz4'.comp 0 hface4
    exact hcomp.of_le (by norm_num)
  have hbFace0 : ContDiffAt ℝ 0
      (fun v ↦ square.lowerResidual (v, 0)) 0 := by
    have hb4' : ContDiffAt ℝ 4 square.lowerResidual (face 0) := by
      simpa [face, origin, sixNodeOneFaceWeightChartOrigin] using
        square.lowerResidual_contDiffAt
    have hcomp : ContDiffAt ℝ 4
        (fun v ↦ square.lowerResidual (v, 0)) 0 := by
      simpa only [Function.comp_def, face] using hb4'.comp 0 hface4
    exact hcomp.of_le (by norm_num)
  have hsFaceDeriv (v : sixNodeOneFaceRetainedTangent alpha) :
      (fderiv ℝ (fun u ↦ s (u, 0)) 0) v =
        (fderiv ℝ s origin) (v, 0) := by
    have hsDiff : DifferentiableAt ℝ s (face 0) := by
      simpa [face, origin, sixNodeOneFaceWeightChartOrigin] using
        hs4.differentiableAt (by norm_num)
    have hcomp := fderiv_comp (𝕜 := ℝ) 0 hsDiff
      (hface4.differentiableAt (by norm_num))
    have happ := congrArg (fun L ↦ L v) hcomp
    rw [hfaceF.fderiv] at happ
    simpa [Function.comp_def, face, origin,
      sixNodeOneFaceWeightChartOrigin] using happ
  have hzFaceDeriv (v : sixNodeOneFaceRetainedTangent alpha) :
      (fderiv ℝ (fun u ↦ z (u, 0)) 0) v =
        (fderiv ℝ z origin) (v, 0) := by
    have hzDiff : DifferentiableAt ℝ z (face 0) := by
      simpa [face, origin, sixNodeOneFaceWeightChartOrigin] using
        hz4.differentiableAt (by norm_num)
    have hcomp := fderiv_comp (𝕜 := ℝ) 0 hzDiff
      (hface4.differentiableAt (by norm_num))
    have happ := congrArg (fun L ↦ L v) hcomp
    rw [hfaceF.fderiv] at happ
    simpa [Function.comp_def, face, origin,
      sixNodeOneFaceWeightChartOrigin] using happ
  have hbzero : ∀ᶠ v : sixNodeOneFaceRetainedTangent alpha in nhds 0,
      z (v, 0) = 0 → square.lowerResidual (v, 0) = 0 :=
    eventually_eq_zero_on_normalZ_face_of_normalS_sq_mul_eq_zero
      (E := sixNodeOneFaceRetainedTangent alpha)
      (normalS := fun v ↦ s (v, 0))
      (normalZ := fun v ↦ z (v, 0))
      (b := fun v ↦ square.lowerResidual (v, 0))
      (x₀ := (0 : sixNodeOneFaceRetainedTangent alpha))
      (vS := rankTwo.upperVector) (vZ := rankTwo.lowerVector)
      hsFace1 hzFace1
      (by simpa [origin, sixNodeOneFaceWeightChartOrigin] using hs0)
      (by simpa [origin, sixNodeOneFaceWeightChartOrigin] using hz0)
      (by rw [hsFaceDeriv]; simpa only [s, origin] using rankTwo.upper_upper)
      (by rw [hsFaceDeriv]; simpa only [s, origin] using rankTwo.upper_lower)
      (by rw [hzFaceDeriv]; simpa only [z, origin] using rankTwo.lower_upper)
      (by rw [hzFaceDeriv]; simpa only [z, origin] using rankTwo.lower_lower)
      hbFace0 hproduct
  exact exists_reducedColon_of_face_scalar_submersion
    (P := sixNodeOneFaceRetainedTangent alpha)
    (b := square.lowerResidual) (z := z) (p₀ := 0)
    (v := rankTwo.lowerVector)
    square.lowerResidual_contDiffAt hz4
    (by simpa [origin, sixNodeOneFaceWeightChartOrigin] using hz0)
    (by rw [hzFaceDeriv]; simpa only [z, origin] using rankTwo.lower_lower)
    hbzero

/-- Reflected reduced-colon witness for the upper returned normal when the
deleted spectral node is the lower recovered root. -/
theorem exists_sixNodeOneFaceUpperResidual_reducedColon_of_lowerDeleted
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
    (rankTwo : SixNodeOneFaceMovingNormalPairSubmersionData
      lam base alpha pivot)
    (square : SixNodeOneFaceReturnedNormalPairSquareData
      lam base alpha pivot) :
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
  obtain ⟨hlowerA, hupperA⟩ := analyticAt_sixNodeOneFaceCurrentMovingNormals
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
      henergyNext hK hrs
  have hz4 : ContDiffAt ℝ 4 z origin := by
    simpa only [z, origin] using hupperA.contDiffAt
  have hs4 : ContDiffAt ℝ 4 s origin := by
    simpa only [s, origin] using hlowerA.contDiffAt
  have hzero := sixNodeOneFace_movingNormals_origin_eq_zero
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
      henergyNext hfixed hK hrs
  have hz0 : z origin = 0 := by simpa only [z, origin] using hzero.2.1
  have hs0 : s origin = 0 := by simpa only [s, origin] using hzero.1
  let face : sixNodeOneFaceRetainedTangent alpha →
      SixNodeOneFaceWeightChartSpace alpha := fun v ↦ (v, 0)
  have hfaceT : Tendsto face (nhds 0) (nhds origin) := by
    have hc : ContinuousAt face 0 := by fun_prop
    simpa [face, origin, sixNodeOneFaceWeightChartOrigin] using hc.tendsto
  have hsquareFace := hfaceT.eventually square.upper_square
  have hincidence :=
    eventually_sixNodeOneFaceReturnedUpperMovingNormal_eq_zero_on_zeroAmplitude
      (alpha := alpha) (pivot := pivot) hlam hap hbaseAlpha hsum hdet
        henergy hdetNext henergyNext hK hrs hrho
  have hproduct : ∀ᶠ v : sixNodeOneFaceRetainedTangent alpha in nhds 0,
      z (v, 0) = 0 → s (v, 0) ^ 2 * square.upperResidual (v, 0) = 0 := by
    filter_upwards [hsquareFace, hincidence] with v hv hface
    intro hzv
    have hreturned : sixNodeOneFaceReturnedUpperMovingNormal
        lam base alpha pivot (v, 0) = 0 := hface (by simpa only [z] using hzv)
    dsimp only [face] at hv
    rw [hreturned, show sixNodeOneFaceCurrentUpperMovingNormal
        lam base alpha pivot (v, 0) = 0 by simpa only [z] using hzv] at hv
    simp only [zero_sub, neg_zero, pow_two, zero_mul, zero_add] at hv
    simpa only [s, pow_two] using hv.symm
  have hface4 : ContDiffAt ℝ 4 face 0 := by
    fun_prop
  have hfaceF : HasFDerivAt face
      (ContinuousLinearMap.inl ℝ
        (sixNodeOneFaceRetainedTangent alpha) ℝ) 0 := by
    simpa only [face] using
      (hasFDerivAt_prodMk_left (𝕜 := ℝ)
        (0 : sixNodeOneFaceRetainedTangent alpha) (0 : ℝ))
  have hsFace1 : ContDiffAt ℝ 1 (fun v ↦ s (v, 0)) 0 := by
    have hs4' : ContDiffAt ℝ 4 s (face 0) := by
      simpa [face, origin, sixNodeOneFaceWeightChartOrigin] using hs4
    have hcomp : ContDiffAt ℝ 4 (fun v ↦ s (v, 0)) 0 := by
      simpa only [Function.comp_def, face] using hs4'.comp 0 hface4
    exact hcomp.of_le (by norm_num)
  have hzFace1 : ContDiffAt ℝ 1 (fun v ↦ z (v, 0)) 0 := by
    have hz4' : ContDiffAt ℝ 4 z (face 0) := by
      simpa [face, origin, sixNodeOneFaceWeightChartOrigin] using hz4
    have hcomp : ContDiffAt ℝ 4 (fun v ↦ z (v, 0)) 0 := by
      simpa only [Function.comp_def, face] using hz4'.comp 0 hface4
    exact hcomp.of_le (by norm_num)
  have hbFace0 : ContDiffAt ℝ 0
      (fun v ↦ square.upperResidual (v, 0)) 0 := by
    have hb4' : ContDiffAt ℝ 4 square.upperResidual (face 0) := by
      simpa [face, origin, sixNodeOneFaceWeightChartOrigin] using
        square.upperResidual_contDiffAt
    have hcomp : ContDiffAt ℝ 4
        (fun v ↦ square.upperResidual (v, 0)) 0 := by
      simpa only [Function.comp_def, face] using hb4'.comp 0 hface4
    exact hcomp.of_le (by norm_num)
  have hsFaceDeriv (v : sixNodeOneFaceRetainedTangent alpha) :
      (fderiv ℝ (fun u ↦ s (u, 0)) 0) v =
        (fderiv ℝ s origin) (v, 0) := by
    have hsDiff : DifferentiableAt ℝ s (face 0) := by
      simpa [face, origin, sixNodeOneFaceWeightChartOrigin] using
        hs4.differentiableAt (by norm_num)
    have hcomp := fderiv_comp (𝕜 := ℝ) 0 hsDiff
      (hface4.differentiableAt (by norm_num))
    have happ := congrArg (fun L ↦ L v) hcomp
    rw [hfaceF.fderiv] at happ
    simpa [Function.comp_def, face, origin,
      sixNodeOneFaceWeightChartOrigin] using happ
  have hzFaceDeriv (v : sixNodeOneFaceRetainedTangent alpha) :
      (fderiv ℝ (fun u ↦ z (u, 0)) 0) v =
        (fderiv ℝ z origin) (v, 0) := by
    have hzDiff : DifferentiableAt ℝ z (face 0) := by
      simpa [face, origin, sixNodeOneFaceWeightChartOrigin] using
        hz4.differentiableAt (by norm_num)
    have hcomp := fderiv_comp (𝕜 := ℝ) 0 hzDiff
      (hface4.differentiableAt (by norm_num))
    have happ := congrArg (fun L ↦ L v) hcomp
    rw [hfaceF.fderiv] at happ
    simpa [Function.comp_def, face, origin,
      sixNodeOneFaceWeightChartOrigin] using happ
  have hbzero : ∀ᶠ v : sixNodeOneFaceRetainedTangent alpha in nhds 0,
      z (v, 0) = 0 → square.upperResidual (v, 0) = 0 :=
    eventually_eq_zero_on_normalZ_face_of_normalS_sq_mul_eq_zero
      (E := sixNodeOneFaceRetainedTangent alpha)
      (normalS := fun v ↦ s (v, 0))
      (normalZ := fun v ↦ z (v, 0))
      (b := fun v ↦ square.upperResidual (v, 0))
      (x₀ := (0 : sixNodeOneFaceRetainedTangent alpha))
      (vS := rankTwo.lowerVector) (vZ := rankTwo.upperVector)
      hsFace1 hzFace1
      (by simpa [origin, sixNodeOneFaceWeightChartOrigin] using hs0)
      (by simpa [origin, sixNodeOneFaceWeightChartOrigin] using hz0)
      (by rw [hsFaceDeriv]; simpa only [s, origin] using rankTwo.lower_lower)
      (by rw [hsFaceDeriv]; simpa only [s, origin] using rankTwo.lower_upper)
      (by rw [hzFaceDeriv]; simpa only [z, origin] using rankTwo.upper_lower)
      (by rw [hzFaceDeriv]; simpa only [z, origin] using rankTwo.upper_upper)
      hbFace0 hproduct
  exact exists_reducedColon_of_face_scalar_submersion
    (P := sixNodeOneFaceRetainedTangent alpha)
    (b := square.upperResidual) (z := z) (p₀ := 0)
    (v := rankTwo.upperVector)
    square.upperResidual_contDiffAt hz4
    (by simpa [origin, sixNodeOneFaceWeightChartOrigin] using hz0)
    (by rw [hzFaceDeriv]; simpa only [z, origin] using rankTwo.upper_upper)
    hbzero

end

end ProofProject
