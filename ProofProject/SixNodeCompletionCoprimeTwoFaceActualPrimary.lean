module

public import ProofProject.SixNodeCompletionSignedEndpointSourceAdapter
public import ProofProject.SixNodeCompletionRawRootColonSampling
public import ProofProject.SixNodeCompletionEventualActualScalarColon

@[expose] public section


/-!
# Actual-primary sampling at a coprime two-face cluster

The existing signed moving-normal germ already gives the exact paired
scalar-colon equations on a sequence converging to a coprime corner.  Here
we retain its primary limits, compare them with the ordinary actual-weight
principals, bound the transverse samples, and package one uniform tail.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

namespace SixNodePseudoOrbitFactorSequenceData

set_option maxHeartbeats 8000000

theorem
    exists_shift_uniformCurrentReturnRootNormalForm_with_actualPrimaryTendsto_of_coprimeTwoFace
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {gamma beta pivot : Fin 6}
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    (hw : Tendsto w atTop (nhds base)) :
    ∃ N : ℕ, ∃ uniform :
        UniformCurrentReturnRootNormalForm hord (data.shift N),
      Tendsto (fun n ↦ uniform.normalForm.coefficientRho n -
          sixNodeLowerRootPrincipalCoefficient
            lam (w (N + n)) (rho (N + n)) (sigma (N + n)))
        atTop (nhds 0) ∧
      Tendsto (fun n ↦ uniform.normalForm.coefficientSigma n -
          sixNodeUpperRootPrincipalCoefficient
            lam (w (N + n)) (rho (N + n)) (sigma (N + n)))
        atTop (nhds 0) := by
  let target₀ := sixNodeSignedEndpointJointCoordinateMap
    lam base gamma beta pivot 0
  let inv := sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) hord.injective hgb hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hbaseSum hfixed hcoprime
  let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
    (pivot := pivot) hord.injective hgb horder hbaseGamma hbaseBeta hdet
      henergy hdetNext henergyNext hbaseSum hfixed hcoprime
  let source : ℕ → SixNodeSignedEndpointParameterizedSource gamma beta :=
    fun n ↦ sixNodeSignedEndpointSourceOfWeight
      base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
        (w n) (hwSum n)
  let target : ℕ → SixNodeSignedEndpointParameterizedTarget := fun n ↦
    sixNodeSignedEndpointMovingNormalCoordinateMap
      lam base gamma beta pivot inv
        (sixNodeSignedEndpointJointCoordinateMap
          lam base gamma beta pivot (source n))
  obtain ⟨lowerPrimaryGerm, upperPrimaryGerm,
      lowerTransverseGerm, upperTransverseGerm,
      hlowerPrimaryCont, hupperPrimaryCont,
      hlowerTransverseCont, hupperTransverseCont,
      hlowerPrimaryZero, hupperPrimaryZero, htarget, hcolon⟩ :=
    data.exists_eventually_signedEndpointScalarColonEquations
      hord hgamma hbeta hgb hgp hbp horder hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hdetNext henergyNext hbaseSum hfixed
          hcoprime hwSum hwNonneg hw
  let lowerPrimary : ℕ → ℝ := fun n ↦ lowerPrimaryGerm (target n)
  let upperPrimary : ℕ → ℝ := fun n ↦ upperPrimaryGerm (target n)
  let lowerTransverse : ℕ → ℝ := fun n ↦ lowerTransverseGerm (target n)
  let upperTransverse : ℕ → ℝ := fun n ↦ upperTransverseGerm (target n)
  have hroots := data.currentRoots_tendsto_of_twoFace_weightTendsto
    hord hbaseGamma hbaseBeta hgb hgp hbp horder hbaseSum hdet henergy
      hwSum hwNonneg hw
  have hstate : Tendsto (fun n ↦ (w n, (rho n, sigma n))) atTop
      (nhds (base, (lam gamma, lam beta))) :=
    hw.prodMk_nhds (hroots.1.prodMk_nhds hroots.2)
  have hlowerPrimaryLimit : Tendsto lowerPrimary atTop
      (nhds (sixNodeLowerRootRegularizedPrincipalCoefficient
        lam base (lam gamma) (lam beta))) := by
    have h := hlowerPrimaryCont.tendsto.comp htarget
    rw [hlowerPrimaryZero] at h
    simpa only [Function.comp_def, lowerPrimary] using h
  have hupperPrimaryLimit : Tendsto upperPrimary atTop
      (nhds (sixNodeUpperRootRegularizedPrincipalCoefficient
        lam base (lam gamma) (lam beta))) := by
    have h := hupperPrimaryCont.tendsto.comp htarget
    rw [hupperPrimaryZero] at h
    simpa only [Function.comp_def, upperPrimary] using h
  have hlowerRegularized : Tendsto (fun n ↦
      sixNodeLowerRootRegularizedPrincipalCoefficient
        lam (w n) (rho n) (sigma n)) atTop
      (nhds (sixNodeLowerRootRegularizedPrincipalCoefficient
        lam base (lam gamma) (lam beta))) :=
    (contDiffAt_sixNodeLowerRootRegularizedPrincipalCoefficient
      hdet henergy horder.ne).continuousAt.tendsto.comp hstate
  have hupperRegularized : Tendsto (fun n ↦
      sixNodeUpperRootRegularizedPrincipalCoefficient
        lam (w n) (rho n) (sigma n)) atTop
      (nhds (sixNodeUpperRootRegularizedPrincipalCoefficient
        lam base (lam gamma) (lam beta))) :=
    (contDiffAt_sixNodeUpperRootRegularizedPrincipalCoefficient
      hdet henergy horder.ne).continuousAt.tendsto.comp hstate
  have hlowerTracking : Tendsto (fun n ↦ lowerPrimary n -
      sixNodeLowerRootPrincipalCoefficient lam (w n) (rho n) (sigma n))
      atTop (nhds 0) := by
    have h := hlowerPrimaryLimit.sub hlowerRegularized
    simpa only [sub_self] using h.congr'
      (Filter.Eventually.of_forall fun n ↦ by
        rw [(data.rootPrincipalCoefficients_eq_regularized hord n).1])
  have hupperTracking : Tendsto (fun n ↦ upperPrimary n -
      sixNodeUpperRootPrincipalCoefficient lam (w n) (rho n) (sigma n))
      atTop (nhds 0) := by
    have h := hupperPrimaryLimit.sub hupperRegularized
    simpa only [sub_self] using h.congr'
      (Filter.Eventually.of_forall fun n ↦ by
        rw [(data.rootPrincipalCoefficients_eq_regularized hord n).2])
  have hlowerTransverseLimit : Tendsto lowerTransverse atTop
      (nhds (lowerTransverseGerm target₀)) := by
    simpa only [Function.comp_def, lowerTransverse] using
      hlowerTransverseCont.tendsto.comp htarget
  have hupperTransverseLimit : Tendsto upperTransverse atTop
      (nhds (upperTransverseGerm target₀)) := by
    simpa only [Function.comp_def, upperTransverse] using
      hupperTransverseCont.tendsto.comp htarget
  let crossBound := max (|lowerTransverseGerm target₀| + 1)
    (|upperTransverseGerm target₀| + 1)
  have hcrossBound : 0 ≤ crossBound := by
    exact le_trans (abs_nonneg (lowerTransverseGerm target₀)) <|
      le_trans (le_add_of_nonneg_right zero_le_one) (le_max_left _ _)
  have hlowerBound : ∀ᶠ n in atTop,
      |lowerTransverse n| ≤ |lowerTransverseGerm target₀| + 1 := by
    have hball := hlowerTransverseLimit.eventually
      (Metric.ball_mem_nhds (lowerTransverseGerm target₀)
        (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hball] with n hn
    have hdist : |lowerTransverse n - lowerTransverseGerm target₀| < 1 := by
      simpa only [Real.dist_eq] using hn
    calc
      |lowerTransverse n| =
          |(lowerTransverse n - lowerTransverseGerm target₀) +
            lowerTransverseGerm target₀| := by ring_nf
      _ ≤ |lowerTransverse n - lowerTransverseGerm target₀| +
          |lowerTransverseGerm target₀| := abs_add_le _ _
      _ ≤ |lowerTransverseGerm target₀| + 1 := by linarith
  have hupperBound : ∀ᶠ n in atTop,
      |upperTransverse n| ≤ |upperTransverseGerm target₀| + 1 := by
    have hball := hupperTransverseLimit.eventually
      (Metric.ball_mem_nhds (upperTransverseGerm target₀)
        (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hball] with n hn
    have hdist : |upperTransverse n - upperTransverseGerm target₀| < 1 := by
      simpa only [Real.dist_eq] using hn
    calc
      |upperTransverse n| =
          |(upperTransverse n - upperTransverseGerm target₀) +
            upperTransverseGerm target₀| := by ring_nf
      _ ≤ |upperTransverse n - upperTransverseGerm target₀| +
          |upperTransverseGerm target₀| := abs_add_le _ _
      _ ≤ |upperTransverseGerm target₀| + 1 := by linarith
  have hcross : ∀ᶠ n in atTop,
      |lowerTransverse n| ≤ crossBound ∧
        |upperTransverse n| ≤ crossBound := by
    filter_upwards [hlowerBound, hupperBound] with n hl hu
    exact ⟨hl.trans (le_max_left _ _), hu.trans (le_max_right _ _)⟩
  have hcolon' : ∀ᶠ n in atTop,
      rhoReturn n - rho n =
          sixNodeLowerRootGapWeight lam (rho n) *
            (data.lowerIncomingNormal n * lowerPrimary n +
              sixNodeUpperRootGapWeight lam (sigma n) *
                data.upperIncomingNormal n ^ 2 * lowerTransverse n) ∧
        sigmaReturn n - sigma n =
          sixNodeUpperRootGapWeight lam (sigma n) *
            (data.upperIncomingNormal n * upperPrimary n +
              sixNodeLowerRootGapWeight lam (rho n) *
                data.lowerIncomingNormal n ^ 2 * upperTransverse n) := by
    simpa only [lowerPrimary, upperPrimary, lowerTransverse,
      upperTransverse] using hcolon
  exact
    data.exists_shift_uniformCurrentReturnRootNormalForm_with_actualPrimaryTendsto_of_eventuallyScalarColonEquations
      hord lowerPrimary upperPrimary lowerTransverse upperTransverse
        hlowerTracking hupperTracking crossBound hcrossBound hcross hcolon'

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
