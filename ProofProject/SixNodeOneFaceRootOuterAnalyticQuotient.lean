module

public import ProofProject.SixNodeOneFaceRootIncrementSampling
public import ProofProject.SixNodeSignedEndpointAnalyticOuterQuotient

@[expose] public section


/-!
# Explicit actual root-outer quotients in the one-face chart

At a one-face state the deleted coordinate is a signed square. The
recovery identity can therefore be divided before specializing that weight
to the square. This gives named analytic quotients for the actual lower or
upper labelled-root increment, according to which root interval contains
the deleted node.

Unlike the polynomial surrogate in `SixNodeOneFaceRootIncrement`, the
factorizations below concern the roots of the recovered quadratics
of the current and exact returned weights.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 5000000

/-- Explicit quotient for a deleted node carrying the lower labelled root. -/
def sixNodeOneFaceLowerRootIncrementAnalyticOuterQuotient
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) : ℝ :=
  let w := sixNodeOneFaceWeight base alpha pivot p
  let wReturn := threeStepWeightReturn lam w
  sixNodeTwoBlockEndpointMultiplier lam w alpha *
      sixNodeEndpointQuadraticRecoveryRatio lam wReturn alpha /
        (sixNodeOneFaceReturnedUpperRoot
          lam base alpha pivot p - lam alpha) -
    sixNodeEndpointQuadraticRecoveryRatio lam w alpha /
      (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p - lam alpha)

/-- Explicit quotient for a deleted node carrying the upper labelled root. -/
def sixNodeOneFaceUpperRootIncrementAnalyticOuterQuotient
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) : ℝ :=
  let w := sixNodeOneFaceWeight base alpha pivot p
  let wReturn := threeStepWeightReturn lam w
  sixNodeTwoBlockEndpointMultiplier lam w alpha *
      sixNodeEndpointQuadraticRecoveryRatio lam wReturn alpha /
        (sixNodeOneFaceReturnedLowerRoot
          lam base alpha pivot p - lam alpha) -
    sixNodeEndpointQuadraticRecoveryRatio lam w alpha /
      (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p - lam alpha)

/-- The lower missing-side quotient is analytic at a regular fixed one-face
base with separated labelled roots. -/
theorem analyticAt_sixNodeOneFaceLowerRootIncrementAnalyticOuterQuotient
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {sigma : ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (Polynomial.X - Polynomial.C (lam alpha)) *
        (Polynomial.X - Polynomial.C sigma))
    (horder : lam alpha < sigma) :
    AnalyticAt ℝ
      (sixNodeOneFaceLowerRootIncrementAnalyticOuterQuotient
        lam base alpha pivot)
      (sixNodeOneFaceWeightChartOrigin alpha) := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let W := sixNodeOneFaceWeight base alpha pivot
  let T := fun p ↦ threeStepWeightReturn lam (W p)
  have hW : AnalyticAt ℝ W origin :=
    analyticAt_sixNodeOneFaceWeight base alpha pivot origin
  have hW0 : W origin = base := by
    simp [W, origin]
  have hreturn : threeStepWeightReturn lam base = base :=
    threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
      hlam hdet henergy hdetNext henergyNext hfixed
  have hT : AnalyticAt ℝ T origin := by
    have houter := analyticAt_threeStepWeightReturn
      lam hdet henergy hdetNext henergyNext
    have houterAt : AnalyticAt ℝ (threeStepWeightReturn lam) (W origin) := by
      rw [hW0]
      exact houter
    exact houterAt.comp hW
  have hT0 : T origin = base := by
    simp [T, hW0, hreturn]
  have hmult : AnalyticAt ℝ
      (fun p ↦ sixNodeTwoBlockEndpointMultiplier lam (W p) alpha)
      origin := by
    have houter := analyticAt_sixNodeTwoBlockEndpointMultiplier
      alpha hdet henergy hdetNext henergyNext
    have houterAt : AnalyticAt ℝ
        (fun w ↦ sixNodeTwoBlockEndpointMultiplier lam w alpha)
        (W origin) := by
      rw [hW0]
      exact houter
    exact houterAt.comp hW
  have hratioCurrent : AnalyticAt ℝ
      (fun p ↦ sixNodeEndpointQuadraticRecoveryRatio lam (W p) alpha)
      origin := by
    have houter := analyticAt_sixNodeEndpointQuadraticRecoveryRatio
      alpha hlam hdet henergy
    have houterAt : AnalyticAt ℝ
        (fun w ↦ sixNodeEndpointQuadraticRecoveryRatio lam w alpha)
        (W origin) := by
      rw [hW0]
      exact houter
    exact houterAt.comp hW
  have hratioReturn : AnalyticAt ℝ
      (fun p ↦ sixNodeEndpointQuadraticRecoveryRatio lam (T p) alpha)
      origin := by
    have houter := analyticAt_sixNodeEndpointQuadraticRecoveryRatio
      alpha hlam hdet henergy
    have houterAt : AnalyticAt ℝ
        (fun w ↦ sixNodeEndpointQuadraticRecoveryRatio lam w alpha)
        (T origin) := by
      rw [hT0]
      exact houter
    exact houterAt.comp hT
  obtain ⟨_currentLower, hcurrentUpper⟩ :=
    analyticAt_sixNodeOneFaceCurrentRoots
      (alpha := alpha) (pivot := pivot) hlam hdet henergy hK horder
  obtain ⟨_returnedLower, hreturnedUpper⟩ :=
    analyticAt_sixNodeOneFaceReturnedRoots
      (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
        henergyNext hfixed hK horder
  have hroots0 := sixNodeOneFace_currentRoots_origin_eq
    (alpha := alpha) (pivot := pivot) hK horder
  have hcurrentUpper0 :
      sixNodeLowerRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam base) =
        lam alpha ∧
      sixNodeUpperRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam base) = sigma := by
    simpa only [sixNodeOneFaceCurrentLowerRoot,
      sixNodeOneFaceCurrentUpperRoot,
      sixNodeOneFaceCurrentQuadraticCoefficients,
      sixNodeOneFaceWeight_origin] using hroots0
  have hreturnedUpper0 :
      sixNodeOneFaceReturnedUpperRoot lam base alpha pivot origin = sigma := by
    simp only [sixNodeOneFaceReturnedUpperRoot,
      sixNodeOneFaceReturnedQuadraticCoefficients]
    rw [show sixNodeOneFaceWeight base alpha pivot origin = base by
      simp [origin], hreturn]
    exact hcurrentUpper0.2
  have hcurrentDen : AnalyticAt ℝ
      (fun p ↦ sixNodeOneFaceCurrentUpperRoot
        lam base alpha pivot p - lam alpha) origin :=
    hcurrentUpper.sub analyticAt_const
  have hreturnedDen : AnalyticAt ℝ
      (fun p ↦ sixNodeOneFaceReturnedUpperRoot
        lam base alpha pivot p - lam alpha) origin :=
    hreturnedUpper.sub analyticAt_const
  have hcurrentDen0 :
      sixNodeOneFaceCurrentUpperRoot lam base alpha pivot origin -
          lam alpha ≠ 0 := by
    rw [hroots0.2]
    linarith
  have hreturnedDen0 :
      sixNodeOneFaceReturnedUpperRoot lam base alpha pivot origin -
          lam alpha ≠ 0 := by
    rw [hreturnedUpper0]
    linarith
  change AnalyticAt ℝ
    (((fun p ↦ sixNodeTwoBlockEndpointMultiplier lam (W p) alpha) *
          (fun p ↦ sixNodeEndpointQuadraticRecoveryRatio
            lam (T p) alpha)) /
        (fun p ↦ sixNodeOneFaceReturnedUpperRoot
          lam base alpha pivot p - lam alpha) -
      (fun p ↦ sixNodeEndpointQuadraticRecoveryRatio lam (W p) alpha) /
        (fun p ↦ sixNodeOneFaceCurrentUpperRoot
          lam base alpha pivot p - lam alpha)) origin
  exact ((hmult.mul hratioReturn).div hreturnedDen hreturnedDen0).sub
    (hratioCurrent.div hcurrentDen hcurrentDen0)

/-- The upper missing-side quotient is analytic at the reflected one-face
base. -/
theorem analyticAt_sixNodeOneFaceUpperRootIncrementAnalyticOuterQuotient
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {rho : ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C (lam alpha)))
    (horder : rho < lam alpha) :
    AnalyticAt ℝ
      (sixNodeOneFaceUpperRootIncrementAnalyticOuterQuotient
        lam base alpha pivot)
      (sixNodeOneFaceWeightChartOrigin alpha) := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let W := sixNodeOneFaceWeight base alpha pivot
  let T := fun p ↦ threeStepWeightReturn lam (W p)
  have hW : AnalyticAt ℝ W origin :=
    analyticAt_sixNodeOneFaceWeight base alpha pivot origin
  have hW0 : W origin = base := by simp [W, origin]
  have hreturn : threeStepWeightReturn lam base = base :=
    threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
      hlam hdet henergy hdetNext henergyNext hfixed
  have hT : AnalyticAt ℝ T origin := by
    have houter := analyticAt_threeStepWeightReturn
      lam hdet henergy hdetNext henergyNext
    have houterAt : AnalyticAt ℝ (threeStepWeightReturn lam) (W origin) := by
      rw [hW0]
      exact houter
    exact houterAt.comp hW
  have hT0 : T origin = base := by simp [T, hW0, hreturn]
  have hmult : AnalyticAt ℝ
      (fun p ↦ sixNodeTwoBlockEndpointMultiplier lam (W p) alpha)
      origin := by
    have houter := analyticAt_sixNodeTwoBlockEndpointMultiplier
      alpha hdet henergy hdetNext henergyNext
    have houterAt : AnalyticAt ℝ
        (fun w ↦ sixNodeTwoBlockEndpointMultiplier lam w alpha)
        (W origin) := by rw [hW0]; exact houter
    exact houterAt.comp hW
  have hratioCurrent : AnalyticAt ℝ
      (fun p ↦ sixNodeEndpointQuadraticRecoveryRatio lam (W p) alpha)
      origin := by
    have houter := analyticAt_sixNodeEndpointQuadraticRecoveryRatio
      alpha hlam hdet henergy
    have houterAt : AnalyticAt ℝ
        (fun w ↦ sixNodeEndpointQuadraticRecoveryRatio lam w alpha)
        (W origin) := by rw [hW0]; exact houter
    exact houterAt.comp hW
  have hratioReturn : AnalyticAt ℝ
      (fun p ↦ sixNodeEndpointQuadraticRecoveryRatio lam (T p) alpha)
      origin := by
    have houter := analyticAt_sixNodeEndpointQuadraticRecoveryRatio
      alpha hlam hdet henergy
    have houterAt : AnalyticAt ℝ
        (fun w ↦ sixNodeEndpointQuadraticRecoveryRatio lam w alpha)
        (T origin) := by rw [hT0]; exact houter
    exact houterAt.comp hT
  obtain ⟨hcurrentLower, _currentUpper⟩ :=
    analyticAt_sixNodeOneFaceCurrentRoots
      (alpha := alpha) (pivot := pivot) hlam hdet henergy hK horder
  obtain ⟨hreturnedLower, _returnedUpper⟩ :=
    analyticAt_sixNodeOneFaceReturnedRoots
      (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
        henergyNext hfixed hK horder
  have hroots0 := sixNodeOneFace_currentRoots_origin_eq
    (alpha := alpha) (pivot := pivot) hK horder
  have hcurrentLower0 :
      sixNodeLowerRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam base) = rho ∧
      sixNodeUpperRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam base) =
        lam alpha := by
    simpa only [sixNodeOneFaceCurrentLowerRoot,
      sixNodeOneFaceCurrentUpperRoot,
      sixNodeOneFaceCurrentQuadraticCoefficients,
      sixNodeOneFaceWeight_origin] using hroots0
  have hreturnedLower0 :
      sixNodeOneFaceReturnedLowerRoot lam base alpha pivot origin = rho := by
    simp only [sixNodeOneFaceReturnedLowerRoot,
      sixNodeOneFaceReturnedQuadraticCoefficients]
    rw [show sixNodeOneFaceWeight base alpha pivot origin = base by
      simp [origin], hreturn]
    exact hcurrentLower0.1
  have hcurrentDen : AnalyticAt ℝ
      (fun p ↦ sixNodeOneFaceCurrentLowerRoot
        lam base alpha pivot p - lam alpha) origin :=
    hcurrentLower.sub analyticAt_const
  have hreturnedDen : AnalyticAt ℝ
      (fun p ↦ sixNodeOneFaceReturnedLowerRoot
        lam base alpha pivot p - lam alpha) origin :=
    hreturnedLower.sub analyticAt_const
  have hcurrentDen0 :
      sixNodeOneFaceCurrentLowerRoot lam base alpha pivot origin -
          lam alpha ≠ 0 := by rw [hroots0.1]; linarith
  have hreturnedDen0 :
      sixNodeOneFaceReturnedLowerRoot lam base alpha pivot origin -
          lam alpha ≠ 0 := by rw [hreturnedLower0]; linarith
  change AnalyticAt ℝ
    (((fun p ↦ sixNodeTwoBlockEndpointMultiplier lam (W p) alpha) *
          (fun p ↦ sixNodeEndpointQuadraticRecoveryRatio
            lam (T p) alpha)) /
        (fun p ↦ sixNodeOneFaceReturnedLowerRoot
          lam base alpha pivot p - lam alpha) -
      (fun p ↦ sixNodeEndpointQuadraticRecoveryRatio lam (W p) alpha) /
        (fun p ↦ sixNodeOneFaceCurrentLowerRoot
          lam base alpha pivot p - lam alpha)) origin
  exact ((hmult.mul hratioReturn).div hreturnedDen hreturnedDen0).sub
    (hratioCurrent.div hcurrentDen hcurrentDen0)

/-! ## Exact factorization on the regular locus -/

/-- At any regular one-face chart point with real separated roots, the
actual lower root increment is the deleted weight times the explicit
quotient. -/
theorem
    sixNodeOneFaceLowerRootIncrement_eq_weight_mul_analyticOuterQuotient_of_regular
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam)
    (p : SixNodeOneFaceWeightChartSpace alpha)
    (hdet : (finiteMomentGram 3 lam
      (sixNodeOneFaceWeight base alpha pivot p)).det ≠ 0)
    (henergy : threeStepWeightEnergy lam
      (sixNodeOneFaceWeight base alpha pivot p) ≠ 0)
    (hdetReturn : (finiteMomentGram 3 lam
      (threeStepWeightReturn lam
        (sixNodeOneFaceWeight base alpha pivot p))).det ≠ 0)
    (henergyReturn : threeStepWeightEnergy lam
      (threeStepWeightReturn lam
        (sixNodeOneFaceWeight base alpha pivot p)) ≠ 0)
    (hdisc : 0 ≤ sixNodeQuadraticDiscriminant
      (sixNodeOneFaceCurrentQuadraticCoefficients
        lam base alpha pivot p))
    (hdiscReturn : 0 ≤ sixNodeQuadraticDiscriminant
      (sixNodeOneFaceReturnedQuadraticCoefficients
        lam base alpha pivot p))
    (hsep : sixNodeOneFaceCurrentUpperRoot
        lam base alpha pivot p - lam alpha ≠ 0)
    (hsepReturn : sixNodeOneFaceReturnedUpperRoot
        lam base alpha pivot p - lam alpha ≠ 0) :
    sixNodeOneFaceLowerRootIncrement lam base alpha pivot p =
      sixNodeOneFaceWeight base alpha pivot p alpha *
        sixNodeOneFaceLowerRootIncrementAnalyticOuterQuotient
          lam base alpha pivot p := by
  let w := sixNodeOneFaceWeight base alpha pivot p
  let wReturn := threeStepWeightReturn lam w
  let rho := sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p
  let sigma := sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p
  let rhoReturn := sixNodeOneFaceReturnedLowerRoot lam base alpha pivot p
  let sigmaReturn := sixNodeOneFaceReturnedUpperRoot lam base alpha pivot p
  let ratio := sixNodeEndpointQuadraticRecoveryRatio lam w alpha
  let ratioReturn := sixNodeEndpointQuadraticRecoveryRatio
    lam wReturn alpha
  let mult := sixNodeTwoBlockEndpointMultiplier lam w alpha
  have hfactor := sixNodeExplicitRecoveredQuadratic_eval_eq_labelledRootFactors
    hlam hdet henergy hdisc (lam alpha)
  have hfactorReturn :=
    sixNodeExplicitRecoveredQuadratic_eval_eq_labelledRootFactors
      hlam hdetReturn henergyReturn hdiscReturn (lam alpha)
  have hrecovery :=
    sixNodeExplicitRecoveredQuadratic_eval_eq_weight_mul_recoveryRatio
      hlam hdet henergy alpha
  have hrecoveryReturn :=
    sixNodeExplicitRecoveredQuadratic_eval_eq_weight_mul_recoveryRatio
      hlam hdetReturn henergyReturn alpha
  have hweightReturn :=
    threeStepWeightReturn_apply_eq_mul_sixNodeTwoBlockEndpointMultiplier
      lam w alpha
  have hcurrentProduct :
      (rho - lam alpha) * (sigma - lam alpha) = w alpha * ratio := by
    calc
      (rho - lam alpha) * (sigma - lam alpha) =
          (lam alpha - rho) * (lam alpha - sigma) := by ring
      _ = (sixNodeExplicitRecoveredQuadratic lam w).eval
          (lam alpha) := by
        simpa only [w, rho, sigma,
          sixNodeOneFaceCurrentLowerRoot,
          sixNodeOneFaceCurrentUpperRoot,
          sixNodeOneFaceCurrentQuadraticCoefficients] using hfactor.symm
      _ = w alpha * ratio := by simpa only [w, ratio] using hrecovery
  have hreturnProduct :
      (rhoReturn - lam alpha) * (sigmaReturn - lam alpha) =
        w alpha * (mult * ratioReturn) := by
    calc
      (rhoReturn - lam alpha) * (sigmaReturn - lam alpha) =
          (lam alpha - rhoReturn) * (lam alpha - sigmaReturn) := by ring
      _ = (sixNodeExplicitRecoveredQuadratic lam wReturn).eval
          (lam alpha) := by
        simpa only [w, wReturn, rhoReturn, sigmaReturn,
          sixNodeOneFaceReturnedLowerRoot,
          sixNodeOneFaceReturnedUpperRoot,
          sixNodeOneFaceReturnedQuadraticCoefficients] using
            hfactorReturn.symm
      _ = wReturn alpha * ratioReturn := by
        simpa only [wReturn, ratioReturn] using hrecoveryReturn
      _ = w alpha * (mult * ratioReturn) := by
        rw [show wReturn alpha = w alpha * mult by
          simpa only [wReturn, mult] using hweightReturn]
        ring
  have hcurrentMove :
      rho - lam alpha = w alpha * ratio / (sigma - lam alpha) :=
    (eq_div_iff (by simpa only [sigma] using hsep)).2 hcurrentProduct
  have hreturnMove :
      rhoReturn - lam alpha =
        w alpha * (mult * ratioReturn) /
          (sigmaReturn - lam alpha) :=
    (eq_div_iff (by simpa only [sigmaReturn] using hsepReturn)).2
      hreturnProduct
  change rhoReturn - rho = w alpha *
    (mult * ratioReturn / (sigmaReturn - lam alpha) -
      ratio / (sigma - lam alpha))
  rw [show rhoReturn - rho =
      (rhoReturn - lam alpha) - (rho - lam alpha) by ring,
    hreturnMove, hcurrentMove]
  ring

/-- Reflected exact factorization when the deleted node carries the upper
labelled root. -/
theorem
    sixNodeOneFaceUpperRootIncrement_eq_weight_mul_analyticOuterQuotient_of_regular
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam)
    (p : SixNodeOneFaceWeightChartSpace alpha)
    (hdet : (finiteMomentGram 3 lam
      (sixNodeOneFaceWeight base alpha pivot p)).det ≠ 0)
    (henergy : threeStepWeightEnergy lam
      (sixNodeOneFaceWeight base alpha pivot p) ≠ 0)
    (hdetReturn : (finiteMomentGram 3 lam
      (threeStepWeightReturn lam
        (sixNodeOneFaceWeight base alpha pivot p))).det ≠ 0)
    (henergyReturn : threeStepWeightEnergy lam
      (threeStepWeightReturn lam
        (sixNodeOneFaceWeight base alpha pivot p)) ≠ 0)
    (hdisc : 0 ≤ sixNodeQuadraticDiscriminant
      (sixNodeOneFaceCurrentQuadraticCoefficients
        lam base alpha pivot p))
    (hdiscReturn : 0 ≤ sixNodeQuadraticDiscriminant
      (sixNodeOneFaceReturnedQuadraticCoefficients
        lam base alpha pivot p))
    (hsep : sixNodeOneFaceCurrentLowerRoot
        lam base alpha pivot p - lam alpha ≠ 0)
    (hsepReturn : sixNodeOneFaceReturnedLowerRoot
        lam base alpha pivot p - lam alpha ≠ 0) :
    sixNodeOneFaceUpperRootIncrement lam base alpha pivot p =
      sixNodeOneFaceWeight base alpha pivot p alpha *
        sixNodeOneFaceUpperRootIncrementAnalyticOuterQuotient
          lam base alpha pivot p := by
  let w := sixNodeOneFaceWeight base alpha pivot p
  let wReturn := threeStepWeightReturn lam w
  let rho := sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p
  let sigma := sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p
  let rhoReturn := sixNodeOneFaceReturnedLowerRoot lam base alpha pivot p
  let sigmaReturn := sixNodeOneFaceReturnedUpperRoot lam base alpha pivot p
  let ratio := sixNodeEndpointQuadraticRecoveryRatio lam w alpha
  let ratioReturn := sixNodeEndpointQuadraticRecoveryRatio
    lam wReturn alpha
  let mult := sixNodeTwoBlockEndpointMultiplier lam w alpha
  have hfactor := sixNodeExplicitRecoveredQuadratic_eval_eq_labelledRootFactors
    hlam hdet henergy hdisc (lam alpha)
  have hfactorReturn :=
    sixNodeExplicitRecoveredQuadratic_eval_eq_labelledRootFactors
      hlam hdetReturn henergyReturn hdiscReturn (lam alpha)
  have hrecovery :=
    sixNodeExplicitRecoveredQuadratic_eval_eq_weight_mul_recoveryRatio
      hlam hdet henergy alpha
  have hrecoveryReturn :=
    sixNodeExplicitRecoveredQuadratic_eval_eq_weight_mul_recoveryRatio
      hlam hdetReturn henergyReturn alpha
  have hweightReturn :=
    threeStepWeightReturn_apply_eq_mul_sixNodeTwoBlockEndpointMultiplier
      lam w alpha
  have hcurrentProduct :
      (sigma - lam alpha) * (rho - lam alpha) = w alpha * ratio := by
    calc
      (sigma - lam alpha) * (rho - lam alpha) =
          (lam alpha - rho) * (lam alpha - sigma) := by ring
      _ = (sixNodeExplicitRecoveredQuadratic lam w).eval
          (lam alpha) := by
        simpa only [w, rho, sigma,
          sixNodeOneFaceCurrentLowerRoot,
          sixNodeOneFaceCurrentUpperRoot,
          sixNodeOneFaceCurrentQuadraticCoefficients] using hfactor.symm
      _ = w alpha * ratio := by simpa only [w, ratio] using hrecovery
  have hreturnProduct :
      (sigmaReturn - lam alpha) * (rhoReturn - lam alpha) =
        w alpha * (mult * ratioReturn) := by
    calc
      (sigmaReturn - lam alpha) * (rhoReturn - lam alpha) =
          (lam alpha - rhoReturn) * (lam alpha - sigmaReturn) := by ring
      _ = (sixNodeExplicitRecoveredQuadratic lam wReturn).eval
          (lam alpha) := by
        simpa only [w, wReturn, rhoReturn, sigmaReturn,
          sixNodeOneFaceReturnedLowerRoot,
          sixNodeOneFaceReturnedUpperRoot,
          sixNodeOneFaceReturnedQuadraticCoefficients] using
            hfactorReturn.symm
      _ = wReturn alpha * ratioReturn := by
        simpa only [wReturn, ratioReturn] using hrecoveryReturn
      _ = w alpha * (mult * ratioReturn) := by
        rw [show wReturn alpha = w alpha * mult by
          simpa only [wReturn, mult] using hweightReturn]
        ring
  have hcurrentMove :
      sigma - lam alpha = w alpha * ratio / (rho - lam alpha) :=
    (eq_div_iff (by simpa only [rho] using hsep)).2 hcurrentProduct
  have hreturnMove :
      sigmaReturn - lam alpha =
        w alpha * (mult * ratioReturn) /
          (rhoReturn - lam alpha) :=
    (eq_div_iff (by simpa only [rhoReturn] using hsepReturn)).2
      hreturnProduct
  change sigmaReturn - sigma = w alpha *
    (mult * ratioReturn / (rhoReturn - lam alpha) -
      ratio / (rho - lam alpha))
  rw [show sigmaReturn - sigma =
      (sigmaReturn - lam alpha) - (sigma - lam alpha) by ring,
    hreturnMove, hcurrentMove]
  ring

/-! ## Neighbourhood factorization at a fixed one-face base -/

/-- The current and exact returned weights stay regular on a neighbourhood
of a regular fixed one-face base. -/
theorem eventually_sixNodeOneFace_current_return_regular
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      (finiteMomentGram 3 lam
        (sixNodeOneFaceWeight base alpha pivot p)).det ≠ 0 ∧
      threeStepWeightEnergy lam
        (sixNodeOneFaceWeight base alpha pivot p) ≠ 0 ∧
      (finiteMomentGram 3 lam
        (threeStepWeightReturn lam
          (sixNodeOneFaceWeight base alpha pivot p))).det ≠ 0 ∧
      threeStepWeightEnergy lam
        (threeStepWeightReturn lam
          (sixNodeOneFaceWeight base alpha pivot p)) ≠ 0 := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let W := sixNodeOneFaceWeight base alpha pivot
  let T := fun p ↦ threeStepWeightReturn lam (W p)
  have hW : ContinuousAt W origin :=
    (contDiff_sixNodeOneFaceWeight base alpha pivot).continuous.continuousAt
  have hW0 : W origin = base := by simp [W, origin]
  have hreturn : threeStepWeightReturn lam base = base :=
    threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
      hlam hdet henergy hdetNext henergyNext hfixed
  have hT : AnalyticAt ℝ T origin := by
    have houter := analyticAt_threeStepWeightReturn
      lam hdet henergy hdetNext henergyNext
    have houterAt : AnalyticAt ℝ (threeStepWeightReturn lam) (W origin) := by
      rw [hW0]
      exact houter
    exact houterAt.comp
      (analyticAt_sixNodeOneFaceWeight base alpha pivot origin)
  have hT0 : T origin = base := by simp [T, hW0, hreturn]
  have hWt : Tendsto W (nhds origin) (nhds base) := by
    simpa only [hW0] using hW.tendsto
  have hTt : Tendsto T (nhds origin) (nhds base) := by
    simpa only [hT0] using hT.continuousAt.tendsto
  have hdetCurrent : Tendsto
      (fun p ↦ (finiteMomentGram 3 lam (W p)).det)
      (nhds origin) (nhds (finiteMomentGram 3 lam base).det) := by
    simpa only [Function.comp_def] using
      (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
        hWt
  have henergyCurrent : Tendsto
      (fun p ↦ threeStepWeightEnergy lam (W p))
      (nhds origin) (nhds (threeStepWeightEnergy lam base)) := by
    simpa only [Function.comp_def] using
      (contDiffAt_threeStepWeightEnergy lam hdet).continuousAt.tendsto.comp
        hWt
  have hdetReturn : Tendsto
      (fun p ↦ (finiteMomentGram 3 lam (T p)).det)
      (nhds origin) (nhds (finiteMomentGram 3 lam base).det) := by
    simpa only [Function.comp_def] using
      (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
        hTt
  have henergyReturn : Tendsto
      (fun p ↦ threeStepWeightEnergy lam (T p))
      (nhds origin) (nhds (threeStepWeightEnergy lam base)) := by
    simpa only [Function.comp_def] using
      (contDiffAt_threeStepWeightEnergy lam hdet).continuousAt.tendsto.comp
        hTt
  filter_upwards
    [hdetCurrent.eventually (eventually_ne_nhds hdet),
      henergyCurrent.eventually (eventually_ne_nhds henergy),
      hdetReturn.eventually (eventually_ne_nhds hdet),
      henergyReturn.eventually (eventually_ne_nhds henergy)] with
      p hpDet hpEnergy hpReturnDet hpReturnEnergy
  exact ⟨hpDet, hpEnergy, hpReturnDet, hpReturnEnergy⟩

/-- Both recovered-quadratic discriminants remain positive near a separated
regular fixed one-face base. -/
theorem eventually_sixNodeOneFace_discriminants_positive
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {rho sigma : ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (horder : rho < sigma) :
    ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      0 < sixNodeQuadraticDiscriminant
        (sixNodeOneFaceCurrentQuadraticCoefficients
          lam base alpha pivot p) ∧
      0 < sixNodeQuadraticDiscriminant
        (sixNodeOneFaceReturnedQuadraticCoefficients
          lam base alpha pivot p) := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let current := sixNodeOneFaceCurrentQuadraticCoefficients
    lam base alpha pivot
  let returned := sixNodeOneFaceReturnedQuadraticCoefficients
    lam base alpha pivot
  have hcurrent : AnalyticAt ℝ current origin :=
    analyticAt_sixNodeOneFaceCurrentQuadraticCoefficients
      hlam hdet henergy
  have hreturned : AnalyticAt ℝ returned origin :=
    analyticAt_sixNodeOneFaceReturnedQuadraticCoefficients
      hlam hdet henergy hdetNext henergyNext hfixed
  have hcurrentDisc : ContinuousAt
      (fun p ↦ sixNodeQuadraticDiscriminant (current p)) origin := by
    unfold sixNodeQuadraticDiscriminant
    exact (((continuous_apply (1 : Fin 2)).continuousAt.comp'
      hcurrent.continuousAt).pow 2).sub
        (continuousAt_const.mul
          ((continuous_apply (0 : Fin 2)).continuousAt.comp'
            hcurrent.continuousAt))
  have hreturnedDisc : ContinuousAt
      (fun p ↦ sixNodeQuadraticDiscriminant (returned p)) origin := by
    unfold sixNodeQuadraticDiscriminant
    exact (((continuous_apply (1 : Fin 2)).continuousAt.comp'
      hreturned.continuousAt).pow 2).sub
        (continuousAt_const.mul
          ((continuous_apply (0 : Fin 2)).continuousAt.comp'
            hreturned.continuousAt))
  have hcurrent0 : current origin 0 = rho * sigma := by
    dsimp only [current, sixNodeOneFaceCurrentQuadraticCoefficients,
      sixNodeExplicitRecoveredQuadraticCoefficients]
    rw [sixNodeOneFaceWeight_origin, hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have hcurrent1 : current origin 1 = -(rho + sigma) := by
    dsimp only [current, sixNodeOneFaceCurrentQuadraticCoefficients,
      sixNodeExplicitRecoveredQuadraticCoefficients]
    rw [sixNodeOneFaceWeight_origin, hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  have hreturn : threeStepWeightReturn lam base = base :=
    threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
      hlam hdet henergy hdetNext henergyNext hfixed
  have hreturned0 : returned origin 0 = rho * sigma := by
    dsimp only [returned, sixNodeOneFaceReturnedQuadraticCoefficients,
      sixNodeExplicitRecoveredQuadraticCoefficients]
    rw [sixNodeOneFaceWeight_origin, hreturn, hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have hreturned1 : returned origin 1 = -(rho + sigma) := by
    dsimp only [returned, sixNodeOneFaceReturnedQuadraticCoefficients,
      sixNodeExplicitRecoveredQuadraticCoefficients]
    rw [sixNodeOneFaceWeight_origin, hreturn, hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  have hdiscCurrent0 :
      0 < sixNodeQuadraticDiscriminant (current origin) := by
    rw [sixNodeQuadraticDiscriminant, hcurrent0, hcurrent1]
    nlinarith [sq_pos_of_pos (sub_pos.mpr horder)]
  have hdiscReturned0 :
      0 < sixNodeQuadraticDiscriminant (returned origin) := by
    rw [sixNodeQuadraticDiscriminant, hreturned0, hreturned1]
    nlinarith [sq_pos_of_pos (sub_pos.mpr horder)]
  filter_upwards
    [hcurrentDisc (eventually_gt_nhds hdiscCurrent0),
      hreturnedDisc (eventually_gt_nhds hdiscReturned0)] with p hp hpr
  exact ⟨hp, hpr⟩

/-- Near a lower-endpoint one-face fixed base, the lower root
increment is the signed missing amplitude squared times the named analytic
quotient. -/
theorem
    eventually_sixNodeOneFaceLowerRootIncrement_eq_sq_mul_analyticOuterQuotient
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {sigma : ℝ}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (Polynomial.X - Polynomial.C (lam alpha)) *
        (Polynomial.X - Polynomial.C sigma))
    (horder : lam alpha < sigma) :
    ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      sixNodeOneFaceLowerRootIncrement lam base alpha pivot p =
        p.2 ^ 2 *
          sixNodeOneFaceLowerRootIncrementAnalyticOuterQuotient
            lam base alpha pivot p := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  have hregular := eventually_sixNodeOneFace_current_return_regular
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
      henergyNext hfixed
  have hdisc := eventually_sixNodeOneFace_discriminants_positive
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
      henergyNext hfixed hK horder
  obtain ⟨_currentLower, hcurrentUpper⟩ :=
    analyticAt_sixNodeOneFaceCurrentRoots
      (alpha := alpha) (pivot := pivot) hlam hdet henergy hK horder
  obtain ⟨_returnedLower, hreturnedUpper⟩ :=
    analyticAt_sixNodeOneFaceReturnedRoots
      (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
        henergyNext hfixed hK horder
  have hroots0 := sixNodeOneFace_currentRoots_origin_eq
    (alpha := alpha) (pivot := pivot) hK horder
  have hreturn : threeStepWeightReturn lam base = base :=
    threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
      hlam hdet henergy hdetNext henergyNext hfixed
  have hreturnedUpper0 :
      sixNodeOneFaceReturnedUpperRoot lam base alpha pivot origin = sigma := by
    simp only [sixNodeOneFaceReturnedUpperRoot,
      sixNodeOneFaceReturnedQuadraticCoefficients]
    rw [show sixNodeOneFaceWeight base alpha pivot origin = base by
      simp [origin], hreturn]
    have hroots0' := hroots0
    simp only [sixNodeOneFaceCurrentLowerRoot,
      sixNodeOneFaceCurrentUpperRoot,
      sixNodeOneFaceCurrentQuadraticCoefficients,
      sixNodeOneFaceWeight_origin] at hroots0'
    exact hroots0'.2
  have hcurrentSep0 :
      sixNodeOneFaceCurrentUpperRoot lam base alpha pivot origin -
          lam alpha ≠ 0 := by rw [hroots0.2]; linarith
  have hreturnedSep0 :
      sixNodeOneFaceReturnedUpperRoot lam base alpha pivot origin -
          lam alpha ≠ 0 := by rw [hreturnedUpper0]; linarith
  have hcurrentSep : ∀ᶠ p in nhds origin,
      sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p -
          lam alpha ≠ 0 :=
    (hcurrentUpper.continuousAt.sub continuousAt_const)
      (eventually_ne_nhds hcurrentSep0)
  have hreturnedSep : ∀ᶠ p in nhds origin,
      sixNodeOneFaceReturnedUpperRoot lam base alpha pivot p -
          lam alpha ≠ 0 :=
    (hreturnedUpper.continuousAt.sub continuousAt_const)
      (eventually_ne_nhds hreturnedSep0)
  filter_upwards [hregular, hdisc, hcurrentSep, hreturnedSep] with
      p hp hdp hsep hsepReturn
  have hfactor :=
    sixNodeOneFaceLowerRootIncrement_eq_weight_mul_analyticOuterQuotient_of_regular
      hlam p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hdp.1.le hdp.2.le
        hsep hsepReturn
  rw [sixNodeOneFaceWeight_alpha hbaseAlpha hap p] at hfactor
  exact hfactor

/-- Reflected upper-endpoint factorization. -/
theorem
    eventually_sixNodeOneFaceUpperRootIncrement_eq_sq_mul_analyticOuterQuotient
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {rho : ℝ}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C (lam alpha)))
    (horder : rho < lam alpha) :
    ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      sixNodeOneFaceUpperRootIncrement lam base alpha pivot p =
        p.2 ^ 2 *
          sixNodeOneFaceUpperRootIncrementAnalyticOuterQuotient
            lam base alpha pivot p := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  have hregular := eventually_sixNodeOneFace_current_return_regular
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
      henergyNext hfixed
  have hdisc := eventually_sixNodeOneFace_discriminants_positive
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
      henergyNext hfixed hK horder
  obtain ⟨hcurrentLower, _currentUpper⟩ :=
    analyticAt_sixNodeOneFaceCurrentRoots
      (alpha := alpha) (pivot := pivot) hlam hdet henergy hK horder
  obtain ⟨hreturnedLower, _returnedUpper⟩ :=
    analyticAt_sixNodeOneFaceReturnedRoots
      (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
        henergyNext hfixed hK horder
  have hroots0 := sixNodeOneFace_currentRoots_origin_eq
    (alpha := alpha) (pivot := pivot) hK horder
  have hreturn : threeStepWeightReturn lam base = base :=
    threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
      hlam hdet henergy hdetNext henergyNext hfixed
  have hreturnedLower0 :
      sixNodeOneFaceReturnedLowerRoot lam base alpha pivot origin = rho := by
    simp only [sixNodeOneFaceReturnedLowerRoot,
      sixNodeOneFaceReturnedQuadraticCoefficients]
    rw [show sixNodeOneFaceWeight base alpha pivot origin = base by
      simp [origin], hreturn]
    have hroots0' := hroots0
    simp only [sixNodeOneFaceCurrentLowerRoot,
      sixNodeOneFaceCurrentUpperRoot,
      sixNodeOneFaceCurrentQuadraticCoefficients,
      sixNodeOneFaceWeight_origin] at hroots0'
    exact hroots0'.1
  have hcurrentSep0 :
      sixNodeOneFaceCurrentLowerRoot lam base alpha pivot origin -
          lam alpha ≠ 0 := by rw [hroots0.1]; linarith
  have hreturnedSep0 :
      sixNodeOneFaceReturnedLowerRoot lam base alpha pivot origin -
          lam alpha ≠ 0 := by rw [hreturnedLower0]; linarith
  have hcurrentSep : ∀ᶠ p in nhds origin,
      sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p -
          lam alpha ≠ 0 :=
    (hcurrentLower.continuousAt.sub continuousAt_const)
      (eventually_ne_nhds hcurrentSep0)
  have hreturnedSep : ∀ᶠ p in nhds origin,
      sixNodeOneFaceReturnedLowerRoot lam base alpha pivot p -
          lam alpha ≠ 0 :=
    (hreturnedLower.continuousAt.sub continuousAt_const)
      (eventually_ne_nhds hreturnedSep0)
  filter_upwards [hregular, hdisc, hcurrentSep, hreturnedSep] with
      p hp hdp hsep hsepReturn
  have hfactor :=
    sixNodeOneFaceUpperRootIncrement_eq_weight_mul_analyticOuterQuotient_of_regular
      hlam p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hdp.1.le hdp.2.le
        hsep hsepReturn
  rw [sixNodeOneFaceWeight_alpha hbaseAlpha hap p] at hfactor
  exact hfactor

end

end ProofProject
