module

public import ProofProject.SixNodePositivePairSquareCurvature
public import ProofProject.SixNodeRootCurvatureSigns

@[expose] public section


/-!
# Explicit curvature values of positive pair-square residuals

On the positive coprime fixed sheet the opposite-square coefficients of an
arbitrary collision-safe pair-square decomposition are the two explicit
root curvatures, including the root-gap normalization coming from root-value
coordinates.
-/

namespace ProofProject

noncomputable section

open Set Polynomial

set_option maxHeartbeats 3000000

theorem
    SixNodePositiveTangentReturnedNormalPairSquareData.lowerResidual_eq_scaledFirstRootCurvature_of_coprime
    {lam w : Fin 6 → ℝ}
    (d : SixNodePositiveTangentReturnedNormalPairSquareData lam w)
    (hord : SixNodeStrictOrder lam)
    (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4)) :
    d.lowerResidual 0 =
      (sigma - rho)⁻¹ ^ 2 *
        sixNodeFirstRootCurvature
          (sixNodeCanonicalCubic lam w)
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))
          (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam w)
          rho sigma := by
  have hrs : rho < sigma :=
    hrho.2.trans (hord.2.2.1.trans hsigma.1)
  have hcoefficient := d.lowerResidual_eq_curvature_of_coprime
    hord.injective hw hsum hfixed hcoprime hK hrs
  let P := sixNodeCanonicalCubic lam w
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam w)
  let D := sixNodeNodalPolynomial lam
  let C := threeStepWeightEnergy lam w
  have hC : 0 < C :=
    sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hw
  obtain ⟨hPsign, hQsign⟩ :=
    sixNodeCanonicalFixedSheet_cubicSigns hord hw hfixed
  obtain ⟨hPrho, hQrho, hPsigma, hQsigma⟩ :=
    sixNode_fixedSheetCubicSigns_at_rootGaps
      hord hC hfixed hPsign hQsign hrho hsigma
  have hDrho : D.eval rho ≠ 0 :=
    (sixNodeNodalPolynomial_pos_on_one_two hord hrho).ne'
  have hDsigma : D.eval sigma ≠ 0 :=
    (sixNodeNodalPolynomial_pos_on_three_four hord hsigma).ne'
  have hcurv : HasSixNodeActualRootCurvatureEvaluations
      (sixNodeActualRootCurvatureB
        hord.injective hw hsum hfixed hcoprime)
      P Q D C rho sigma :=
    hasSixNodeActualRootCurvatureEvaluations_actual
      hord.injective hw hsum hfixed hcoprime hK
        hPrho.ne' hQrho.ne' hPsigma.ne hQsigma.ne hDrho hDsigma
  have heval := sixNodeActualRootCurvatureB_secondBasis_eval_rho
    hord.injective hw hsum hfixed hcoprime hrs.ne hcurv
  exact hcoefficient.trans (by simpa only [P, Q, D, C] using heval)

theorem
    SixNodePositiveTangentReturnedNormalPairSquareData.upperResidual_eq_scaledSecondRootCurvature_of_coprime
    {lam w : Fin 6 → ℝ}
    (d : SixNodePositiveTangentReturnedNormalPairSquareData lam w)
    (hord : SixNodeStrictOrder lam)
    (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4)) :
    d.upperResidual 0 =
      (rho - sigma)⁻¹ ^ 2 *
        sixNodeSecondRootCurvature
          (sixNodeCanonicalCubic lam w)
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))
          (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam w)
          rho sigma := by
  have hrs : rho < sigma :=
    hrho.2.trans (hord.2.2.1.trans hsigma.1)
  have hcoefficient := d.upperResidual_eq_curvature_of_coprime
    hord.injective hw hsum hfixed hcoprime hK hrs
  let P := sixNodeCanonicalCubic lam w
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam w)
  let D := sixNodeNodalPolynomial lam
  let C := threeStepWeightEnergy lam w
  have hC : 0 < C :=
    sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hw
  obtain ⟨hPsign, hQsign⟩ :=
    sixNodeCanonicalFixedSheet_cubicSigns hord hw hfixed
  obtain ⟨hPrho, hQrho, hPsigma, hQsigma⟩ :=
    sixNode_fixedSheetCubicSigns_at_rootGaps
      hord hC hfixed hPsign hQsign hrho hsigma
  have hDrho : D.eval rho ≠ 0 :=
    (sixNodeNodalPolynomial_pos_on_one_two hord hrho).ne'
  have hDsigma : D.eval sigma ≠ 0 :=
    (sixNodeNodalPolynomial_pos_on_three_four hord hsigma).ne'
  have hcurv : HasSixNodeActualRootCurvatureEvaluations
      (sixNodeActualRootCurvatureB
        hord.injective hw hsum hfixed hcoprime)
      P Q D C rho sigma :=
    hasSixNodeActualRootCurvatureEvaluations_actual
      hord.injective hw hsum hfixed hcoprime hK
        hPrho.ne' hQrho.ne' hPsigma.ne hQsigma.ne hDrho hDsigma
  have heval := sixNodeActualRootCurvatureB_firstBasis_eval_sigma
    hord.injective hw hsum hfixed hcoprime hrs.ne hcurv
  exact hcoefficient.trans (by simpa only [P, Q, D, C] using heval)

end

end ProofProject
