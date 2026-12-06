module

public import ProofProject.SixNodeActualRootCurvatureBridge
public import ProofProject.SixNodeRootValueCoordinates

@[expose] public section


/-!
# Bilinearity of the actual six-node curvature tensor

The half Hessian constructed in `SixNodeActualRootCurvatureBridge` is
bilinear in its two affine-polynomial arguments. This module gives the
linearity explicitly and converts the two source curvature evaluations to
the normalized root-value coordinate directions used by the Taylor
barrier.
-/

namespace ProofProject

noncomputable section

@[simp]
theorem sixNodePureNormalCoordinateDirection_zero :
    sixNodePureNormalCoordinateDirection (0 : Polynomial ℝ) = 0 := by
  apply Prod.ext
  · simp [sixNodePureNormalCoordinateDirection]
  · apply Prod.ext
    · simp [sixNodePureNormalCoordinateDirection]
    · funext j
      simp [sixNodePureNormalCoordinateDirection]

@[simp]
theorem sixNodePureNormalCoordinateDirection_add
    (U V : Polynomial ℝ) :
    sixNodePureNormalCoordinateDirection (U + V) =
      sixNodePureNormalCoordinateDirection U +
        sixNodePureNormalCoordinateDirection V := by
  apply Prod.ext
  · simp [sixNodePureNormalCoordinateDirection]
  · apply Prod.ext
    · simp [sixNodePureNormalCoordinateDirection]
    · funext j
      simp [sixNodePureNormalCoordinateDirection]

@[simp]
theorem sixNodePureNormalCoordinateDirection_smul
    (a : ℝ) (U : Polynomial ℝ) :
    sixNodePureNormalCoordinateDirection (a • U) =
      a • sixNodePureNormalCoordinateDirection U := by
  apply Prod.ext
  · simp [sixNodePureNormalCoordinateDirection]
  · apply Prod.ext
    · simp [sixNodePureNormalCoordinateDirection]
    · funext j
      simp [sixNodePureNormalCoordinateDirection]

@[simp]
theorem sixNodeAffinePolynomialOfCoefficients_zero :
    sixNodeAffinePolynomialOfCoefficients (0 : Fin 2 → ℝ) = 0 := by
  simp [sixNodeAffinePolynomialOfCoefficients]

@[simp]
theorem sixNodeAffinePolynomialOfCoefficients_add
    (u v : Fin 2 → ℝ) :
    sixNodeAffinePolynomialOfCoefficients (u + v) =
      sixNodeAffinePolynomialOfCoefficients u +
        sixNodeAffinePolynomialOfCoefficients v := by
  simp [sixNodeAffinePolynomialOfCoefficients]
  ring

@[simp]
theorem sixNodeAffinePolynomialOfCoefficients_smul
    (a : ℝ) (u : Fin 2 → ℝ) :
    sixNodeAffinePolynomialOfCoefficients (a • u) =
      a • sixNodeAffinePolynomialOfCoefficients u := by
  rw [Polynomial.smul_eq_C_mul]
  simp [sixNodeAffinePolynomialOfCoefficients]
  ring

theorem sixNodeActualRootCurvatureB_add_left
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (U V W : Polynomial ℝ) :
    sixNodeActualRootCurvatureB hlam hw hsum hfixed hcoprime (U + V) W =
      sixNodeActualRootCurvatureB hlam hw hsum hfixed hcoprime U W +
        sixNodeActualRootCurvatureB hlam hw hsum hfixed hcoprime V W := by
  unfold sixNodeActualRootCurvatureB
  rw [sixNodePureNormalCoordinateDirection_add, map_add,
    ContinuousLinearMap.add_apply, smul_add,
    sixNodeAffinePolynomialOfCoefficients_add]

theorem sixNodeActualRootCurvatureB_smul_left
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (a : ℝ) (U V : Polynomial ℝ) :
    sixNodeActualRootCurvatureB hlam hw hsum hfixed hcoprime (a • U) V =
      a • sixNodeActualRootCurvatureB hlam hw hsum hfixed hcoprime U V := by
  unfold sixNodeActualRootCurvatureB
  rw [sixNodePureNormalCoordinateDirection_smul, map_smul,
    ContinuousLinearMap.smul_apply, smul_comm (2 : ℝ)⁻¹ a,
    sixNodeAffinePolynomialOfCoefficients_smul]

theorem sixNodeActualRootCurvatureB_add_right
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (U V W : Polynomial ℝ) :
    sixNodeActualRootCurvatureB hlam hw hsum hfixed hcoprime U (V + W) =
      sixNodeActualRootCurvatureB hlam hw hsum hfixed hcoprime U V +
        sixNodeActualRootCurvatureB hlam hw hsum hfixed hcoprime U W := by
  unfold sixNodeActualRootCurvatureB
  rw [sixNodePureNormalCoordinateDirection_add, map_add, smul_add,
    sixNodeAffinePolynomialOfCoefficients_add]

theorem sixNodeActualRootCurvatureB_smul_right
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (a : ℝ) (U V : Polynomial ℝ) :
    sixNodeActualRootCurvatureB hlam hw hsum hfixed hcoprime U (a • V) =
      a • sixNodeActualRootCurvatureB hlam hw hsum hfixed hcoprime U V := by
  unfold sixNodeActualRootCurvatureB
  rw [sixNodePureNormalCoordinateDirection_smul, map_smul,
    smul_comm (2 : ℝ)⁻¹ a,
    sixNodeAffinePolynomialOfCoefficients_smul]

/-- In root-value coordinates, the pure upper-root direction has lower-root
quadratic response equal to the first curvature divided by the squared root
gap. -/
theorem sixNodeActualRootCurvatureB_secondBasis_eval_rho
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {P Q D : Polynomial ℝ} {C rho sigma : ℝ}
    (hne : rho ≠ sigma)
    (hcurv : HasSixNodeActualRootCurvatureEvaluations
      (sixNodeActualRootCurvatureB hlam hw hsum hfixed hcoprime)
      P Q D C rho sigma) :
    (sixNodeActualRootCurvatureB hlam hw hsum hfixed hcoprime
      (sixNodeAffineFromRootValues rho sigma ![0, 1])
      (sixNodeAffineFromRootValues rho sigma ![0, 1])).eval rho =
        (sigma - rho)⁻¹ ^ 2 *
          sixNodeFirstRootCurvature P Q D C rho sigma := by
  rw [sixNodeAffineFromRootValues_secondBasis hne 1]
  simp only [one_div]
  rw [← Polynomial.smul_eq_C_mul]
  rw [sixNodeActualRootCurvatureB_smul_left,
    sixNodeActualRootCurvatureB_smul_right]
  simp only [Polynomial.eval_smul, smul_eq_mul]
  rw [hcurv.1]
  ring

/-- The pure lower-root direction has the analogous upper-root quadratic
response. -/
theorem sixNodeActualRootCurvatureB_firstBasis_eval_sigma
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {P Q D : Polynomial ℝ} {C rho sigma : ℝ}
    (hne : rho ≠ sigma)
    (hcurv : HasSixNodeActualRootCurvatureEvaluations
      (sixNodeActualRootCurvatureB hlam hw hsum hfixed hcoprime)
      P Q D C rho sigma) :
    (sixNodeActualRootCurvatureB hlam hw hsum hfixed hcoprime
      (sixNodeAffineFromRootValues rho sigma ![1, 0])
      (sixNodeAffineFromRootValues rho sigma ![1, 0])).eval sigma =
        (rho - sigma)⁻¹ ^ 2 *
          sixNodeSecondRootCurvature P Q D C rho sigma := by
  rw [sixNodeAffineFromRootValues_firstBasis hne 1]
  simp only [one_div]
  rw [← Polynomial.smul_eq_C_mul]
  rw [sixNodeActualRootCurvatureB_smul_left,
    sixNodeActualRootCurvatureB_smul_right]
  simp only [Polynomial.eval_smul, smul_eq_mul]
  rw [hcurv.2]
  ring

end

end ProofProject
