module

public import ProofProject.SixNodeRootValueSecondJet

@[expose] public section


/-!
# Taylor barriers in the two labelled six-node root coordinates

This module expands the actual half Hessian in the two root-value basis
directions and feeds its strictly positive transverse diagonal into the
two-variable cubic Taylor barrier.
-/

namespace ProofProject

noncomputable section

/-- Every actual six-node curvature diagonal is a binary quadratic form in
the two root-value coordinates. -/
theorem sixNodeActualRootCurvatureB_rootValue_diagonal_expansion
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma t x y : ℝ) :
    (sixNodeActualRootCurvatureB
        hlam hw hsum hfixed hcoprime
          (sixNodeAffineFromRootValues rho sigma ![x, y])
          (sixNodeAffineFromRootValues rho sigma ![x, y])).eval t =
      (sixNodeActualRootCurvatureB
          hlam hw hsum hfixed hcoprime
            (sixNodeAffineFromRootValues rho sigma ![1, 0])
            (sixNodeAffineFromRootValues rho sigma ![1, 0])).eval t * x ^ 2 +
        ((sixNodeActualRootCurvatureB
            hlam hw hsum hfixed hcoprime
              (sixNodeAffineFromRootValues rho sigma ![1, 0])
              (sixNodeAffineFromRootValues rho sigma ![0, 1])).eval t +
          (sixNodeActualRootCurvatureB
            hlam hw hsum hfixed hcoprime
              (sixNodeAffineFromRootValues rho sigma ![0, 1])
              (sixNodeAffineFromRootValues rho sigma ![1, 0])).eval t) * x * y +
        (sixNodeActualRootCurvatureB
          hlam hw hsum hfixed hcoprime
            (sixNodeAffineFromRootValues rho sigma ![0, 1])
            (sixNodeAffineFromRootValues rho sigma ![0, 1])).eval t * y ^ 2 := by
  have hv : (![x, y] : Fin 2 → ℝ) =
      x • (![1, 0] : Fin 2 → ℝ) +
        y • (![0, 1] : Fin 2 → ℝ) := by
    funext i
    fin_cases i <;> simp
  rw [hv, sixNodeAffineFromRootValues_add,
    sixNodeAffineFromRootValues_smul,
    sixNodeAffineFromRootValues_smul]
  simp_rw [sixNodeActualRootCurvatureB_add_left,
    sixNodeActualRootCurvatureB_add_right,
    sixNodeActualRootCurvatureB_smul_left,
    sixNodeActualRootCurvatureB_smul_right,
    Polynomial.eval_add]
  simp only [Polynomial.eval_smul, smul_eq_mul]
  ring

/-- The lower returned root coordinate is nonnegative on a sufficiently
small part of its own nonnegative half-space. -/
theorem exists_sixNodeActualLowerRootNormalReturn_nonneg_barrier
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
    (hfirst : fderiv ℝ
      (sixNodeActualFactorNormalIncrement
        hlam hw hsum hfixed hcoprime)
      (sixNodeExplicitFactorCoordinates lam w) = 0)
    (hcurv : HasSixNodeActualRootCurvatureEvaluations
      (sixNodeActualRootCurvatureB hlam hw hsum hfixed hcoprime)
      P Q D C rho sigma)
    (hGamma : 0 < sixNodeFirstRootCurvature P Q D C rho sigma) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ x y : ℝ,
      0 ≤ x → |x| < delta → |y| < delta →
        0 ≤ sixNodeActualLowerRootNormalReturn
          hlam hw hsum hfixed hcoprime rho sigma ![x, y] := by
  let B := sixNodeActualRootCurvatureB
    hlam hw hsum hfixed hcoprime
  let U0 := sixNodeAffineFromRootValues rho sigma ![1, 0]
  let U1 := sixNodeAffineFromRootValues rho sigma ![0, 1]
  let b := (B U0 U0).eval rho
  let c := (B U0 U1).eval rho + (B U1 U0).eval rho
  let d := (B U1 U1).eval rho
  apply ContDiffAt.exists_twoVariable_nonneg_barrier
    (a := (1 : ℝ)) (b := b) (c := c) (d := d)
  · exact (contDiffAt_sixNodeActualLowerRootNormalReturn
      hlam hw hsum hfixed hcoprime rho sigma).of_le (by norm_num)
  · exact sixNodeActualLowerRootNormalReturn_zero
      hlam hw hsum hfixed hcoprime rho sigma
  · norm_num
  · dsimp [d, B, U1]
    rw [sixNodeActualRootCurvatureB_secondBasis_eval_rho
      hlam hw hsum hfixed hcoprime hne hcurv]
    exact mul_pos
      (sq_pos_iff.mpr (inv_ne_zero (sub_ne_zero.mpr hne.symm))) hGamma
  · intro x y
    rw [sixNodeActualLowerRootNormalReturn_fderiv_eq_projection
      hlam hw hsum hfixed hcoprime rho sigma hfirst]
    simp
  · intro x y
    rw [sixNodeActualLowerRootNormalReturn_halfSecond_eq_curvature]
    simpa [B, U0, U1, b, c, d] using
      (sixNodeActualRootCurvatureB_rootValue_diagonal_expansion
        hlam hw hsum hfixed hcoprime rho sigma rho x y)

/-- Swap the two root-value coordinates. -/
def sixNodeRootValueSwapLinear :
    (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun z := ![z 1, z 0]
  map_add' z z' := by
    funext i
    fin_cases i <;> simp
  map_smul' a z := by
    funext i
    fin_cases i <;> simp

noncomputable def sixNodeRootValueSwap :
    (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  sixNodeRootValueSwapLinear.toContinuousLinearMap

@[simp]
theorem sixNodeRootValueSwap_apply (z : Fin 2 → ℝ) :
    sixNodeRootValueSwap z = ![z 1, z 0] := rfl

@[simp]
theorem sixNodeRootValueSwap_zero :
    sixNodeRootValueSwap (0 : Fin 2 → ℝ) = 0 := by
  exact map_zero _

/-- The upper return with coordinates ordered `(upper, lower)`, so that the
Taylor barrier again sees the distinguished half-space as its first
coordinate. -/
noncomputable def sixNodeActualUpperRootNormalReturnSwapped
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) (z : Fin 2 → ℝ) : ℝ :=
  sixNodeActualUpperRootNormalReturn
    hlam hw hsum hfixed hcoprime rho sigma (sixNodeRootValueSwap z)

@[simp]
theorem sixNodeActualUpperRootNormalReturnSwapped_apply
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma x y : ℝ) :
    sixNodeActualUpperRootNormalReturnSwapped
        hlam hw hsum hfixed hcoprime rho sigma ![x, y] =
      sixNodeActualUpperRootNormalReturn
        hlam hw hsum hfixed hcoprime rho sigma ![y, x] := by
  rfl

theorem contDiffAt_sixNodeActualUpperRootNormalReturnSwapped
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) :
    ContDiffAt ℝ ⊤
      (sixNodeActualUpperRootNormalReturnSwapped
        hlam hw hsum hfixed hcoprime rho sigma) 0 := by
  have houter := contDiffAt_sixNodeActualUpperRootNormalReturn
    hlam hw hsum hfixed hcoprime rho sigma
  have houter' : ContDiffAt ℝ ⊤
      (sixNodeActualUpperRootNormalReturn
        hlam hw hsum hfixed hcoprime rho sigma)
      (sixNodeRootValueSwap (0 : Fin 2 → ℝ)) := by
    rw [sixNodeRootValueSwap_zero]
    exact houter
  exact houter'.comp 0 sixNodeRootValueSwap.contDiff.contDiffAt

@[simp]
theorem sixNodeActualUpperRootNormalReturnSwapped_zero
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) :
    sixNodeActualUpperRootNormalReturnSwapped
      hlam hw hsum hfixed hcoprime rho sigma 0 = 0 := by
  change sixNodeActualUpperRootNormalReturn
    hlam hw hsum hfixed hcoprime rho sigma
      (sixNodeRootValueSwap 0) = 0
  rw [sixNodeRootValueSwap_zero]
  exact sixNodeActualUpperRootNormalReturn_zero
    hlam hw hsum hfixed hcoprime rho sigma

theorem sixNodeActualUpperRootNormalReturnSwapped_fderiv_eq_projection
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ)
    (hfirst : fderiv ℝ
      (sixNodeActualFactorNormalIncrement
        hlam hw hsum hfixed hcoprime)
      (sixNodeExplicitFactorCoordinates lam w) = 0) :
    fderiv ℝ
      (sixNodeActualUpperRootNormalReturnSwapped
        hlam hw hsum hfixed hcoprime rho sigma) 0 =
      sixNodeRootValueProjection 0 := by
  have houterDiff :=
    (contDiffAt_sixNodeActualUpperRootNormalReturn
      hlam hw hsum hfixed hcoprime rho sigma).differentiableAt (by simp)
  have houter : HasFDerivAt
      (sixNodeActualUpperRootNormalReturn
        hlam hw hsum hfixed hcoprime rho sigma)
      (sixNodeRootValueProjection 1) 0 := by
    simpa [sixNodeActualUpperRootNormalReturn_fderiv_eq_projection
      hlam hw hsum hfixed hcoprime rho sigma hfirst] using
        houterDiff.hasFDerivAt
  have houterAt : HasFDerivAt
      (sixNodeActualUpperRootNormalReturn
        hlam hw hsum hfixed hcoprime rho sigma)
      (sixNodeRootValueProjection 1)
      (sixNodeRootValueSwap (0 : Fin 2 → ℝ)) := by
    rw [sixNodeRootValueSwap_zero]
    exact houter
  have hcomp := houterAt.comp 0 sixNodeRootValueSwap.hasFDerivAt
  have hmap : (sixNodeRootValueProjection 1).comp sixNodeRootValueSwap =
      sixNodeRootValueProjection 0 := by
    ext z
    rfl
  rw [hmap] at hcomp
  have hfun :
      (sixNodeActualUpperRootNormalReturn
        hlam hw hsum hfixed hcoprime rho sigma) ∘
          (sixNodeRootValueSwap : (Fin 2 → ℝ) → (Fin 2 → ℝ)) =
        sixNodeActualUpperRootNormalReturnSwapped
          hlam hw hsum hfixed hcoprime rho sigma := by
    funext z
    rfl
  rw [← hfun]
  exact hcomp.fderiv

theorem sixNodeActualUpperRootNormalReturnSwapped_halfSecond_eq_curvature
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) (v : Fin 2 → ℝ) :
    (2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2
      (sixNodeActualUpperRootNormalReturnSwapped
        hlam hw hsum hfixed hcoprime rho sigma) 0 (fun _ ↦ v) =
      (sixNodeActualRootCurvatureB
        hlam hw hsum hfixed hcoprime
          (sixNodeAffineFromRootValues rho sigma (sixNodeRootValueSwap v))
          (sixNodeAffineFromRootValues rho sigma (sixNodeRootValueSwap v))).eval
        sigma := by
  have hF : ContDiffAt ℝ 2
      (sixNodeActualFactorNormalIncrement
        hlam hw hsum hfixed hcoprime)
      (sixNodeExplicitFactorCoordinates lam w) :=
    (contDiffAt_sixNodeActualFactorNormalIncrement
      hlam hw hsum hfixed hcoprime).of_le (by norm_num)
  have h := half_iteratedFDeriv_two_affine_comp
    (sixNodeActualFactorNormalIncrement
      hlam hw hsum hfixed hcoprime)
    (sixNodeExplicitFactorCoordinates lam w)
    ((sixNodeRootValueCoordinateDirection rho sigma).comp
      sixNodeRootValueSwap)
    (sixNodeRootValueProjection 0)
    (sixNodeAffineCoefficientEval sigma)
    hF v
  rw [show (fun z : Fin 2 → ℝ ↦
      sixNodeRootValueProjection 0 z +
        sixNodeAffineCoefficientEval sigma
          (sixNodeActualFactorNormalIncrement
            hlam hw hsum hfixed hcoprime
              (sixNodeExplicitFactorCoordinates lam w +
                ((sixNodeRootValueCoordinateDirection rho sigma).comp
                  sixNodeRootValueSwap) z))) =
      sixNodeActualUpperRootNormalReturnSwapped
        hlam hw hsum hfixed hcoprime rho sigma by
    funext z
    rfl] at h
  rw [h]
  rw [ContinuousLinearMap.comp_apply,
    sixNodeRootValueCoordinateDirection_apply]
  rw [sixNodeActualRootCurvatureB_eval]
  simp only [sixNodeAffineCoefficientEval_apply, smul_eq_mul]

/-- Reflected upper-root barrier, stated in the original `(lower, upper)`
coordinate order. -/
theorem exists_sixNodeActualUpperRootNormalReturn_nonneg_barrier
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
    (hfirst : fderiv ℝ
      (sixNodeActualFactorNormalIncrement
        hlam hw hsum hfixed hcoprime)
      (sixNodeExplicitFactorCoordinates lam w) = 0)
    (hcurv : HasSixNodeActualRootCurvatureEvaluations
      (sixNodeActualRootCurvatureB hlam hw hsum hfixed hcoprime)
      P Q D C rho sigma)
    (hGamma : 0 < sixNodeSecondRootCurvature P Q D C rho sigma) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ x y : ℝ,
      0 ≤ x → |x| < delta → |y| < delta →
        0 ≤ sixNodeActualUpperRootNormalReturn
          hlam hw hsum hfixed hcoprime rho sigma ![y, x] := by
  let B := sixNodeActualRootCurvatureB
    hlam hw hsum hfixed hcoprime
  let U0 := sixNodeAffineFromRootValues rho sigma ![1, 0]
  let U1 := sixNodeAffineFromRootValues rho sigma ![0, 1]
  let b := (B U1 U1).eval sigma
  let c := (B U0 U1).eval sigma + (B U1 U0).eval sigma
  let d := (B U0 U0).eval sigma
  have hbarrier := ContDiffAt.exists_twoVariable_nonneg_barrier
    (f := sixNodeActualUpperRootNormalReturnSwapped
      hlam hw hsum hfixed hcoprime rho sigma)
    (a := (1 : ℝ)) (b := b) (c := c) (d := d)
    ((contDiffAt_sixNodeActualUpperRootNormalReturnSwapped
      hlam hw hsum hfixed hcoprime rho sigma).of_le (by norm_num))
    (sixNodeActualUpperRootNormalReturnSwapped_zero
      hlam hw hsum hfixed hcoprime rho sigma)
    (by norm_num)
    (by
      dsimp [d, B, U0]
      rw [sixNodeActualRootCurvatureB_firstBasis_eval_sigma
        hlam hw hsum hfixed hcoprime hne hcurv]
      exact mul_pos
        (sq_pos_iff.mpr (inv_ne_zero (sub_ne_zero.mpr hne))) hGamma)
    (by
      intro x y
      rw [sixNodeActualUpperRootNormalReturnSwapped_fderiv_eq_projection
        hlam hw hsum hfixed hcoprime rho sigma hfirst]
      simp)
    (by
      intro x y
      rw [sixNodeActualUpperRootNormalReturnSwapped_halfSecond_eq_curvature]
      have hexp :=
        sixNodeActualRootCurvatureB_rootValue_diagonal_expansion
          hlam hw hsum hfixed hcoprime rho sigma sigma y x
      simp only [sixNodeRootValueSwap_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      rw [hexp]
      dsimp [B, U0, U1, b, c, d]
      ring)
  simpa [sixNodeActualUpperRootNormalReturnSwapped_apply] using hbarrier

end

end ProofProject
