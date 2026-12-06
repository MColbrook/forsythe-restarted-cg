module

public import ProofProject.SixNodeMovingRootReturn
public import ProofProject.SixNodeRootValueTaylorBarrier

@[expose] public section


/-!
# Taylor barriers at the moved six-node roots

The old-root normal return already has the required positive transverse
curvature.  Evaluation at a moved root adds one exact product: the returned
affine slope times the root displacement.  This module shows that the product
does not change the first jet, and does not change the decisive pure
transverse half-second jet when that returned root has zero transverse first
derivative.
-/

namespace ProofProject

noncomputable section

/-- The diagonal of an arbitrary bilinear second derivative on `Fin 2` is a
binary quadratic form in the standard coordinates. -/
theorem half_iteratedFDeriv_two_fin2_diagonal_expansion
    (f : (Fin 2 → ℝ) → ℝ) (x y : ℝ) :
    (2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2 f 0 (fun _ ↦ ![x, y]) =
      ((2 : ℝ)⁻¹ •
          fderiv ℝ (fderiv ℝ f) 0 ![1, 0] ![1, 0]) * x ^ 2 +
        (((2 : ℝ)⁻¹ •
            fderiv ℝ (fderiv ℝ f) 0 ![1, 0] ![0, 1]) +
          ((2 : ℝ)⁻¹ •
            fderiv ℝ (fderiv ℝ f) 0 ![0, 1] ![1, 0])) * x * y +
        ((2 : ℝ)⁻¹ •
          fderiv ℝ (fderiv ℝ f) 0 ![0, 1] ![0, 1]) * y ^ 2 := by
  have hv : (![x, y] : Fin 2 → ℝ) =
      x • (![1, 0] : Fin 2 → ℝ) +
        y • (![0, 1] : Fin 2 → ℝ) := by
    funext i
    fin_cases i <;> simp
  rw [iteratedFDeriv_two_apply, hv]
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- A product whose two factors vanish at the base point has zero first
derivative there. -/
theorem fderiv_add_mul_eq_left_of_factors_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g h : E → ℝ} {a : E}
    (hf : DifferentiableAt ℝ f a)
    (hg : DifferentiableAt ℝ g a)
    (hh : DifferentiableAt ℝ h a)
    (hg0 : g a = 0) (hh0 : h a = 0) :
    fderiv ℝ (fun z ↦ f z + g z * h z) a = fderiv ℝ f a := by
  have hprod := hg.hasFDerivAt.mul hh.hasFDerivAt
  have hadd := hf.hasFDerivAt.add hprod
  change fderiv ℝ (f + g * h) a = fderiv ℝ f a
  simpa [hg0, hh0] using hadd.fderiv

/-- On a fixed direction, the same correction product has zero half-second
jet when the second factor also has zero directional first derivative. -/
theorem half_iteratedFDeriv_two_add_mul_eq_left_of_factors_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g h : E → ℝ} {a v : E}
    (hf : ContDiffAt ℝ 2 f a)
    (hg : ContDiffAt ℝ 2 g a)
    (hh : ContDiffAt ℝ 2 h a)
    (hg0 : g a = 0) (hh0 : h a = 0)
    (hhd : fderiv ℝ h a v = 0) :
    (2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2
        (fun z ↦ f z + g z * h z) a (fun _ ↦ v) =
      (2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2 f a (fun _ ↦ v) := by
  let line := sixNodeCoordinateLine a v
  have hline : ContDiffAt ℝ 2 line 0 :=
    contDiffAt_sixNodeCoordinateLine_two a v
  have hfl : ContDiffAt ℝ 2 (fun s ↦ f (line s)) 0 := by
    have hf' : ContDiffAt ℝ 2 f (line 0) := by
      simpa [line, sixNodeCoordinateLine] using hf
    exact hf'.comp 0 hline
  have hgl : ContDiffAt ℝ 2 (fun s ↦ g (line s)) 0 := by
    have hg' : ContDiffAt ℝ 2 g (line 0) := by
      simpa [line, sixNodeCoordinateLine] using hg
    exact hg'.comp 0 hline
  have hhl : ContDiffAt ℝ 2 (fun s ↦ h (line s)) 0 := by
    have hh' : ContDiffAt ℝ 2 h (line 0) := by
      simpa [line, sixNodeCoordinateLine] using hh
    exact hh'.comp 0 hline
  have hhline : HasDerivAt (fun s ↦ h (line s))
      (fderiv ℝ h a v) 0 := by
    have hhF : HasFDerivAt h (fderiv ℝ h a) a :=
      hh.differentiableAt (by norm_num) |>.hasFDerivAt
    have hhF' : HasFDerivAt h (fderiv ℝ h a) (line 0) := by
      simpa [line, sixNodeCoordinateLine] using hhF
    have hcomp := hhF'.comp_hasDerivAt 0
      (hasDerivAt_sixNodeCoordinateLine a v)
    simpa [line, sixNodeCoordinateLine, Function.comp_def] using hcomp
  have hsum : ContDiffAt ℝ 2
      (fun z ↦ f z + g z * h z) a := hf.add (hg.mul hh)
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  rw [fderiv_fderiv_apply_eq_iteratedDeriv_two_coordinateLine hsum,
    fderiv_fderiv_apply_eq_iteratedDeriv_two_coordinateLine hf]
  change (2 : ℝ)⁻¹ • iteratedDeriv 2
      ((fun s ↦ f (line s)) + fun s ↦ g (line s) * h (line s)) 0 =
    (2 : ℝ)⁻¹ • iteratedDeriv 2 (fun s ↦ f (line s)) 0
  rw [iteratedDeriv_add hfl (hgl.mul hhl)]
  have hline0 : line 0 = a := by simp [line, sixNodeCoordinateLine]
  have hgline0 : g (line 0) = 0 := by simpa [hline0] using hg0
  have hhline0 : h (line 0) = 0 := by simpa [hline0] using hh0
  have hderivline : deriv (fun s ↦ h (line s)) 0 = 0 := by
    rw [hhline.deriv, hhd]
  have hprod := half_iteratedDeriv_two_mul hgl hhl
  rw [hgline0, hhline0, hderivline] at hprod
  have hprod0 : (2 : ℝ)⁻¹ *
      iteratedDeriv 2 (fun s ↦ g (line s) * h (line s)) 0 = 0 := by
    simpa using hprod
  simp only [smul_eq_mul]
  calc
    (2 : ℝ)⁻¹ *
          (iteratedDeriv 2 (fun s ↦ f (line s)) 0 +
            iteratedDeriv 2 (fun s ↦ g (line s) * h (line s)) 0) =
        (2 : ℝ)⁻¹ * iteratedDeriv 2 (fun s ↦ f (line s)) 0 +
          (2 : ℝ)⁻¹ *
            iteratedDeriv 2 (fun s ↦ g (line s) * h (line s)) 0 := by
      ring
    _ = (2 : ℝ)⁻¹ * iteratedDeriv 2 (fun s ↦ f (line s)) 0 := by
      rw [hprod0, add_zero]

/-- A linear reparametrization carries a repeated second-derivative
direction to its image direction. -/
theorem half_iteratedFDeriv_two_comp_continuousLinearMap_zero
    {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : E → ℝ} (L : Z →L[ℝ] E)
    (hf : ContDiffAt ℝ 2 f 0) (v : Z) :
    (2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2
        (fun z ↦ f (L z)) 0 (fun _ ↦ v) =
      (2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2 f 0
        (fun _ ↦ L v) := by
  have hcomp : ContDiffAt ℝ 2 (fun z ↦ f (L z)) 0 := by
    have hf' : ContDiffAt ℝ 2 f (L (0 : Z)) := by
      simpa using hf
    exact hf'.comp 0 L.contDiff.contDiffAt
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  rw [fderiv_fderiv_apply_eq_iteratedDeriv_two_coordinateLine hcomp,
    fderiv_fderiv_apply_eq_iteratedDeriv_two_coordinateLine hf]
  congr 2
  funext s
  simp [sixNodeCoordinateLine]

/-! ## Lower moved-root jets -/

/-- Moving the lower evaluation root does not alter the first jet: both
factors in the exact correction vanish at the fixed point. -/
theorem sixNodeActualMovingLowerRootNormalReturn_fderiv_eq_projection
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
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
    (hrs : rho < sigma)
    (hfirst : fderiv ℝ
      (sixNodeActualFactorNormalIncrement
        hlam hw hsum hfixed hcoprime)
      (sixNodeExplicitFactorCoordinates lam w) = 0) :
    fderiv ℝ
      (sixNodeActualMovingLowerRootNormalReturn
        hlam hw hsum hfixed hcoprime rho sigma) 0 =
      sixNodeRootValueProjection 0 := by
  let f := sixNodeActualLowerRootNormalReturn
    hlam hw hsum hfixed hcoprime rho sigma
  let g : (Fin 2 → ℝ) → ℝ := fun z ↦
    (sixNodeActualReturnedNormalCoefficients
      hlam hw hsum hfixed hcoprime rho sigma z) 1
  let h : (Fin 2 → ℝ) → ℝ := fun z ↦
    sixNodeActualReturnedLowerRoot
      hlam hw hsum hfixed hcoprime rho sigma z - rho
  have hf : DifferentiableAt ℝ f 0 :=
    (contDiffAt_sixNodeActualLowerRootNormalReturn
      hlam hw hsum hfixed hcoprime rho sigma).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ g 0 := by
    have hU := contDiffAt_sixNodeActualReturnedNormalCoefficients
      hlam hw hsum hfixed hcoprime rho sigma
    exact ((contDiffAt_apply ℝ (fun _ ↦ ℝ) 1
      ((sixNodeActualReturnedNormalCoefficients
        hlam hw hsum hfixed hcoprime rho sigma) 0)).comp 0 hU).differentiableAt
        (by simp)
  have hh : DifferentiableAt ℝ h 0 :=
    ((contDiffAt_sixNodeActualReturnedLowerRoot
      hlam hw hsum hfixed hcoprime hK hrs).sub contDiffAt_const).differentiableAt
        (by simp)
  have hg0 : g 0 = 0 := by
    simp [g]
  have hh0 : h 0 = 0 := by
    simp [h, sixNodeActualReturnedLowerRoot_zero
      hlam hw hsum hfixed hcoprime hK hrs]
  have hcorr := fderiv_add_mul_eq_left_of_factors_zero
    hf hg hh hg0 hh0
  have hfun :
      sixNodeActualMovingLowerRootNormalReturn
          hlam hw hsum hfixed hcoprime rho sigma =
        fun z ↦ f z + g z * h z := by
    funext z
    exact sixNodeActualMovingLowerRootNormalReturn_eq
      hlam hw hsum hfixed hcoprime hrs.ne z
  rw [hfun, hcorr]
  exact sixNodeActualLowerRootNormalReturn_fderiv_eq_projection
    hlam hw hsum hfixed hcoprime rho sigma hfirst

/-- In the pure transverse lower-root direction, the moved-root correction
has zero half-second jet provided the returned lower root has zero first
motion in that direction. -/
theorem sixNodeActualMovingLowerRootNormalReturn_pureTransverse_halfSecond_eq
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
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
    (hrs : rho < sigma)
    (hroot : HasDerivAt
      (fun s : ℝ ↦ sixNodeActualReturnedLowerRoot
        hlam hw hsum hfixed hcoprime rho sigma
          (s • (![0, 1] : Fin 2 → ℝ))) 0 0) :
    (2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2
      (sixNodeActualMovingLowerRootNormalReturn
        hlam hw hsum hfixed hcoprime rho sigma) 0
          (fun _ ↦ (![0, 1] : Fin 2 → ℝ)) =
      (2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2
        (sixNodeActualLowerRootNormalReturn
          hlam hw hsum hfixed hcoprime rho sigma) 0
            (fun _ ↦ (![0, 1] : Fin 2 → ℝ)) := by
  let f := sixNodeActualLowerRootNormalReturn
    hlam hw hsum hfixed hcoprime rho sigma
  let g : (Fin 2 → ℝ) → ℝ := fun z ↦
    (sixNodeActualReturnedNormalCoefficients
      hlam hw hsum hfixed hcoprime rho sigma z) 1
  let h : (Fin 2 → ℝ) → ℝ := fun z ↦
    sixNodeActualReturnedLowerRoot
      hlam hw hsum hfixed hcoprime rho sigma z - rho
  let v : Fin 2 → ℝ := ![0, 1]
  have hf : ContDiffAt ℝ 2 f 0 :=
    (contDiffAt_sixNodeActualLowerRootNormalReturn
      hlam hw hsum hfixed hcoprime rho sigma).of_le (by norm_num)
  have hg : ContDiffAt ℝ 2 g 0 := by
    have hU := contDiffAt_sixNodeActualReturnedNormalCoefficients
      hlam hw hsum hfixed hcoprime rho sigma
    exact ((contDiffAt_apply ℝ (fun _ ↦ ℝ) 1
      ((sixNodeActualReturnedNormalCoefficients
        hlam hw hsum hfixed hcoprime rho sigma) 0)).comp 0 hU).of_le
          (by norm_num)
  have hrootSmooth := contDiffAt_sixNodeActualReturnedLowerRoot
    hlam hw hsum hfixed hcoprime hK hrs
  have hh : ContDiffAt ℝ 2 h 0 :=
    (hrootSmooth.sub contDiffAt_const).of_le (by norm_num)
  have hg0 : g 0 = 0 := by simp [g]
  have hh0 : h 0 = 0 := by
    simp [h, sixNodeActualReturnedLowerRoot_zero
      hlam hw hsum hfixed hcoprime hK hrs]
  have hrootChain : HasDerivAt
      (fun s : ℝ ↦ sixNodeActualReturnedLowerRoot
        hlam hw hsum hfixed hcoprime rho sigma (s • v))
      (fderiv ℝ
        (sixNodeActualReturnedLowerRoot
          hlam hw hsum hfixed hcoprime rho sigma) 0 v) 0 := by
    have hout : HasFDerivAt
        (sixNodeActualReturnedLowerRoot
          hlam hw hsum hfixed hcoprime rho sigma)
        (fderiv ℝ
          (sixNodeActualReturnedLowerRoot
            hlam hw hsum hfixed hcoprime rho sigma) 0) 0 :=
      hrootSmooth.differentiableAt (by simp) |>.hasFDerivAt
    have hout' : HasFDerivAt
        (sixNodeActualReturnedLowerRoot
          hlam hw hsum hfixed hcoprime rho sigma)
        (fderiv ℝ
          (sixNodeActualReturnedLowerRoot
            hlam hw hsum hfixed hcoprime rho sigma) 0)
        (sixNodeCoordinateLine (0 : Fin 2 → ℝ) v 0) := by
      simpa [sixNodeCoordinateLine] using hout
    have hcomp := hout'.comp_hasDerivAt 0
      (hasDerivAt_sixNodeCoordinateLine (0 : Fin 2 → ℝ) v)
    simpa [sixNodeCoordinateLine, Function.comp_def] using hcomp
  have hroot' : HasDerivAt
      (fun s : ℝ ↦ sixNodeActualReturnedLowerRoot
        hlam hw hsum hfixed hcoprime rho sigma (s • v)) 0 0 := by
    simpa [v] using hroot
  have hrootF : fderiv ℝ
      (sixNodeActualReturnedLowerRoot
        hlam hw hsum hfixed hcoprime rho sigma) 0 v = 0 :=
    hrootChain.unique hroot'
  have hhd : fderiv ℝ h 0 v = 0 := by
    have hdiff := hrootSmooth.differentiableAt (by simp)
    have heq := (hdiff.hasFDerivAt.sub_const rho).fderiv
    have happ := congrArg
      (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L v) heq
    simpa [h, hrootF] using happ
  have hcorr :=
    half_iteratedFDeriv_two_add_mul_eq_left_of_factors_zero
      hf hg hh hg0 hh0 hhd
  have hfun :
      sixNodeActualMovingLowerRootNormalReturn
          hlam hw hsum hfixed hcoprime rho sigma =
        fun z ↦ f z + g z * h z := by
    funext z
    exact sixNodeActualMovingLowerRootNormalReturn_eq
      hlam hw hsum hfixed hcoprime hrs.ne z
  simpa [hfun, f, v] using hcorr

/-- The decisive pure transverse half-second jet of the moving lower-root
return is therefore the already computed actual curvature. -/
theorem sixNodeActualMovingLowerRootNormalReturn_pureTransverse_halfSecond_eq_curvature
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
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
    (hrs : rho < sigma)
    (hroot : HasDerivAt
      (fun s : ℝ ↦ sixNodeActualReturnedLowerRoot
        hlam hw hsum hfixed hcoprime rho sigma
          (s • (![0, 1] : Fin 2 → ℝ))) 0 0) :
    (2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2
      (sixNodeActualMovingLowerRootNormalReturn
        hlam hw hsum hfixed hcoprime rho sigma) 0
          (fun _ ↦ (![0, 1] : Fin 2 → ℝ)) =
      (sixNodeActualRootCurvatureB
        hlam hw hsum hfixed hcoprime
          (sixNodeAffineFromRootValues rho sigma ![0, 1])
          (sixNodeAffineFromRootValues rho sigma ![0, 1])).eval rho := by
  rw [sixNodeActualMovingLowerRootNormalReturn_pureTransverse_halfSecond_eq
    hlam hw hsum hfixed hcoprime hK hrs hroot]
  exact sixNodeActualLowerRootNormalReturn_halfSecond_eq_curvature
    hlam hw hsum hfixed hcoprime rho sigma ![0, 1]

/-- Local one-crossing barrier for the moving lower-root normal
coordinate. -/
theorem exists_sixNodeActualMovingLowerRootNormalReturn_nonneg_barrier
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
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma)
    (hfirst : fderiv ℝ
      (sixNodeActualFactorNormalIncrement
        hlam hw hsum hfixed hcoprime)
      (sixNodeExplicitFactorCoordinates lam w) = 0)
    (hroot : HasDerivAt
      (fun s : ℝ ↦ sixNodeActualReturnedLowerRoot
        hlam hw hsum hfixed hcoprime rho sigma
          (s • (![0, 1] : Fin 2 → ℝ))) 0 0)
    (hcurv : HasSixNodeActualRootCurvatureEvaluations
      (sixNodeActualRootCurvatureB hlam hw hsum hfixed hcoprime)
      P Q D C rho sigma)
    (hGamma : 0 < sixNodeFirstRootCurvature P Q D C rho sigma) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ x y : ℝ,
      0 ≤ x → |x| < delta → |y| < delta →
        0 ≤ sixNodeActualMovingLowerRootNormalReturn
          hlam hw hsum hfixed hcoprime rho sigma ![x, y] := by
  let f := sixNodeActualMovingLowerRootNormalReturn
    hlam hw hsum hfixed hcoprime rho sigma
  let e0 : Fin 2 → ℝ := ![1, 0]
  let e1 : Fin 2 → ℝ := ![0, 1]
  let H := fderiv ℝ (fderiv ℝ f) 0
  let b := (2 : ℝ)⁻¹ • H e0 e0
  let c := (2 : ℝ)⁻¹ • H e0 e1 +
    (2 : ℝ)⁻¹ • H e1 e0
  let B := sixNodeActualRootCurvatureB
    hlam hw hsum hfixed hcoprime
  let U1 := sixNodeAffineFromRootValues rho sigma ![0, 1]
  let d := (B U1 U1).eval rho
  apply ContDiffAt.exists_twoVariable_nonneg_barrier
    (f := f) (a := (1 : ℝ)) (b := b) (c := c) (d := d)
  · exact (contDiffAt_sixNodeActualMovingLowerRootNormalReturn
      hlam hw hsum hfixed hcoprime hK hrs).of_le (by norm_num)
  · exact sixNodeActualMovingLowerRootNormalReturn_zero
      hlam hw hsum hfixed hcoprime rho sigma
  · norm_num
  · dsimp [d, B, U1]
    rw [sixNodeActualRootCurvatureB_secondBasis_eval_rho
      hlam hw hsum hfixed hcoprime hrs.ne hcurv]
    exact mul_pos
      (sq_pos_iff.mpr (inv_ne_zero (sub_ne_zero.mpr hrs.ne.symm))) hGamma
  · intro x y
    rw [sixNodeActualMovingLowerRootNormalReturn_fderiv_eq_projection
      hlam hw hsum hfixed hcoprime hK hrs hfirst]
    simp [f]
  · intro x y
    have hexp := half_iteratedFDeriv_two_fin2_diagonal_expansion f x y
    have hdactual : (2 : ℝ)⁻¹ • H e1 e1 = d := by
      rw [show (2 : ℝ)⁻¹ • H e1 e1 =
          (2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2 f 0
            (fun _ ↦ e1) by
        simp [H, iteratedFDeriv_two_apply]]
      simpa [f, e1, d, B, U1] using
        (sixNodeActualMovingLowerRootNormalReturn_pureTransverse_halfSecond_eq_curvature
          hlam hw hsum hfixed hcoprime hK hrs hroot)
    rw [hdactual] at hexp
    simpa [H, e0, e1, b, c] using hexp

/-! ## Upper moved-root jets -/

theorem sixNodeActualMovingUpperRootNormalReturn_fderiv_eq_projection
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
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
    (hrs : rho < sigma)
    (hfirst : fderiv ℝ
      (sixNodeActualFactorNormalIncrement
        hlam hw hsum hfixed hcoprime)
      (sixNodeExplicitFactorCoordinates lam w) = 0) :
    fderiv ℝ
      (sixNodeActualMovingUpperRootNormalReturn
        hlam hw hsum hfixed hcoprime rho sigma) 0 =
      sixNodeRootValueProjection 1 := by
  let f := sixNodeActualUpperRootNormalReturn
    hlam hw hsum hfixed hcoprime rho sigma
  let g : (Fin 2 → ℝ) → ℝ := fun z ↦
    (sixNodeActualReturnedNormalCoefficients
      hlam hw hsum hfixed hcoprime rho sigma z) 1
  let h : (Fin 2 → ℝ) → ℝ := fun z ↦
    sixNodeActualReturnedUpperRoot
      hlam hw hsum hfixed hcoprime rho sigma z - sigma
  have hf : DifferentiableAt ℝ f 0 :=
    (contDiffAt_sixNodeActualUpperRootNormalReturn
      hlam hw hsum hfixed hcoprime rho sigma).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ g 0 := by
    have hU := contDiffAt_sixNodeActualReturnedNormalCoefficients
      hlam hw hsum hfixed hcoprime rho sigma
    exact ((contDiffAt_apply ℝ (fun _ ↦ ℝ) 1
      ((sixNodeActualReturnedNormalCoefficients
        hlam hw hsum hfixed hcoprime rho sigma) 0)).comp 0 hU).differentiableAt
        (by simp)
  have hh : DifferentiableAt ℝ h 0 :=
    ((contDiffAt_sixNodeActualReturnedUpperRoot
      hlam hw hsum hfixed hcoprime hK hrs).sub contDiffAt_const).differentiableAt
        (by simp)
  have hg0 : g 0 = 0 := by simp [g]
  have hh0 : h 0 = 0 := by
    simp [h, sixNodeActualReturnedUpperRoot_zero
      hlam hw hsum hfixed hcoprime hK hrs]
  have hcorr := fderiv_add_mul_eq_left_of_factors_zero
    hf hg hh hg0 hh0
  have hfun :
      sixNodeActualMovingUpperRootNormalReturn
          hlam hw hsum hfixed hcoprime rho sigma =
        fun z ↦ f z + g z * h z := by
    funext z
    exact sixNodeActualMovingUpperRootNormalReturn_eq
      hlam hw hsum hfixed hcoprime hrs.ne z
  rw [hfun, hcorr]
  exact sixNodeActualUpperRootNormalReturn_fderiv_eq_projection
    hlam hw hsum hfixed hcoprime rho sigma hfirst

theorem sixNodeActualMovingUpperRootNormalReturn_pureTransverse_halfSecond_eq
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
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
    (hrs : rho < sigma)
    (hroot : HasDerivAt
      (fun s : ℝ ↦ sixNodeActualReturnedUpperRoot
        hlam hw hsum hfixed hcoprime rho sigma
          (s • (![1, 0] : Fin 2 → ℝ))) 0 0) :
    (2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2
      (sixNodeActualMovingUpperRootNormalReturn
        hlam hw hsum hfixed hcoprime rho sigma) 0
          (fun _ ↦ (![1, 0] : Fin 2 → ℝ)) =
      (2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2
        (sixNodeActualUpperRootNormalReturn
          hlam hw hsum hfixed hcoprime rho sigma) 0
            (fun _ ↦ (![1, 0] : Fin 2 → ℝ)) := by
  let f := sixNodeActualUpperRootNormalReturn
    hlam hw hsum hfixed hcoprime rho sigma
  let g : (Fin 2 → ℝ) → ℝ := fun z ↦
    (sixNodeActualReturnedNormalCoefficients
      hlam hw hsum hfixed hcoprime rho sigma z) 1
  let h : (Fin 2 → ℝ) → ℝ := fun z ↦
    sixNodeActualReturnedUpperRoot
      hlam hw hsum hfixed hcoprime rho sigma z - sigma
  let v : Fin 2 → ℝ := ![1, 0]
  have hf : ContDiffAt ℝ 2 f 0 :=
    (contDiffAt_sixNodeActualUpperRootNormalReturn
      hlam hw hsum hfixed hcoprime rho sigma).of_le (by norm_num)
  have hg : ContDiffAt ℝ 2 g 0 := by
    have hU := contDiffAt_sixNodeActualReturnedNormalCoefficients
      hlam hw hsum hfixed hcoprime rho sigma
    exact ((contDiffAt_apply ℝ (fun _ ↦ ℝ) 1
      ((sixNodeActualReturnedNormalCoefficients
        hlam hw hsum hfixed hcoprime rho sigma) 0)).comp 0 hU).of_le
          (by norm_num)
  have hrootSmooth := contDiffAt_sixNodeActualReturnedUpperRoot
    hlam hw hsum hfixed hcoprime hK hrs
  have hh : ContDiffAt ℝ 2 h 0 :=
    (hrootSmooth.sub contDiffAt_const).of_le (by norm_num)
  have hg0 : g 0 = 0 := by simp [g]
  have hh0 : h 0 = 0 := by
    simp [h, sixNodeActualReturnedUpperRoot_zero
      hlam hw hsum hfixed hcoprime hK hrs]
  have hrootChain : HasDerivAt
      (fun s : ℝ ↦ sixNodeActualReturnedUpperRoot
        hlam hw hsum hfixed hcoprime rho sigma (s • v))
      (fderiv ℝ
        (sixNodeActualReturnedUpperRoot
          hlam hw hsum hfixed hcoprime rho sigma) 0 v) 0 := by
    have hout : HasFDerivAt
        (sixNodeActualReturnedUpperRoot
          hlam hw hsum hfixed hcoprime rho sigma)
        (fderiv ℝ
          (sixNodeActualReturnedUpperRoot
            hlam hw hsum hfixed hcoprime rho sigma) 0) 0 :=
      hrootSmooth.differentiableAt (by simp) |>.hasFDerivAt
    have hout' : HasFDerivAt
        (sixNodeActualReturnedUpperRoot
          hlam hw hsum hfixed hcoprime rho sigma)
        (fderiv ℝ
          (sixNodeActualReturnedUpperRoot
            hlam hw hsum hfixed hcoprime rho sigma) 0)
        (sixNodeCoordinateLine (0 : Fin 2 → ℝ) v 0) := by
      simpa [sixNodeCoordinateLine] using hout
    have hcomp := hout'.comp_hasDerivAt 0
      (hasDerivAt_sixNodeCoordinateLine (0 : Fin 2 → ℝ) v)
    simpa [sixNodeCoordinateLine, Function.comp_def] using hcomp
  have hroot' : HasDerivAt
      (fun s : ℝ ↦ sixNodeActualReturnedUpperRoot
        hlam hw hsum hfixed hcoprime rho sigma (s • v)) 0 0 := by
    simpa [v] using hroot
  have hrootF : fderiv ℝ
      (sixNodeActualReturnedUpperRoot
        hlam hw hsum hfixed hcoprime rho sigma) 0 v = 0 :=
    hrootChain.unique hroot'
  have hhd : fderiv ℝ h 0 v = 0 := by
    have hdiff := hrootSmooth.differentiableAt (by simp)
    have heq := (hdiff.hasFDerivAt.sub_const sigma).fderiv
    have happ := congrArg
      (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L v) heq
    simpa [h, hrootF] using happ
  have hcorr :=
    half_iteratedFDeriv_two_add_mul_eq_left_of_factors_zero
      hf hg hh hg0 hh0 hhd
  have hfun :
      sixNodeActualMovingUpperRootNormalReturn
          hlam hw hsum hfixed hcoprime rho sigma =
        fun z ↦ f z + g z * h z := by
    funext z
    exact sixNodeActualMovingUpperRootNormalReturn_eq
      hlam hw hsum hfixed hcoprime hrs.ne z
  simpa [hfun, f, v] using hcorr

theorem sixNodeActualMovingUpperRootNormalReturn_pureTransverse_halfSecond_eq_curvature
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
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
    (hrs : rho < sigma)
    (hroot : HasDerivAt
      (fun s : ℝ ↦ sixNodeActualReturnedUpperRoot
        hlam hw hsum hfixed hcoprime rho sigma
          (s • (![1, 0] : Fin 2 → ℝ))) 0 0) :
    (2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2
      (sixNodeActualMovingUpperRootNormalReturn
        hlam hw hsum hfixed hcoprime rho sigma) 0
          (fun _ ↦ (![1, 0] : Fin 2 → ℝ)) =
      (sixNodeActualRootCurvatureB
        hlam hw hsum hfixed hcoprime
          (sixNodeAffineFromRootValues rho sigma ![1, 0])
          (sixNodeAffineFromRootValues rho sigma ![1, 0])).eval sigma := by
  rw [sixNodeActualMovingUpperRootNormalReturn_pureTransverse_halfSecond_eq
    hlam hw hsum hfixed hcoprime hK hrs hroot]
  exact sixNodeActualUpperRootNormalReturn_halfSecond_eq_curvature
    hlam hw hsum hfixed hcoprime rho sigma ![1, 0]

/-- The moving upper-root return with coordinates ordered `(upper, lower)`. -/
noncomputable def sixNodeActualMovingUpperRootNormalReturnSwapped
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
  sixNodeActualMovingUpperRootNormalReturn
    hlam hw hsum hfixed hcoprime rho sigma (sixNodeRootValueSwap z)

@[simp]
theorem sixNodeActualMovingUpperRootNormalReturnSwapped_apply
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
    sixNodeActualMovingUpperRootNormalReturnSwapped
        hlam hw hsum hfixed hcoprime rho sigma ![x, y] =
      sixNodeActualMovingUpperRootNormalReturn
        hlam hw hsum hfixed hcoprime rho sigma ![y, x] := by
  rfl

theorem contDiffAt_sixNodeActualMovingUpperRootNormalReturnSwapped
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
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
    (hrs : rho < sigma) :
    ContDiffAt ℝ ⊤
      (sixNodeActualMovingUpperRootNormalReturnSwapped
        hlam hw hsum hfixed hcoprime rho sigma) 0 := by
  have houter := contDiffAt_sixNodeActualMovingUpperRootNormalReturn
    hlam hw hsum hfixed hcoprime hK hrs
  have houter' : ContDiffAt ℝ ⊤
      (sixNodeActualMovingUpperRootNormalReturn
        hlam hw hsum hfixed hcoprime rho sigma)
      (sixNodeRootValueSwap (0 : Fin 2 → ℝ)) := by
    rw [sixNodeRootValueSwap_zero]
    exact houter
  exact houter'.comp 0 sixNodeRootValueSwap.contDiff.contDiffAt

@[simp]
theorem sixNodeActualMovingUpperRootNormalReturnSwapped_zero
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
    sixNodeActualMovingUpperRootNormalReturnSwapped
      hlam hw hsum hfixed hcoprime rho sigma 0 = 0 := by
  change sixNodeActualMovingUpperRootNormalReturn
    hlam hw hsum hfixed hcoprime rho sigma
      (sixNodeRootValueSwap 0) = 0
  rw [sixNodeRootValueSwap_zero]
  exact sixNodeActualMovingUpperRootNormalReturn_zero
    hlam hw hsum hfixed hcoprime rho sigma

theorem sixNodeActualMovingUpperRootNormalReturnSwapped_fderiv_eq_projection
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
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
    (hrs : rho < sigma)
    (hfirst : fderiv ℝ
      (sixNodeActualFactorNormalIncrement
        hlam hw hsum hfixed hcoprime)
      (sixNodeExplicitFactorCoordinates lam w) = 0) :
    fderiv ℝ
      (sixNodeActualMovingUpperRootNormalReturnSwapped
        hlam hw hsum hfixed hcoprime rho sigma) 0 =
      sixNodeRootValueProjection 0 := by
  have houterDiff :=
    (contDiffAt_sixNodeActualMovingUpperRootNormalReturn
      hlam hw hsum hfixed hcoprime hK hrs).differentiableAt (by simp)
  have houter : HasFDerivAt
      (sixNodeActualMovingUpperRootNormalReturn
        hlam hw hsum hfixed hcoprime rho sigma)
      (sixNodeRootValueProjection 1) 0 := by
    simpa [sixNodeActualMovingUpperRootNormalReturn_fderiv_eq_projection
      hlam hw hsum hfixed hcoprime hK hrs hfirst] using
        houterDiff.hasFDerivAt
  have houterAt : HasFDerivAt
      (sixNodeActualMovingUpperRootNormalReturn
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
      (sixNodeActualMovingUpperRootNormalReturn
        hlam hw hsum hfixed hcoprime rho sigma) ∘
          (sixNodeRootValueSwap : (Fin 2 → ℝ) → (Fin 2 → ℝ)) =
        sixNodeActualMovingUpperRootNormalReturnSwapped
          hlam hw hsum hfixed hcoprime rho sigma := by
    funext z
    rfl
  rw [← hfun]
  exact hcomp.fderiv

theorem sixNodeActualMovingUpperRootNormalReturnSwapped_pureTransverse_halfSecond_eq_curvature
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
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
    (hrs : rho < sigma)
    (hroot : HasDerivAt
      (fun s : ℝ ↦ sixNodeActualReturnedUpperRoot
        hlam hw hsum hfixed hcoprime rho sigma
          (s • (![1, 0] : Fin 2 → ℝ))) 0 0) :
    (2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2
      (sixNodeActualMovingUpperRootNormalReturnSwapped
        hlam hw hsum hfixed hcoprime rho sigma) 0
          (fun _ ↦ (![0, 1] : Fin 2 → ℝ)) =
      (sixNodeActualRootCurvatureB
        hlam hw hsum hfixed hcoprime
          (sixNodeAffineFromRootValues rho sigma ![1, 0])
          (sixNodeAffineFromRootValues rho sigma ![1, 0])).eval sigma := by
  have hcomp := half_iteratedFDeriv_two_comp_continuousLinearMap_zero
    sixNodeRootValueSwap
    ((contDiffAt_sixNodeActualMovingUpperRootNormalReturn
      hlam hw hsum hfixed hcoprime hK hrs).of_le (by norm_num))
    (![0, 1] : Fin 2 → ℝ)
  rw [show sixNodeRootValueSwap (![0, 1] : Fin 2 → ℝ) = ![1, 0] by
    rfl] at hcomp
  rw [show (fun z ↦ sixNodeActualMovingUpperRootNormalReturn
      hlam hw hsum hfixed hcoprime rho sigma (sixNodeRootValueSwap z)) =
      sixNodeActualMovingUpperRootNormalReturnSwapped
        hlam hw hsum hfixed hcoprime rho sigma by rfl] at hcomp
  rw [hcomp]
  exact sixNodeActualMovingUpperRootNormalReturn_pureTransverse_halfSecond_eq_curvature
    hlam hw hsum hfixed hcoprime hK hrs hroot

/-- Local one-crossing barrier for the moving upper-root normal
coordinate, stated in the original `(lower, upper)` order. -/
theorem exists_sixNodeActualMovingUpperRootNormalReturn_nonneg_barrier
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
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma)
    (hfirst : fderiv ℝ
      (sixNodeActualFactorNormalIncrement
        hlam hw hsum hfixed hcoprime)
      (sixNodeExplicitFactorCoordinates lam w) = 0)
    (hroot : HasDerivAt
      (fun s : ℝ ↦ sixNodeActualReturnedUpperRoot
        hlam hw hsum hfixed hcoprime rho sigma
          (s • (![1, 0] : Fin 2 → ℝ))) 0 0)
    (hcurv : HasSixNodeActualRootCurvatureEvaluations
      (sixNodeActualRootCurvatureB hlam hw hsum hfixed hcoprime)
      P Q D C rho sigma)
    (hGamma : 0 < sixNodeSecondRootCurvature P Q D C rho sigma) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ x y : ℝ,
      0 ≤ x → |x| < delta → |y| < delta →
        0 ≤ sixNodeActualMovingUpperRootNormalReturn
          hlam hw hsum hfixed hcoprime rho sigma ![y, x] := by
  let f := sixNodeActualMovingUpperRootNormalReturnSwapped
    hlam hw hsum hfixed hcoprime rho sigma
  let e0 : Fin 2 → ℝ := ![1, 0]
  let e1 : Fin 2 → ℝ := ![0, 1]
  let H := fderiv ℝ (fderiv ℝ f) 0
  let b := (2 : ℝ)⁻¹ • H e0 e0
  let c := (2 : ℝ)⁻¹ • H e0 e1 +
    (2 : ℝ)⁻¹ • H e1 e0
  let B := sixNodeActualRootCurvatureB
    hlam hw hsum hfixed hcoprime
  let U0 := sixNodeAffineFromRootValues rho sigma ![1, 0]
  let d := (B U0 U0).eval sigma
  have hbarrier := ContDiffAt.exists_twoVariable_nonneg_barrier
    (f := f) (a := (1 : ℝ)) (b := b) (c := c) (d := d)
    ((contDiffAt_sixNodeActualMovingUpperRootNormalReturnSwapped
      hlam hw hsum hfixed hcoprime hK hrs).of_le (by norm_num))
    (sixNodeActualMovingUpperRootNormalReturnSwapped_zero
      hlam hw hsum hfixed hcoprime rho sigma)
    (by norm_num)
    (by
      dsimp [d, B, U0]
      rw [sixNodeActualRootCurvatureB_firstBasis_eval_sigma
        hlam hw hsum hfixed hcoprime hrs.ne hcurv]
      exact mul_pos
        (sq_pos_iff.mpr (inv_ne_zero (sub_ne_zero.mpr hrs.ne))) hGamma)
    (by
      intro x y
      rw [sixNodeActualMovingUpperRootNormalReturnSwapped_fderiv_eq_projection
        hlam hw hsum hfixed hcoprime hK hrs hfirst]
      simp)
    (by
      intro x y
      have hexp := half_iteratedFDeriv_two_fin2_diagonal_expansion f x y
      have hdactual : (2 : ℝ)⁻¹ • H e1 e1 = d := by
        rw [show (2 : ℝ)⁻¹ • H e1 e1 =
            (2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2 f 0
              (fun _ ↦ e1) by
          simp [H, iteratedFDeriv_two_apply]]
        simpa [f, e1, d, B, U0] using
          (sixNodeActualMovingUpperRootNormalReturnSwapped_pureTransverse_halfSecond_eq_curvature
            hlam hw hsum hfixed hcoprime hK hrs hroot)
      rw [hdactual] at hexp
      simpa [H, e0, e1, b, c] using hexp)
  simpa [f, sixNodeActualMovingUpperRootNormalReturnSwapped_apply] using hbarrier

end

end ProofProject
