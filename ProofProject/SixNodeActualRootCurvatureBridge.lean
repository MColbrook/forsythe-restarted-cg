module

public import ProofProject.SixNodeActualCoordinateDerivative
public import ProofProject.SixNodeCurvature
public import ProofProject.CubicRemainder
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section


/-!
# Actual clean six-node root-curvature chart

This file turns the injective differential of the explicit `(H,K,U)`
coordinates into an local coordinate chart on the probability
simplex. It then defines the actual two-block affine-normal increment and
its half Hessian. Thus the bilinear map occurring in
`HasSixNodeActualRootCurvatureEvaluations` is no longer an opaque object: it
is the Hessian of the canonical finite-moment return in the canonical local
coordinates.

The two scalar evaluations of that Hessian are left as the sharply isolated
second-order algebraic calculation.
-/

namespace ProofProject

noncomputable section

open Filter Asymptotics
open scoped Topology

private theorem sixNode_contDiff_top_ne_zero :
    (⊤ : WithTop ℕ∞) ≠ 0 := by simp

/-- Add a sum-zero tangent vector to a probability weight. -/
def sixNodeTangentWeight
    (w : Fin 6 → ℝ) (z : SixNodeProbabilityTangent) : Fin 6 → ℝ :=
  fun i ↦ w i + z.1 i

@[simp]
theorem sixNodeTangentWeight_zero (w : Fin 6 → ℝ) :
    sixNodeTangentWeight w 0 = w := by
  funext i
  simp [sixNodeTangentWeight]

/-- The derivative of the affine tangent parametrization is the canonical
subtype inclusion. -/
theorem hasFDerivAt_sixNodeTangentWeight
    (w : Fin 6 → ℝ) :
    HasFDerivAt (sixNodeTangentWeight w)
      (LinearMap.ker sixNodeWeightSumLinear).subtypeL 0 := by
  have hconst : HasFDerivAt
      (fun _ : SixNodeProbabilityTangent ↦ w)
      (0 : SixNodeProbabilityTangent →L[ℝ] (Fin 6 → ℝ)) 0 :=
    by fun_prop
  have hsubtype : HasFDerivAt
      (fun z : SixNodeProbabilityTangent ↦ z.1)
      (LinearMap.ker sixNodeWeightSumLinear).subtypeL 0 :=
    (LinearMap.ker sixNodeWeightSumLinear).subtypeL.hasFDerivAt
  simpa [sixNodeTangentWeight] using hconst.add hsubtype

/-- The actual explicit coordinates restricted to the affine probability
hyperplane through `w`. -/
def sixNodeExplicitFactorTangentChart
    (lam w : Fin 6 → ℝ) :
    SixNodeProbabilityTangent → SixNodeFactorCoordinateSpace :=
  fun z ↦ sixNodeExplicitFactorCoordinates lam (sixNodeTangentWeight w z)

theorem contDiffAt_sixNodeExplicitFactorTangentChart_of_positive_regular
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0) :
    ContDiffAt ℝ ⊤ (sixNodeExplicitFactorTangentChart lam w) 0 := by
  have htangent : ContDiffAt ℝ ⊤ (sixNodeTangentWeight w) 0 := by
    have hconst : ContDiffAt ℝ ⊤
        (fun _ : SixNodeProbabilityTangent ↦ w) 0 := contDiffAt_const
    have hsubtype : ContDiffAt ℝ ⊤
        (fun z : SixNodeProbabilityTangent ↦ z.1) 0 :=
      (LinearMap.ker sixNodeWeightSumLinear).subtypeL.contDiff.contDiffAt
    change ContDiffAt ℝ ⊤
      (fun z : SixNodeProbabilityTangent ↦ w + z.1) 0
    exact hconst.add hsubtype
  have houter : ContDiffAt ℝ ⊤
      (sixNodeExplicitFactorCoordinates lam) (sixNodeTangentWeight w 0) := by
    simpa using
      contDiffAt_sixNodeExplicitFactorCoordinates_of_positive_regular
        hlam hw heval
  exact houter.comp 0 htangent

/-- The derivative of the restricted chart is exactly the already identified
tangent derivative. -/
theorem hasFDerivAt_sixNodeExplicitFactorTangentChart_of_positive_regular
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0) :
    HasFDerivAt (sixNodeExplicitFactorTangentChart lam w)
      (sixNodeExplicitFactorCoordinateTangentFDeriv lam w) 0 := by
  have houter : HasFDerivAt (sixNodeExplicitFactorCoordinates lam)
      (fderiv ℝ (sixNodeExplicitFactorCoordinates lam) w)
      (sixNodeTangentWeight w 0) := by
    simpa using
      hasFDerivAt_sixNodeExplicitFactorCoordinates_of_positive_regular
        hlam hw heval
  change HasFDerivAt
    ((sixNodeExplicitFactorCoordinates lam) ∘ sixNodeTangentWeight w)
      (sixNodeExplicitFactorCoordinateTangentFDeriv lam w) 0
  simpa [sixNodeExplicitFactorCoordinateTangentFDeriv] using
    houter.comp 0 (hasFDerivAt_sixNodeTangentWeight w)

/-- The continuous-linear equivalence furnished by the clean fixed-sheet
coordinate differential. -/
noncomputable def sixNodeActualFactorCoordinateContinuousLinearEquiv
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    SixNodeProbabilityTangent ≃L[ℝ] SixNodeFactorCoordinateSpace :=
  (sixNodeExplicitFactorCoordinateTangentLinearEquiv_of_cleanFixedSheet
    hlam hw hsum hfixed hcoprime).toContinuousLinearEquiv

theorem hasFDerivAt_sixNodeExplicitFactorTangentChart_equiv_of_cleanFixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    HasFDerivAt (sixNodeExplicitFactorTangentChart lam w)
      (sixNodeActualFactorCoordinateContinuousLinearEquiv
        hlam hw hsum hfixed hcoprime :
          SixNodeProbabilityTangent →L[ℝ] SixNodeFactorCoordinateSpace) 0 := by
  have heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0 :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
      hlam hw hfixed
  have hderiv :=
    hasFDerivAt_sixNodeExplicitFactorTangentChart_of_positive_regular
      hlam hw heval
  have heq :
      (sixNodeActualFactorCoordinateContinuousLinearEquiv
        hlam hw hsum hfixed hcoprime :
          SixNodeProbabilityTangent →L[ℝ] SixNodeFactorCoordinateSpace) =
        sixNodeExplicitFactorCoordinateTangentFDeriv lam w := by
    apply ContinuousLinearMap.ext
    intro z
    rfl
  rw [heq]
  exact hderiv

/-- The canonical local inverse of the actual `(H,K,U)` coordinate chart. -/
noncomputable def sixNodeActualFactorCoordinateLocalInverse
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    SixNodeFactorCoordinateSpace → SixNodeProbabilityTangent :=
  let heval :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
      hlam hw hfixed
  let hchart :=
    contDiffAt_sixNodeExplicitFactorTangentChart_of_positive_regular
      hlam hw heval
  let hderiv :=
    hasFDerivAt_sixNodeExplicitFactorTangentChart_equiv_of_cleanFixedSheet
      hlam hw hsum hfixed hcoprime
  hchart.localInverse hderiv (by simp)

/-- Reconstruct an actual probability-hyperplane weight from local
`(H,K,U)` coordinates. -/
noncomputable def sixNodeActualCoordinateWeight
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (x : SixNodeFactorCoordinateSpace) : Fin 6 → ℝ :=
  sixNodeTangentWeight w
    (sixNodeActualFactorCoordinateLocalInverse
      hlam hw hsum hfixed hcoprime x)

/-- A positive fixed sheet is an exact fixed point of the squared-weight
two-block return. -/
theorem threeStepWeightReturn_eq_of_positive_sixNode_fixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    threeStepWeightReturn lam w = w := by
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0 :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
      hlam hw hfixed
  have hnext : ∀ i, 0 < threeStepWeightMap lam w i := fun i ↦
    threeStepWeightMap_pos (hw i) (heval i) hHpos
  have hHnext :=
    (sixNode_explicit_fixedSheet_base_coordinates hlam hw hfixed).1
  funext i
  have hprod := sixNode_product_at_nodes_of_fixedSheet hfixed i
  simp only [sixNodeCanonicalCubic_eval] at hprod
  unfold threeStepWeightReturn
  rw [show threeStepWeightMap lam (threeStepWeightMap lam w) i =
      threeStepWeightMap lam w i *
          threeStepWeightEval lam (threeStepWeightMap lam w) (lam i) ^ 2 /
        threeStepWeightEnergy lam (threeStepWeightMap lam w) by rfl]
  rw [hHnext]
  rw [show threeStepWeightMap lam w i =
      w i * threeStepWeightEval lam w (lam i) ^ 2 /
        threeStepWeightEnergy lam w by rfl]
  field_simp [hHpos.ne']
  calc
    w i * threeStepWeightEval lam w (lam i) ^ 2 *
          threeStepWeightEval lam (threeStepWeightMap lam w) (lam i) ^ 2 =
        w i * (threeStepWeightEval lam w (lam i) *
          threeStepWeightEval lam (threeStepWeightMap lam w) (lam i)) ^ 2 := by
      ring
    _ = w i * threeStepWeightEnergy lam w ^ 2 := by rw [hprod]

/-- The local inverse sends the base coordinates back to the zero tangent
vector. -/
@[simp]
theorem sixNodeActualFactorCoordinateLocalInverse_base
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    sixNodeActualFactorCoordinateLocalInverse
        hlam hw hsum hfixed hcoprime
          (sixNodeExplicitFactorCoordinates lam w) = 0 := by
  let heval :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
      hlam hw hfixed
  let hchart :=
    contDiffAt_sixNodeExplicitFactorTangentChart_of_positive_regular
      hlam hw heval
  let hderiv :=
    hasFDerivAt_sixNodeExplicitFactorTangentChart_equiv_of_cleanFixedSheet
      hlam hw hsum hfixed hcoprime
  unfold sixNodeActualFactorCoordinateLocalInverse
  rw [← show sixNodeExplicitFactorTangentChart lam w 0 =
      sixNodeExplicitFactorCoordinates lam w by
    simp [sixNodeExplicitFactorTangentChart]]
  apply ContDiffAt.localInverse_apply_image

/-- The coordinate inverse reconstructs the base fixed-sheet weight. -/
@[simp]
theorem sixNodeActualCoordinateWeight_base
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    sixNodeActualCoordinateWeight hlam hw hsum hfixed hcoprime
        (sixNodeExplicitFactorCoordinates lam w) = w := by
  unfold sixNodeActualCoordinateWeight
  rw [sixNodeActualFactorCoordinateLocalInverse_base
    hlam hw hsum hfixed hcoprime]
  exact sixNodeTangentWeight_zero w

/-- The coordinate inverse is smooth at the fixed-sheet base coordinate. -/
theorem contDiffAt_sixNodeActualFactorCoordinateLocalInverse
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    ContDiffAt ℝ ⊤
      (sixNodeActualFactorCoordinateLocalInverse
        hlam hw hsum hfixed hcoprime)
      (sixNodeExplicitFactorCoordinates lam w) := by
  let heval :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
      hlam hw hfixed
  let hchart :=
    contDiffAt_sixNodeExplicitFactorTangentChart_of_positive_regular
      hlam hw heval
  let hderiv :=
    hasFDerivAt_sixNodeExplicitFactorTangentChart_equiv_of_cleanFixedSheet
      hlam hw hsum hfixed hcoprime
  unfold sixNodeActualFactorCoordinateLocalInverse
  rw [← show sixNodeExplicitFactorTangentChart lam w 0 =
      sixNodeExplicitFactorCoordinates lam w by
    simp [sixNodeExplicitFactorTangentChart]]
  apply ContDiffAt.to_localInverse

/-- The reconstructed weight is smooth in actual local coordinates. -/
theorem contDiffAt_sixNodeActualCoordinateWeight
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    ContDiffAt ℝ ⊤
      (sixNodeActualCoordinateWeight hlam hw hsum hfixed hcoprime)
      (sixNodeExplicitFactorCoordinates lam w) := by
  have hinv := contDiffAt_sixNodeActualFactorCoordinateLocalInverse
    hlam hw hsum hfixed hcoprime
  have htangent : ContDiffAt ℝ ⊤ (sixNodeTangentWeight w) 0 := by
    have hconst : ContDiffAt ℝ ⊤
        (fun _ : SixNodeProbabilityTangent ↦ w) 0 := contDiffAt_const
    have hsubtype : ContDiffAt ℝ ⊤
        (fun z : SixNodeProbabilityTangent ↦ z.1) 0 :=
      (LinearMap.ker sixNodeWeightSumLinear).subtypeL.contDiff.contDiffAt
    change ContDiffAt ℝ ⊤
      (fun z : SixNodeProbabilityTangent ↦ w + z.1) 0
    exact hconst.add hsubtype
  have htangent' : ContDiffAt ℝ ⊤ (sixNodeTangentWeight w)
      (sixNodeActualFactorCoordinateLocalInverse
        hlam hw hsum hfixed hcoprime
          (sixNodeExplicitFactorCoordinates lam w)) := by
    simpa using htangent
  exact htangent'.comp _ hinv

/-- Near the base point, reconstruction is a right inverse of the
explicit coordinate map. -/
theorem eventually_sixNodeExplicitFactorCoordinates_actualCoordinateWeight
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    ∀ᶠ x in nhds (sixNodeExplicitFactorCoordinates lam w),
      sixNodeExplicitFactorCoordinates lam
          (sixNodeActualCoordinateWeight hlam hw hsum hfixed hcoprime x) = x := by
  let heval :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
      hlam hw hfixed
  let hchart :=
    contDiffAt_sixNodeExplicitFactorTangentChart_of_positive_regular
      hlam hw heval
  let hderiv :=
    hasFDerivAt_sixNodeExplicitFactorTangentChart_equiv_of_cleanFixedSheet
      hlam hw hsum hfixed hcoprime
  have hright :=
    (hchart.hasStrictFDerivAt' hderiv
      sixNode_contDiff_top_ne_zero).eventually_right_inverse
  have hlocal :
      sixNodeActualFactorCoordinateLocalInverse
          hlam hw hsum hfixed hcoprime =
        (hchart.hasStrictFDerivAt' hderiv
          sixNode_contDiff_top_ne_zero).localInverse
            (sixNodeExplicitFactorTangentChart lam w)
            (sixNodeActualFactorCoordinateContinuousLinearEquiv
              hlam hw hsum hfixed hcoprime) 0 := by
    unfold sixNodeActualFactorCoordinateLocalInverse
    rfl
  rw [← show sixNodeExplicitFactorTangentChart lam w 0 =
      sixNodeExplicitFactorCoordinates lam w by
    simp [sixNodeExplicitFactorTangentChart]]
  filter_upwards [hright] with x hx
  unfold sixNodeActualCoordinateWeight
  change sixNodeExplicitFactorTangentChart lam w
      (sixNodeActualFactorCoordinateLocalInverse
        hlam hw hsum hfixed hcoprime x) = x
  rw [hlocal]
  exact hx

/-- The actual two-block return expressed in the canonical local
`(H,K,U)` coordinates. -/
noncomputable def sixNodeActualFactorCoordinateReturn
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (x : SixNodeFactorCoordinateSpace) : SixNodeFactorCoordinateSpace :=
  sixNodeExplicitFactorCoordinates lam
    (threeStepWeightReturn lam
      (sixNodeActualCoordinateWeight hlam hw hsum hfixed hcoprime x))

@[simp]
theorem sixNodeActualFactorCoordinateReturn_base
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    sixNodeActualFactorCoordinateReturn hlam hw hsum hfixed hcoprime
        (sixNodeExplicitFactorCoordinates lam w) =
      sixNodeExplicitFactorCoordinates lam w := by
  rw [sixNodeActualFactorCoordinateReturn,
    sixNodeActualCoordinateWeight_base hlam hw hsum hfixed hcoprime,
    threeStepWeightReturn_eq_of_positive_sixNode_fixedSheet hlam hw hfixed]

/-- The actual coordinate return is smooth to all orders at a positive clean
fixed sheet. -/
theorem contDiffAt_sixNodeActualFactorCoordinateReturn
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    ContDiffAt ℝ ⊤
      (sixNodeActualFactorCoordinateReturn hlam hw hsum hfixed hcoprime)
      (sixNodeExplicitFactorCoordinates lam w) := by
  let w₁ := threeStepWeightMap lam w
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0 :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
      hlam hw hfixed
  have hw₁ : ∀ i, 0 < w₁ i := fun i ↦ by
    dsimp [w₁]
    exact threeStepWeightMap_pos (hw i) (heval i) hHpos
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have hdet₁ := sixNode_finiteMomentGram_three_det_ne_zero hlam hw₁
  have hH₁pos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw₁
  have hweight := contDiffAt_sixNodeActualCoordinateWeight
    hlam hw hsum hfixed hcoprime
  have hreturnWeight : ContDiffAt ℝ ⊤ (threeStepWeightReturn lam) w :=
    contDiffAt_threeStepWeightReturn lam hdet hHpos.ne' hdet₁ hH₁pos.ne'
  have hreturnedWeight : ContDiffAt ℝ ⊤
      (fun x ↦ threeStepWeightReturn lam
        (sixNodeActualCoordinateWeight hlam hw hsum hfixed hcoprime x))
      (sixNodeExplicitFactorCoordinates lam w) := by
    have houter : ContDiffAt ℝ ⊤ (threeStepWeightReturn lam)
        (sixNodeActualCoordinateWeight hlam hw hsum hfixed hcoprime
          (sixNodeExplicitFactorCoordinates lam w)) := by
      simpa using hreturnWeight
    exact houter.comp _ hweight
  have hcoords :=
    contDiffAt_sixNodeExplicitFactorCoordinates_of_positive_regular
      hlam hw heval
  have hcoords' : ContDiffAt ℝ ⊤
      (sixNodeExplicitFactorCoordinates lam)
      (threeStepWeightReturn lam
        (sixNodeActualCoordinateWeight hlam hw hsum hfixed hcoprime
          (sixNodeExplicitFactorCoordinates lam w))) := by
    rw [sixNodeActualCoordinateWeight_base
      hlam hw hsum hfixed hcoprime,
      threeStepWeightReturn_eq_of_positive_sixNode_fixedSheet
        hlam hw hfixed]
    exact hcoords
  exact hcoords'.comp (sixNodeExplicitFactorCoordinates lam w)
    hreturnedWeight

/-- Coefficient vector of the actual returned affine-normal increment
`U⁺-U` in local coordinates. -/
noncomputable def sixNodeActualFactorNormalIncrement
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (x : SixNodeFactorCoordinateSpace) : Fin 2 → ℝ :=
  (sixNodeActualFactorCoordinateReturn hlam hw hsum hfixed hcoprime x).2.2 -
    x.2.2

@[simp]
theorem sixNodeActualFactorCoordinateReturn_normal
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (x : SixNodeFactorCoordinateSpace) :
    (sixNodeActualFactorCoordinateReturn
        hlam hw hsum hfixed hcoprime x).2.2 =
      sixNodeExplicitFactorNormalCoefficients lam
        (threeStepWeightReturn lam
          (sixNodeActualCoordinateWeight
            hlam hw hsum hfixed hcoprime x)) := by
  rfl

@[simp]
theorem sixNodeActualFactorNormalIncrement_base
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    sixNodeActualFactorNormalIncrement hlam hw hsum hfixed hcoprime
        (sixNodeExplicitFactorCoordinates lam w) = 0 := by
  simp [sixNodeActualFactorNormalIncrement]

theorem contDiffAt_sixNodeActualFactorNormalIncrement
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    ContDiffAt ℝ ⊤
      (sixNodeActualFactorNormalIncrement hlam hw hsum hfixed hcoprime)
      (sixNodeExplicitFactorCoordinates lam w) := by
  have hreturn := contDiffAt_sixNodeActualFactorCoordinateReturn
    hlam hw hsum hfixed hcoprime
  exact hreturn.snd.snd.sub contDiffAt_id.snd.snd

/-- Near the base, the preceding definition is the difference of
the explicit affine normals at the returned and reconstructed actual
weights. -/
theorem eventually_sixNodeActualFactorNormalIncrement_eq_actual
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    ∀ᶠ x in nhds (sixNodeExplicitFactorCoordinates lam w),
      sixNodeActualFactorNormalIncrement hlam hw hsum hfixed hcoprime x =
        sixNodeExplicitFactorNormalCoefficients lam
            (threeStepWeightReturn lam
              (sixNodeActualCoordinateWeight
                hlam hw hsum hfixed hcoprime x)) -
          sixNodeExplicitFactorNormalCoefficients lam
            (sixNodeActualCoordinateWeight
              hlam hw hsum hfixed hcoprime x) := by
  filter_upwards
    [eventually_sixNodeExplicitFactorCoordinates_actualCoordinateWeight
      hlam hw hsum hfixed hcoprime] with x hx
  have hxU := congrArg
    (fun c : SixNodeFactorCoordinateSpace ↦ c.2.2) hx
  change
    (sixNodeActualFactorCoordinateReturn
        hlam hw hsum hfixed hcoprime x).2.2 - x.2.2 = _
  rw [sixNodeActualFactorCoordinateReturn_normal, ← hxU]
  rfl

/-- Reconstruct an affine polynomial from its two free coefficients. -/
def sixNodeAffinePolynomialOfCoefficients
    (u : Fin 2 → ℝ) : Polynomial ℝ :=
  Polynomial.C (u 1) * Polynomial.X + Polynomial.C (u 0)

@[simp]
theorem sixNodeAffinePolynomialOfCoefficients_eval
    (u : Fin 2 → ℝ) (t : ℝ) :
    (sixNodeAffinePolynomialOfCoefficients u).eval t = u 1 * t + u 0 := by
  simp [sixNodeAffinePolynomialOfCoefficients]

/-- Embed an affine normal polynomial as a pure `U` coordinate direction. -/
def sixNodePureNormalCoordinateDirection
    (U : Polynomial ℝ) : SixNodeFactorCoordinateSpace :=
  (0, 0, fun j ↦ U.coeff (j : ℕ))

/-- The actual quadratic affine-normal response: one half of the Hessian of
the exact local-coordinate normal increment, restricted to pure normal
directions. -/
noncomputable def sixNodeActualRootCurvatureB
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (U V : Polynomial ℝ) : Polynomial ℝ :=
  sixNodeAffinePolynomialOfCoefficients
    ((2 : ℝ)⁻¹ •
      fderiv ℝ
        (fderiv ℝ
          (sixNodeActualFactorNormalIncrement
            hlam hw hsum hfixed hcoprime))
        (sixNodeExplicitFactorCoordinates lam w)
        (sixNodePureNormalCoordinateDirection U)
        (sixNodePureNormalCoordinateDirection V))

/-- Point evaluation of the actual curvature polynomial, expanded into the
two affine coefficient components of the half Hessian. -/
theorem sixNodeActualRootCurvatureB_eval
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (U V : Polynomial ℝ) (t : ℝ) :
    (sixNodeActualRootCurvatureB
        hlam hw hsum hfixed hcoprime U V).eval t =
      (2 : ℝ)⁻¹ *
        ((fderiv ℝ
            (fderiv ℝ
              (sixNodeActualFactorNormalIncrement
                hlam hw hsum hfixed hcoprime))
            (sixNodeExplicitFactorCoordinates lam w)
            (sixNodePureNormalCoordinateDirection U)
            (sixNodePureNormalCoordinateDirection V)) 1 * t +
          (fderiv ℝ
            (fderiv ℝ
              (sixNodeActualFactorNormalIncrement
                hlam hw hsum hfixed hcoprime))
            (sixNodeExplicitFactorCoordinates lam w)
            (sixNodePureNormalCoordinateDirection U)
            (sixNodePureNormalCoordinateDirection V)) 0) := by
  simp [sixNodeActualRootCurvatureB]
  ring

/-- Symmetry of the actual curvature response follows from symmetry of the
second Fréchet derivative. -/
theorem sixNodeActualRootCurvatureB_symm
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (U V : Polynomial ℝ) :
    sixNodeActualRootCurvatureB hlam hw hsum hfixed hcoprime U V =
      sixNodeActualRootCurvatureB hlam hw hsum hfixed hcoprime V U := by
  have h3 : ContDiffAt ℝ 3
      (sixNodeActualFactorNormalIncrement
        hlam hw hsum hfixed hcoprime)
      (sixNodeExplicitFactorCoordinates lam w) :=
    (contDiffAt_sixNodeActualFactorNormalIncrement
      hlam hw hsum hfixed hcoprime).of_le (by norm_num)
  have hsymm := h3.isSymmSndFDerivAt (by norm_num)
    (sixNodePureNormalCoordinateDirection U)
    (sixNodePureNormalCoordinateDirection V)
  unfold sixNodeActualRootCurvatureB
  rw [hsymm]

/-- The actual normal increment has the standard cubic Taylor remainder;
in particular the preceding `sixNodeActualRootCurvatureB` is its quadratic Taylor coefficient. -/
theorem sixNodeActualFactorNormalIncrement_cubic_remainder
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    let F := sixNodeActualFactorNormalIncrement
      hlam hw hsum hfixed hcoprime
    let a := sixNodeExplicitFactorCoordinates lam w
    (fun x ↦ F x - F a - fderiv ℝ F a (x - a) -
      (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ F) a (x - a) (x - a))
        =O[nhds a] (fun x ↦ ‖x - a‖ ^ 3) := by
  dsimp only
  have h3 : ContDiffAt ℝ 3
      (sixNodeActualFactorNormalIncrement
        hlam hw hsum hfixed hcoprime)
      (sixNodeExplicitFactorCoordinates lam w) :=
    (contDiffAt_sixNodeActualFactorNormalIncrement
      hlam hw hsum hfixed hcoprime).of_le (by norm_num)
  exact ProofProject.ContDiffAt.cubic_remainder_fderiv_isBigO h3

/-- The remaining curvature predicate is exactly the pair of pure-normal
half-Hessian evaluations of the actual two-block return.  This statement
contains no separately postulated curvature tensor. -/
theorem hasSixNodeActualRootCurvatureEvaluations_actual_iff
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {P Q D : Polynomial ℝ} {C rho sigma : ℝ} :
    HasSixNodeActualRootCurvatureEvaluations
        (sixNodeActualRootCurvatureB hlam hw hsum hfixed hcoprime)
        P Q D C rho sigma ↔
      (2 : ℝ)⁻¹ *
          ((fderiv ℝ
              (fderiv ℝ
                (sixNodeActualFactorNormalIncrement
                  hlam hw hsum hfixed hcoprime))
              (sixNodeExplicitFactorCoordinates lam w)
              (sixNodePureNormalCoordinateDirection
                (Polynomial.X - Polynomial.C rho))
              (sixNodePureNormalCoordinateDirection
                (Polynomial.X - Polynomial.C rho))) 1 * rho +
            (fderiv ℝ
              (fderiv ℝ
                (sixNodeActualFactorNormalIncrement
                  hlam hw hsum hfixed hcoprime))
              (sixNodeExplicitFactorCoordinates lam w)
              (sixNodePureNormalCoordinateDirection
                (Polynomial.X - Polynomial.C rho))
              (sixNodePureNormalCoordinateDirection
                (Polynomial.X - Polynomial.C rho))) 0) =
            sixNodeFirstRootCurvature P Q D C rho sigma ∧
        (2 : ℝ)⁻¹ *
          ((fderiv ℝ
              (fderiv ℝ
                (sixNodeActualFactorNormalIncrement
                  hlam hw hsum hfixed hcoprime))
              (sixNodeExplicitFactorCoordinates lam w)
              (sixNodePureNormalCoordinateDirection
                (Polynomial.X - Polynomial.C sigma))
              (sixNodePureNormalCoordinateDirection
                (Polynomial.X - Polynomial.C sigma))) 1 * sigma +
            (fderiv ℝ
              (fderiv ℝ
                (sixNodeActualFactorNormalIncrement
                  hlam hw hsum hfixed hcoprime))
              (sixNodeExplicitFactorCoordinates lam w)
              (sixNodePureNormalCoordinateDirection
                (Polynomial.X - Polynomial.C sigma))
              (sixNodePureNormalCoordinateDirection
                (Polynomial.X - Polynomial.C sigma))) 0) =
            sixNodeSecondRootCurvature P Q D C rho sigma := by
  unfold HasSixNodeActualRootCurvatureEvaluations
  rw [sixNodeActualRootCurvatureB_eval,
    sixNodeActualRootCurvatureB_eval]

end

end ProofProject
