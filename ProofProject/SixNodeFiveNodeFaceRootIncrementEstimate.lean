module

public import ProofProject.SixNodeFiveNodeFaceRecoveredQuadratic
public import ProofProject.FiveNodeSignBounds

@[expose] public section


/-!
# Endpoint-safe five-node face root increment

On a deleted six-node face the remaining moving root is the canonical
five-node pivot.  The usual identity

`U(theta) = H₁ * delta / D₅(theta)`

looks singular when the pivot tends to one of the retained nodes.  The
five-node recovery identity cancels that apparent singularity exactly.
Combining the cancellation with the sharp returned-pivot estimate gives a
pointwise exact normal factorization whose coefficient stays close to a
displayed endpoint-regular expression.  No radicality or analytic colon
statement is used.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-! ## Exact labelled-root recognition on a deleted face -/

/-- Deleting a zero six-node coordinate commutes with the complete two-step
weight return.  The one-step deletion identities were available;
this is their pointwise composition. -/
theorem threeStepWeightReturn_sixNode_face
    {lam w : Fin 6 → ℝ} {alpha : Fin 6} (hzero : w alpha = 0)
    (i : Fin 5) :
    threeStepWeightReturn lam w (alpha.succAbove i) =
      threeStepWeightReturn (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w) i := by
  let mu := sixNodeFaceSpectrum alpha lam
  let wf := sixNodeFaceRestriction alpha w
  have hzeroMap : threeStepWeightMap lam w alpha = 0 :=
    threeStepWeightMap_sixNode_deleted hzero
  have hfaceMap :
      sixNodeFaceRestriction alpha (threeStepWeightMap lam w) =
        threeStepWeightMap mu wf := by
    funext j
    exact threeStepWeightMap_sixNode_face hzero j
  unfold threeStepWeightReturn
  rw [threeStepWeightMap_sixNode_face hzeroMap]
  rw [hfaceMap]

/-- The deleted coordinate remains zero after the complete two-step return. -/
theorem threeStepWeightReturn_sixNode_deleted
    {lam w : Fin 6 → ℝ} {alpha : Fin 6} (hzero : w alpha = 0) :
    threeStepWeightReturn lam w alpha = 0 := by
  exact threeStepWeightMap_sixNode_deleted
    (threeStepWeightMap_sixNode_deleted hzero)

/-- On a positive deleted face, if the five-node pivot lies below the
deleted node, the six-node quadratic-formula lower root is exactly
that pivot. -/
theorem sixNodeLowerRootOfExplicitRecoveredQuadratic_eq_face_pivot
    {lam w : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {alpha : Fin 6} (hzero : w alpha = 0)
    (hw : ∀ i : Fin 5, 0 < sixNodeFaceRestriction alpha w i)
    (horder : fiveNodePivot (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w) < lam alpha) :
    sixNodeLowerRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam w) =
      fiveNodePivot (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w) := by
  let mu := sixNodeFaceSpectrum alpha lam
  let wf := sixNodeFaceRestriction alpha w
  let theta := fiveNodePivot mu wf
  have hmu : Function.Injective mu :=
    sixNodeFaceSpectrum_injective hlam alpha
  have hK :=
    sixNodeExplicitRecoveredQuadratic_eq_face_recoveryPivot_mul
      hlam hzero hw
  have hk0 := congrArg (fun K : ℝ[X] ↦ K.coeff 0) hK
  have hk1 := congrArg (fun K : ℝ[X] ↦ K.coeff 1) hK
  apply sixNodeLowerRootOfCoefficients_eq
  · simpa [sixNodeExplicitRecoveredQuadraticCoefficients, mu, wf, theta,
      fiveNodeCurrentRecoveryPivot_eq_pivot hmu hw] using hk0
  · simpa [sixNodeExplicitRecoveredQuadraticCoefficients, mu, wf, theta,
      fiveNodeCurrentRecoveryPivot_eq_pivot hmu hw] using hk1
  · exact horder

/-- On a positive deleted face, if the deleted node lies below the
five-node pivot, the six-node quadratic-formula upper root is
exactly that pivot. This is the reflected labelled-root recognition needed
at the lower horizontal face in the exceptional-face estimates. -/
theorem sixNodeUpperRootOfExplicitRecoveredQuadratic_eq_face_pivot
    {lam w : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {alpha : Fin 6} (hzero : w alpha = 0)
    (hw : ∀ i : Fin 5, 0 < sixNodeFaceRestriction alpha w i)
    (horder : lam alpha < fiveNodePivot (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w)) :
    sixNodeUpperRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam w) =
      fiveNodePivot (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w) := by
  let mu := sixNodeFaceSpectrum alpha lam
  let wf := sixNodeFaceRestriction alpha w
  let theta := fiveNodePivot mu wf
  have hmu : Function.Injective mu :=
    sixNodeFaceSpectrum_injective hlam alpha
  have hK :=
    sixNodeExplicitRecoveredQuadratic_eq_face_recoveryPivot_mul
      hlam hzero hw
  have hk0 := congrArg (fun K : ℝ[X] ↦ K.coeff 0) hK
  have hk1 := congrArg (fun K : ℝ[X] ↦ K.coeff 1) hK
  apply sixNodeUpperRootOfCoefficients_eq
    (rho := lam alpha) (sigma := theta)
  · simpa [sixNodeExplicitRecoveredQuadraticCoefficients, mu, wf, theta,
      fiveNodeCurrentRecoveryPivot_eq_pivot hmu hw, mul_comm] using hk0
  · simpa [sixNodeExplicitRecoveredQuadraticCoefficients, mu, wf, theta,
      fiveNodeCurrentRecoveryPivot_eq_pivot hmu hw, add_comm] using hk1
  · exact horder
open scoped BigOperators

set_option maxHeartbeats 5000000

/-! ## An explicit returned-pivot multiplier -/

/-- The exact scalar multiplying the first five-node pivot displacement in
the complete two-step return.  The formula is the denominator-cleared
version of the returned-pivot quotient, so it remains meaningful when the
displacement itself is zero. -/
def fiveNodeReturnedPivotLinearFactor
    (lam w : Fin 5 → ℝ) : ℝ :=
  let theta := fiveNodePivot lam w
  let delta := fiveNodePivotDisplacement lam w
  2 -
    (∑ i : Fin 5, fiveNodeDualWeight lam w i *
        (delta / (lam i - theta)) /
          (1 - delta / (lam i - theta)) ^ 2) /
      fiveNodeReturnedPivotDenominator lam w

/-- On the half-gap tube the returned-pivot denominator is strictly
positive.  This is the only nonvanishing input needed to turn the cleared
numerator identity into an exact scalar factorization. -/
theorem fiveNodeReturnedPivotDenominator_pos_of_relative_le_half
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i)
    (hgap : ∀ i, lam i - fiveNodePivot lam w ≠ 0)
    (hsmall : ∀ i,
      |fiveNodePivotDisplacement lam w /
        (lam i - fiveNodePivot lam w)| ≤ 1 / 2) :
    0 < fiveNodeReturnedPivotDenominator lam w := by
  let theta := fiveNodePivot lam w
  let delta := fiveNodePivotDisplacement lam w
  have hdual (i : Fin 5) : 0 < fiveNodeDualWeight lam w i := by
    exact div_pos
      (sq_pos_of_ne_zero (fiveNode_nodalWeight_ne_zero hlam i)) (hw i)
  have hxd (i : Fin 5) : lam i - theta - delta ≠ 0 := by
    have hx : lam i - theta ≠ 0 := by
      simpa [theta] using hgap i
    intro hzero
    have hratio : delta / (lam i - theta) = 1 := by
      apply (div_eq_one_iff_eq hx).2
      linarith
    have hhalf : |delta / (lam i - theta)| ≤ 1 / 2 := by
      simpa [delta, theta] using hsmall i
    rw [hratio] at hhalf
    norm_num at hhalf
  have hterm (i : Fin 5) :
      0 < fiveNodeDualWeight lam w i * (lam i - theta) ^ 2 /
        (lam i - theta - delta) ^ 2 := by
    exact div_pos
      (mul_pos (hdual i) (sq_pos_of_ne_zero (by
        simpa [theta] using hgap i)))
      (sq_pos_of_ne_zero (hxd i))
  change 0 < ∑ i : Fin 5,
    fiveNodeDualWeight lam w i * (lam i - theta) ^ 2 /
      (lam i - theta - delta) ^ 2
  exact (hterm 0).trans_le
    (Finset.single_le_sum (fun i _ ↦ (hterm i).le)
      (Finset.mem_univ 0))

/-- Exact denominator-cleared factorization of the returned-pivot quotient.
Unlike division by the displacement, this formula also covers a fixed
five-node state. -/
theorem fiveNode_returnedPivotQuotient_eq_displacement_mul_linearFactor
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i)
    (hgap : ∀ i, lam i - fiveNodePivot lam w ≠ 0)
    (hsmall : ∀ i,
      |fiveNodePivotDisplacement lam w /
        (lam i - fiveNodePivot lam w)| ≤ 1 / 2) :
    fiveNodeReturnedPivotNumerator lam w /
        fiveNodeReturnedPivotDenominator lam w =
      fiveNodePivotDisplacement lam w *
        fiveNodeReturnedPivotLinearFactor lam w := by
  have hden := fiveNodeReturnedPivotDenominator_pos_of_relative_le_half
    hlam hw hgap hsmall
  have hnum := fiveNode_returnedPivot_error_numerator
    hlam hw hgap hsmall
  let correction : ℝ :=
    ∑ i : Fin 5, fiveNodeDualWeight lam w i *
      (fiveNodePivotDisplacement lam w /
        (lam i - fiveNodePivot lam w)) /
        (1 - fiveNodePivotDisplacement lam w /
          (lam i - fiveNodePivot lam w)) ^ 2
  have hnum' : fiveNodeReturnedPivotNumerator lam w =
      2 * fiveNodePivotDisplacement lam w *
          fiveNodeReturnedPivotDenominator lam w -
        fiveNodePivotDisplacement lam w * correction := by
    change fiveNodeReturnedPivotNumerator lam w -
        2 * fiveNodePivotDisplacement lam w *
            fiveNodeReturnedPivotDenominator lam w =
      -fiveNodePivotDisplacement lam w * correction at hnum
    linarith
  change fiveNodeReturnedPivotNumerator lam w /
      fiveNodeReturnedPivotDenominator lam w =
    fiveNodePivotDisplacement lam w * (2 - correction /
      fiveNodeReturnedPivotDenominator lam w)
  rw [hnum']
  field_simp [hden.ne']

/-- Actual-return form of the same exact scalar factorization. -/
theorem fiveNode_returnedPivotIncrement_eq_displacement_mul_linearFactor
    {lam w wplus : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) (hwplus : ∀ i, 0 < wplus i)
    (hgap : ∀ i, lam i - fiveNodePivot lam w ≠ 0)
    (hB : fiveNodeMomentCurvature lam w (fiveNodePivot lam w) ≠ 0)
    (hreturn : ∀ i, wplus i = w i *
      (1 - fiveNodePivotDisplacement lam w /
        (lam i - fiveNodePivot lam w)) ^ 2 /
      fiveNodeReturnNormalization lam w)
    (hsmall : ∀ i,
      |fiveNodePivotDisplacement lam w /
        (lam i - fiveNodePivot lam w)| ≤ 1 / 2) :
    fiveNodePivot lam wplus - fiveNodePivot lam w =
      fiveNodePivotDisplacement lam w *
        fiveNodeReturnedPivotLinearFactor lam w := by
  rw [fiveNode_returnedPivot_of_weight_formula
    hlam hw hwplus hgap hB hreturn]
  exact fiveNode_returnedPivotQuotient_eq_displacement_mul_linearFactor
    hlam hw hgap hsmall

/-- The ratio of the five-node nodal polynomial at the recovery pivot to one
positive nodal weight has an endpoint-regular expression.  The quotient
polynomial on the right remains meaningful when the pivot reaches that node.
-/
theorem fiveNode_nodal_eval_div_weight_eq_regularized_at
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (hw : ∀ i, 0 < w i) (r : Fin 5) :
    let theta := fiveNodePivot mu w
    let P := threeStepWeightPolynomial mu w
    let H := threeStepWeightEnergy mu w
    let D := Lagrange.nodal Finset.univ mu
    let Dr := D /ₘ (X - C (mu r))
    D.eval theta / w r =
      -(P.eval (mu r) * Dr.eval theta) /
        (H * fiveNodeNodalWeight mu r) := by
  dsimp only
  let theta := fiveNodePivot mu w
  let P := threeStepWeightPolynomial mu w
  let H := threeStepWeightEnergy mu w
  let D := Lagrange.nodal Finset.univ mu
  let Dr := D /ₘ (X - C (mu r))
  have hdet : (finiteMomentGram 3 mu w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hw
  have hH : 0 < H := by
    simpa [H] using fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have horth : ∀ j : Fin 3,
      ∑ i : Fin 5, w i * generalMonicEval 3
          (generalMonicCoefficients 3 mu w) (mu i) * mu i ^ (j : ℕ) = 0 :=
    generalMonicCoefficients_orthogonal 3 mu w hdet
  have hrecovery :
      w r * P.eval (mu r) =
        H * fiveNodeNodalWeight mu r * (mu r - theta) := by
    simpa [P, H, theta, threeStepWeightEval,
      threeStepWeightEnergy, cubicMonicEnergy, generalMonicEnergy] using
      fiveNode_cubic_recovery_pivot hmu hw horth (by
        simpa [H, threeStepWeightEnergy, cubicMonicEnergy,
          generalMonicEnergy] using hH) r
  have hroot : D.eval (mu r) = 0 := by
    exact Lagrange.eval_nodal_at_node (Finset.mem_univ r)
  have hfactor : (X - C (mu r)) * Dr = D := by
    exact Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hroot
  have hDeval : D.eval theta = (theta - mu r) * Dr.eval theta := by
    have h := congrArg (fun R : ℝ[X] ↦ R.eval theta) hfactor
    simpa [mul_comm] using h.symm
  have hwr : w r ≠ 0 := (hw r).ne'
  have hc : fiveNodeNodalWeight mu r ≠ 0 :=
    fiveNode_nodalWeight_ne_zero hmu r
  have hratio : (theta - mu r) / w r =
      -P.eval (mu r) / (H * fiveNodeNodalWeight mu r) := by
    field_simp [hwr, hH.ne', hc]
    linarith [hrecovery]
  rw [hDeval]
  calc
    (theta - mu r) * Dr.eval theta / w r =
        ((theta - mu r) / w r) * Dr.eval theta := by ring
    _ = (-P.eval (mu r) / (H * fiveNodeNodalWeight mu r)) *
        Dr.eval theta := by rw [hratio]
    _ = -(P.eval (mu r) * Dr.eval theta) /
        (H * fiveNodeNodalWeight mu r) := by ring

/-- On a deleted six-node face, the actual returned pivot increment is the
incoming factor normal times a *specified* endpoint-regular coefficient.

THIS identity uses the exact
denominator-cleared returned-pivot multiplier. In particular it remains an
identity when the pivot displacement, and hence the incoming normal, is
zero; no division by either quantity occurs in the displayed coefficient. -/
theorem sixNode_face_returnedPivotIncrement_eq_explicitNormalCoefficient
    {lam w : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {alpha : Fin 6} (hzero : w alpha = 0)
    (hw : ∀ i : Fin 5, 0 < sixNodeFaceRestriction alpha w i)
    (hsum : ∑ i : Fin 5, sixNodeFaceRestriction alpha w i = 1)
    (heval : ∀ i : Fin 5,
      threeStepWeightEval (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w)
        (sixNodeFaceSpectrum alpha lam i) ≠ 0)
    (hevalMap : ∀ i : Fin 5,
      threeStepWeightEval (sixNodeFaceSpectrum alpha lam)
        (threeStepWeightMap (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha w))
        (sixNodeFaceSpectrum alpha lam i) ≠ 0)
    (hthetaAlpha : fiveNodePivot (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w) ≠ lam alpha)
    (r : Fin 5)
    (hsmall : ∀ i : Fin 5,
      |fiveNodePivotDisplacement (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha w) /
        (sixNodeFaceSpectrum alpha lam i -
          fiveNodePivot (sixNodeFaceSpectrum alpha lam)
            (sixNodeFaceRestriction alpha w))| ≤ 1 / 2) :
    let mu := sixNodeFaceSpectrum alpha lam
    let wf := sixNodeFaceRestriction alpha w
    let v := threeStepWeightMap mu wf
    let wReturn := threeStepWeightReturn mu wf
    let theta := fiveNodePivot mu wf
    let thetaReturn := fiveNodePivot mu wReturn
    let P := threeStepWeightPolynomial mu wf
    let H₀ := threeStepWeightEnergy mu wf
    let H₁ := threeStepWeightEnergy mu v
    let D := Lagrange.nodal Finset.univ mu
    let Dr := D /ₘ (X - C (mu r))
    let z := (sixNodeExplicitFactorNormal lam w).eval theta
    thetaReturn - theta =
      wf r *
        (-(P.eval (mu r) * Dr.eval theta) /
            (H₀ * fiveNodeNodalWeight mu r * H₁) *
          fiveNodeReturnedPivotLinearFactor mu wf) * z := by
  dsimp only
  let mu := sixNodeFaceSpectrum alpha lam
  let wf := sixNodeFaceRestriction alpha w
  let v := threeStepWeightMap mu wf
  let wReturn := threeStepWeightReturn mu wf
  let theta := fiveNodePivot mu wf
  let thetaReturn := fiveNodePivot mu wReturn
  let P := threeStepWeightPolynomial mu wf
  let H₀ := threeStepWeightEnergy mu wf
  let H₁ := threeStepWeightEnergy mu v
  let D := Lagrange.nodal Finset.univ mu
  let Dr := D /ₘ (X - C (mu r))
  let z := (sixNodeExplicitFactorNormal lam w).eval theta
  let delta := fiveNodePivotDisplacement mu wf
  have hmu : Function.Injective mu :=
    sixNodeFaceSpectrum_injective hlam alpha
  have hwf : ∀ i, 0 < wf i := by
    intro i
    exact hw i
  have hwfr : wf r ≠ 0 := (hwf r).ne'
  have hH₀ : 0 < H₀ := by
    simpa [H₀] using fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have hv : ∀ i, 0 < v i := by
    intro i
    exact threeStepWeightMap_pos (hw i) (heval i) hH₀
  have hH₁ : 0 < H₁ := by
    simpa [H₁, v] using fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hwReturn : ∀ i, 0 < wReturn i := by
    intro i
    change 0 < threeStepWeightMap mu v i
    exact threeStepWeightMap_pos (hv i) (hevalMap i) hH₁
  have hgap : ∀ i, mu i - theta ≠ 0 := by
    intro i hzeroTheta
    have hprofile := fiveNode_threeStepWeightMap_reciprocal_profile hmu hw i
    change v i = _ at hprofile
    rw [hzeroTheta] at hprofile
    norm_num at hprofile
    exact (hv i).ne' hprofile
  have hB : fiveNodeMomentCurvature mu wf theta ≠ 0 := by
    have hterm (i : Fin 5) :
        0 < wf i / (mu i - theta) ^ 2 :=
      div_pos (hw i) (sq_pos_of_ne_zero (hgap i))
    apply ne_of_gt
    exact (hterm 0).trans_le
      (Finset.single_le_sum (fun i _ ↦ (hterm i).le) (Finset.mem_univ 0))
  have hreturnProfile : ∀ i, wReturn i = wf i *
      (1 - delta / (mu i - theta)) ^ 2 /
        fiveNodeReturnNormalization mu wf := by
    intro i
    simpa only [wReturn, delta, theta, wf] using
      fiveNode_threeStepWeightReturn_profile hmu hw hsum heval i
  have hreturned : thetaReturn - theta =
      delta * fiveNodeReturnedPivotLinearFactor mu wf := by
    simpa only [thetaReturn, theta, wReturn, delta] using
      fiveNode_returnedPivotIncrement_eq_displacement_mul_linearFactor
        hmu hw hwReturn hgap hB hreturnProfile hsmall
  have hDne : D.eval theta ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro i _
    exact (sub_ne_zero.mp (hgap i)).symm
  have hz : z = H₁ * delta / D.eval theta := by
    simpa [mu, wf, v, theta, H₁, D, z, delta] using
      sixNodeExplicitFactorNormal_face_eval_pivot_eq
        hlam hzero hw heval hthetaAlpha
  have hratio : D.eval theta / wf r =
      -(P.eval (mu r) * Dr.eval theta) /
        (H₀ * fiveNodeNodalWeight mu r) := by
    simpa [mu, wf, theta, P, H₀, D, Dr] using
      fiveNode_nodal_eval_div_weight_eq_regularized_at hmu hw r
  have hcoefficient :
      -(P.eval (mu r) * Dr.eval theta) /
          (H₀ * fiveNodeNodalWeight mu r * H₁) =
        (D.eval theta / wf r) / H₁ := by
    calc
      -(P.eval (mu r) * Dr.eval theta) /
          (H₀ * fiveNodeNodalWeight mu r * H₁) =
          (-(P.eval (mu r) * Dr.eval theta) /
            (H₀ * fiveNodeNodalWeight mu r)) / H₁ := by ring
      _ = (D.eval theta / wf r) / H₁ := by rw [hratio]
  change thetaReturn - theta =
    wf r *
      (-(P.eval (mu r) * Dr.eval theta) /
          (H₀ * fiveNodeNodalWeight mu r * H₁) *
        fiveNodeReturnedPivotLinearFactor mu wf) * z
  rw [hreturned, hz, hcoefficient]
  field_simp [hwfr, hH₁.ne', hDne]

/-- On an arbitrary deleted face, the exact two-block moving-pivot increment
is the incoming six-node factor normal times a pointwise coefficient.  That
coefficient is uniformly close (under the standard relative-displacement
hypothesis) to a displayed expression with no division by the endpoint
weight or by the pivot-node gap.

This is the concrete horizontal-face replacement for the abstract colon
division: the equality is exact, while the only estimate is the proved sharp five-node returned-pivot estimate.
-/
theorem exists_sixNode_face_returnedPivotIncrement_normalCoefficient
    {lam w : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {alpha : Fin 6} (hzero : w alpha = 0)
    (hw : ∀ i : Fin 5, 0 < sixNodeFaceRestriction alpha w i)
    (hsum : ∑ i : Fin 5, sixNodeFaceRestriction alpha w i = 1)
    (heval : ∀ i : Fin 5,
      threeStepWeightEval (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w)
        (sixNodeFaceSpectrum alpha lam i) ≠ 0)
    (hevalMap : ∀ i : Fin 5,
      threeStepWeightEval (sixNodeFaceSpectrum alpha lam)
        (threeStepWeightMap (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha w))
        (sixNodeFaceSpectrum alpha lam i) ≠ 0)
    (hthetaAlpha : fiveNodePivot (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w) ≠ lam alpha)
    (r : Fin 5) {eps : ℝ} (heps : eps ≤ 1 / 2)
    (hsmall : ∀ i : Fin 5,
      |fiveNodePivotDisplacement (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha w) /
        (sixNodeFaceSpectrum alpha lam i -
          fiveNodePivot (sixNodeFaceSpectrum alpha lam)
            (sixNodeFaceRestriction alpha w))| ≤ eps) :
    let mu := sixNodeFaceSpectrum alpha lam
    let wf := sixNodeFaceRestriction alpha w
    let v := threeStepWeightMap mu wf
    let wReturn := threeStepWeightReturn mu wf
    let theta := fiveNodePivot mu wf
    let thetaReturn := fiveNodePivot mu wReturn
    let P := threeStepWeightPolynomial mu wf
    let H₀ := threeStepWeightEnergy mu wf
    let H₁ := threeStepWeightEnergy mu v
    let D := Lagrange.nodal Finset.univ mu
    let Dr := D /ₘ (X - C (mu r))
    let z := (sixNodeExplicitFactorNormal lam w).eval theta
    let principal :=
      -(2 * P.eval (mu r) * Dr.eval theta) /
        (H₀ * fiveNodeNodalWeight mu r * H₁)
    ∃ coefficient : ℝ,
      thetaReturn - theta = wf r * coefficient * z ∧
      |coefficient - principal| ≤ eps / 2 * |principal| := by
  dsimp only
  let mu := sixNodeFaceSpectrum alpha lam
  let wf := sixNodeFaceRestriction alpha w
  let v := threeStepWeightMap mu wf
  let wReturn := threeStepWeightReturn mu wf
  let theta := fiveNodePivot mu wf
  let thetaReturn := fiveNodePivot mu wReturn
  let P := threeStepWeightPolynomial mu wf
  let H₀ := threeStepWeightEnergy mu wf
  let H₁ := threeStepWeightEnergy mu v
  let D := Lagrange.nodal Finset.univ mu
  let Dr := D /ₘ (X - C (mu r))
  let z := (sixNodeExplicitFactorNormal lam w).eval theta
  let principal :=
    -(2 * P.eval (mu r) * Dr.eval theta) /
      (H₀ * fiveNodeNodalWeight mu r * H₁)
  let delta := fiveNodePivotDisplacement mu wf
  have hmu : Function.Injective mu :=
    sixNodeFaceSpectrum_injective hlam alpha
  have hwf : ∀ i, 0 < wf i := by
    intro i
    exact hw i
  have hwfr : wf r ≠ 0 := (hwf r).ne'
  have hH₀ : 0 < H₀ := by
    simpa [H₀] using fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have hv : ∀ i, 0 < v i := by
    intro i
    exact threeStepWeightMap_pos (hw i) (heval i) hH₀
  have hH₁ : 0 < H₁ := by
    simpa [H₁, v] using fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hwReturn : ∀ i, 0 < wReturn i := by
    intro i
    change 0 < threeStepWeightMap mu v i
    exact threeStepWeightMap_pos (hv i) (hevalMap i) hH₁
  have hgap : ∀ i, mu i - theta ≠ 0 := by
    intro i hzeroTheta
    have hprofile := fiveNode_threeStepWeightMap_reciprocal_profile hmu hw i
    change v i = _ at hprofile
    rw [hzeroTheta] at hprofile
    norm_num at hprofile
    exact (hv i).ne' hprofile
  have hB : fiveNodeMomentCurvature mu wf theta ≠ 0 := by
    have hterm (i : Fin 5) :
        0 < wf i / (mu i - theta) ^ 2 :=
      div_pos (hw i) (sq_pos_of_ne_zero (hgap i))
    apply ne_of_gt
    exact (hterm 0).trans_le
      (Finset.single_le_sum (fun i _ ↦ (hterm i).le) (Finset.mem_univ 0))
  have hreturnProfile : ∀ i, wReturn i = wf i *
      (1 - delta / (mu i - theta)) ^ 2 /
        fiveNodeReturnNormalization mu wf := by
    intro i
    simpa only [wReturn, delta, theta, wf] using
      fiveNode_threeStepWeightReturn_profile hmu hw hsum heval i
  have hreturned :
      |(thetaReturn - theta) - 2 * delta| ≤ eps * |delta| := by
    simpa [thetaReturn, theta, delta, wReturn] using
      fiveNode_abs_returnedPivotIncrement_sub_two_displacement_le
        hmu hw hwReturn hgap hB hreturnProfile heps hsmall
  have hDne : D.eval theta ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro i _
    exact (sub_ne_zero.mp (hgap i)).symm
  have hz : z = H₁ * delta / D.eval theta := by
    simpa [mu, wf, v, theta, H₁, D, z, delta] using
      sixNodeExplicitFactorNormal_face_eval_pivot_eq
        hlam hzero hw heval hthetaAlpha
  have hratio : D.eval theta / wf r =
      -(P.eval (mu r) * Dr.eval theta) /
        (H₀ * fiveNodeNodalWeight mu r) := by
    simpa [mu, wf, theta, P, H₀, D, Dr] using
      fiveNode_nodal_eval_div_weight_eq_regularized_at hmu hw r
  have hprincipalFormula : principal =
      2 * (D.eval theta / wf r) / H₁ := by
    calc
      principal =
          2 * (-(P.eval (mu r) * Dr.eval theta) /
            (H₀ * fiveNodeNodalWeight mu r)) / H₁ := by
              dsimp [principal]
              ring
      _ = 2 * (D.eval theta / wf r) / H₁ := by rw [← hratio]
  have hprincipal : wf r * principal * z = 2 * delta := by
    rw [hprincipalFormula, hz]
    field_simp [hwfr, hH₁.ne', hDne]
  have heps0 : 0 ≤ eps := by
    exact (abs_nonneg
      (delta / (mu 0 - theta))).trans (hsmall 0)
  change ∃ coefficient : ℝ,
      thetaReturn - theta = wf r * coefficient * z ∧
      |coefficient - principal| ≤ eps / 2 * |principal|
  by_cases hz0 : z = 0
  · refine ⟨principal, ?_, ?_⟩
    · have hdelta : delta = 0 := by
        rw [hz0, mul_zero] at hprincipal
        linarith
      have ht : thetaReturn - theta = 0 := by
        rw [hdelta, mul_zero] at hreturned
        exact abs_eq_zero.mp
          (le_antisymm (by simpa using hreturned)
            (abs_nonneg (thetaReturn - theta)))
      rw [ht, hz0]
      ring
    · have hepsHalf : 0 ≤ eps / 2 :=
        div_nonneg heps0 (show (0 : ℝ) ≤ 2 by norm_num)
      simpa using mul_nonneg hepsHalf (abs_nonneg principal)
  · let coefficient := (thetaReturn - theta) / (wf r * z)
    refine ⟨coefficient, ?_, ?_⟩
    · dsimp [coefficient]
      field_simp [hwfr, hz0]
    · have hden : 0 < wf r * |z| := mul_pos (hwf r) (abs_pos.mpr hz0)
      have heq :
          |coefficient - principal| =
            |(thetaReturn - theta) - 2 * delta| / (wf r * |z|) := by
        have hfrac : coefficient - principal =
            ((thetaReturn - theta) - wf r * principal * z) /
              (wf r * z) := by
          dsimp [coefficient]
          field_simp [hwfr, hz0]
        rw [hfrac, hprincipal, abs_div, abs_mul,
          abs_of_pos (hwf r)]
      rw [heq]
      apply (div_le_iff₀ hden).2
      have habsPrincipal : wf r * |principal| * |z| = 2 * |delta| := by
        have habs := congrArg abs hprincipal
        have htwo : |(2 : ℝ)| = 2 := abs_of_nonneg (by norm_num)
        simpa only [abs_mul, abs_of_pos (hwf r), htwo] using habs
      calc
        |(thetaReturn - theta) - 2 * delta| ≤ eps * |delta| := hreturned
        _ = eps / 2 * (wf r * |principal| * |z|) := by
          rw [habsPrincipal]
          ring
        _ = (eps / 2 * |principal|) * (wf r * |z|) := by ring

/-- Labelled-root form of
`exists_sixNode_face_returnedPivotIncrement_normalCoefficient`.  The two
order assumptions merely say that the retained five-node pivot is the lower
root before and after the return; they are exactly the branch information
available in the lower signed-endpoint chart. -/
theorem exists_sixNode_face_lowerRootIncrement_normalCoefficient
    {lam w : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {alpha : Fin 6} (hzero : w alpha = 0)
    (hw : ∀ i : Fin 5, 0 < sixNodeFaceRestriction alpha w i)
    (hsum : ∑ i : Fin 5, sixNodeFaceRestriction alpha w i = 1)
    (heval : ∀ i : Fin 5,
      threeStepWeightEval (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w)
        (sixNodeFaceSpectrum alpha lam i) ≠ 0)
    (hevalMap : ∀ i : Fin 5,
      threeStepWeightEval (sixNodeFaceSpectrum alpha lam)
        (threeStepWeightMap (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha w))
        (sixNodeFaceSpectrum alpha lam i) ≠ 0)
    (hcurrentOrder : fiveNodePivot (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w) < lam alpha)
    (hreturnedOrder : fiveNodePivot (sixNodeFaceSpectrum alpha lam)
        (threeStepWeightReturn (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha w)) < lam alpha)
    (r : Fin 5) {eps : ℝ} (heps : eps ≤ 1 / 2)
    (hsmall : ∀ i : Fin 5,
      |fiveNodePivotDisplacement (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha w) /
        (sixNodeFaceSpectrum alpha lam i -
          fiveNodePivot (sixNodeFaceSpectrum alpha lam)
            (sixNodeFaceRestriction alpha w))| ≤ eps) :
    let mu := sixNodeFaceSpectrum alpha lam
    let wf := sixNodeFaceRestriction alpha w
    let v := threeStepWeightMap mu wf
    let P := threeStepWeightPolynomial mu wf
    let H₀ := threeStepWeightEnergy mu wf
    let H₁ := threeStepWeightEnergy mu v
    let D := Lagrange.nodal Finset.univ mu
    let Dr := D /ₘ (X - C (mu r))
    let z := (sixNodeExplicitFactorNormal lam w).eval
      (fiveNodePivot mu wf)
    let principal :=
      -(2 * P.eval (mu r) * Dr.eval (fiveNodePivot mu wf)) /
        (H₀ * fiveNodeNodalWeight mu r * H₁)
    ∃ coefficient : ℝ,
      sixNodeLowerRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam
            (threeStepWeightReturn lam w)) -
          sixNodeLowerRootOfCoefficients
            (sixNodeExplicitRecoveredQuadraticCoefficients lam w) =
        wf r * coefficient * z ∧
      |coefficient - principal| ≤ eps / 2 * |principal| := by
  dsimp only
  let mu := sixNodeFaceSpectrum alpha lam
  let wf := sixNodeFaceRestriction alpha w
  let v := threeStepWeightMap mu wf
  let wReturn := threeStepWeightReturn mu wf
  have hmu : Function.Injective mu :=
    sixNodeFaceSpectrum_injective hlam alpha
  have hH₀ : 0 < threeStepWeightEnergy mu wf :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have hv : ∀ i, 0 < v i := by
    intro i
    exact threeStepWeightMap_pos (hw i) (heval i) hH₀
  have hH₁ : 0 < threeStepWeightEnergy mu v :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hwReturn : ∀ i, 0 < wReturn i := by
    intro i
    exact threeStepWeightMap_pos (hv i) (hevalMap i) hH₁
  have hzeroReturn : threeStepWeightReturn lam w alpha = 0 :=
    threeStepWeightReturn_sixNode_deleted hzero
  have hfaceReturn :
      sixNodeFaceRestriction alpha (threeStepWeightReturn lam w) =
        wReturn := by
    funext i
    exact threeStepWeightReturn_sixNode_face hzero i
  have hcurrentRoot :=
    sixNodeLowerRootOfExplicitRecoveredQuadratic_eq_face_pivot
      hlam hzero hw hcurrentOrder
  have hreturnedRoot :
      sixNodeLowerRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam
            (threeStepWeightReturn lam w)) =
        fiveNodePivot mu wReturn := by
    have hraw :=
      sixNodeLowerRootOfExplicitRecoveredQuadratic_eq_face_pivot
        hlam hzeroReturn (by
          intro i
          rw [hfaceReturn]
          exact hwReturn i) (by
            rw [hfaceReturn]
            exact hreturnedOrder)
    simpa only [mu, wReturn, hfaceReturn] using hraw
  obtain ⟨coefficient, heq, hbound⟩ :=
    exists_sixNode_face_returnedPivotIncrement_normalCoefficient
      hlam hzero hw hsum heval hevalMap
        (ne_of_lt hcurrentOrder) r heps hsmall
  refine ⟨coefficient, ?_, hbound⟩
  rw [hreturnedRoot, hcurrentRoot]
  exact heq

/-- Reflected labelled-root form of
`exists_sixNode_face_returnedPivotIncrement_normalCoefficient`. When the
deleted node lies below the retained five-node pivot, the same exact face
calculation controls the upper root before and after the return.
This is the lower-boundary counterpart of
`exists_sixNode_face_lowerRootIncrement_normalCoefficient`. -/
theorem exists_sixNode_face_upperRootIncrement_normalCoefficient
    {lam w : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {alpha : Fin 6} (hzero : w alpha = 0)
    (hw : ∀ i : Fin 5, 0 < sixNodeFaceRestriction alpha w i)
    (hsum : ∑ i : Fin 5, sixNodeFaceRestriction alpha w i = 1)
    (heval : ∀ i : Fin 5,
      threeStepWeightEval (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w)
        (sixNodeFaceSpectrum alpha lam i) ≠ 0)
    (hevalMap : ∀ i : Fin 5,
      threeStepWeightEval (sixNodeFaceSpectrum alpha lam)
        (threeStepWeightMap (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha w))
        (sixNodeFaceSpectrum alpha lam i) ≠ 0)
    (hcurrentOrder : lam alpha <
      fiveNodePivot (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w))
    (hreturnedOrder : lam alpha <
      fiveNodePivot (sixNodeFaceSpectrum alpha lam)
        (threeStepWeightReturn (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha w)))
    (r : Fin 5) {eps : ℝ} (heps : eps ≤ 1 / 2)
    (hsmall : ∀ i : Fin 5,
      |fiveNodePivotDisplacement (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha w) /
        (sixNodeFaceSpectrum alpha lam i -
          fiveNodePivot (sixNodeFaceSpectrum alpha lam)
            (sixNodeFaceRestriction alpha w))| ≤ eps) :
    let mu := sixNodeFaceSpectrum alpha lam
    let wf := sixNodeFaceRestriction alpha w
    let v := threeStepWeightMap mu wf
    let P := threeStepWeightPolynomial mu wf
    let H₀ := threeStepWeightEnergy mu wf
    let H₁ := threeStepWeightEnergy mu v
    let D := Lagrange.nodal Finset.univ mu
    let Dr := D /ₘ (X - C (mu r))
    let z := (sixNodeExplicitFactorNormal lam w).eval
      (fiveNodePivot mu wf)
    let principal :=
      -(2 * P.eval (mu r) * Dr.eval (fiveNodePivot mu wf)) /
        (H₀ * fiveNodeNodalWeight mu r * H₁)
    ∃ coefficient : ℝ,
      sixNodeUpperRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam
            (threeStepWeightReturn lam w)) -
          sixNodeUpperRootOfCoefficients
            (sixNodeExplicitRecoveredQuadraticCoefficients lam w) =
        wf r * coefficient * z ∧
      |coefficient - principal| ≤ eps / 2 * |principal| := by
  dsimp only
  let mu := sixNodeFaceSpectrum alpha lam
  let wf := sixNodeFaceRestriction alpha w
  let v := threeStepWeightMap mu wf
  let wReturn := threeStepWeightReturn mu wf
  have hmu : Function.Injective mu :=
    sixNodeFaceSpectrum_injective hlam alpha
  have hH₀ : 0 < threeStepWeightEnergy mu wf :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have hv : ∀ i, 0 < v i := by
    intro i
    exact threeStepWeightMap_pos (hw i) (heval i) hH₀
  have hH₁ : 0 < threeStepWeightEnergy mu v :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hwReturn : ∀ i, 0 < wReturn i := by
    intro i
    exact threeStepWeightMap_pos (hv i) (hevalMap i) hH₁
  have hzeroReturn : threeStepWeightReturn lam w alpha = 0 :=
    threeStepWeightReturn_sixNode_deleted hzero
  have hfaceReturn :
      sixNodeFaceRestriction alpha (threeStepWeightReturn lam w) =
        wReturn := by
    funext i
    exact threeStepWeightReturn_sixNode_face hzero i
  have hcurrentRoot :=
    sixNodeUpperRootOfExplicitRecoveredQuadratic_eq_face_pivot
      hlam hzero hw hcurrentOrder
  have hreturnedRoot :
      sixNodeUpperRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam
            (threeStepWeightReturn lam w)) =
        fiveNodePivot mu wReturn := by
    have hraw :=
      sixNodeUpperRootOfExplicitRecoveredQuadratic_eq_face_pivot
        hlam hzeroReturn (by
          intro i
          rw [hfaceReturn]
          exact hwReturn i) (by
            rw [hfaceReturn]
            exact hreturnedOrder)
    simpa only [mu, wReturn, hfaceReturn] using hraw
  obtain ⟨coefficient, heq, hbound⟩ :=
    exists_sixNode_face_returnedPivotIncrement_normalCoefficient
      hlam hzero hw hsum heval hevalMap
        (ne_of_gt hcurrentOrder) r heps hsmall
  refine ⟨coefficient, ?_, hbound⟩
  rw [hreturnedRoot, hcurrentRoot]
  exact heq

end

end ProofProject
