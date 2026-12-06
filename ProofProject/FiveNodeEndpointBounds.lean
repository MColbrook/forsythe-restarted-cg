module

public import ProofProject.FiveNodeDynamics
public import ProofProject.FiveNodeScalarBounds

@[expose] public section


/-!
# Endpoint-uniform bounds for five-node dynamics

The key observation is that positivity prevents cancellation in the moment
curvature.  Its single `i`-term controls the apparently singular ratio at
that node, uniformly when the pivot approaches an endpoint.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

/-- One positive summand of the reciprocal curvature controls the
corresponding first-order reciprocal ratio. -/
theorem fiveNode_abs_ratio_le_momentCurvature_mul_abs_gap
    {lam w : Fin 5 → ℝ} (hw : ∀ j, 0 ≤ w j) (i : Fin 5) :
    |w i / (lam i - fiveNodePivot lam w)| ≤
      fiveNodeMomentCurvature lam w (fiveNodePivot lam w) *
        |lam i - fiveNodePivot lam w| := by
  let theta := fiveNodePivot lam w
  let x := lam i - theta
  have hterm (j : Fin 5) : 0 ≤ w j / (lam j - theta) ^ 2 :=
    div_nonneg (hw j) (sq_nonneg _)
  have hsingle : w i / x ^ 2 ≤
      fiveNodeMomentCurvature lam w theta := by
    dsimp [fiveNodeMomentCurvature]
    exact Finset.single_le_sum (fun j _ ↦ hterm j) (Finset.mem_univ i)
  have hmul := mul_le_mul_of_nonneg_right hsingle (abs_nonneg x)
  change |w i / x| ≤ fiveNodeMomentCurvature lam w theta * |x|
  refine (le_of_eq ?_).trans hmul
  by_cases hx : x = 0
  · simp [hx]
  · rw [abs_div, abs_of_nonneg (hw i)]
    field_simp [hx]
    rw [sq_abs]

/-- A positive lower bound on one recovered ratio turns the curvature bound
into uniform control of `delta / (lambda_i - theta)`. -/
theorem fiveNode_abs_pivotDisplacement_div_gap_le
    {lam w : Fin 5 → ℝ} {s0 : ℝ} (hw : ∀ j, 0 ≤ w j)
    (hs0 : 0 < s0) (i : Fin 5)
    (hratio : s0 ≤ |w i / (lam i - fiveNodePivot lam w)|) :
    |fiveNodePivotDisplacement lam w /
        (lam i - fiveNodePivot lam w)| ≤
      |fiveNodeMomentNormal lam w (fiveNodePivot lam w)| / s0 := by
  let theta := fiveNodePivot lam w
  let A := fiveNodeMomentNormal lam w theta
  let B := fiveNodeMomentCurvature lam w theta
  let x := lam i - theta
  have hcurv :=
    fiveNode_abs_ratio_le_momentCurvature_mul_abs_gap
      (lam := lam) (w := w) hw i
  change |w i / x| ≤ B * |x| at hcurv
  change s0 ≤ |w i / x| at hratio
  have hprod : s0 ≤ B * |x| := hratio.trans hcurv
  have hxpos : 0 < |x| := by
    by_contra hx
    have hxzero : |x| = 0 := le_antisymm (le_of_not_gt hx) (abs_nonneg x)
    rw [hxzero, mul_zero] at hprod
    linarith
  have hBpos : 0 < B := by
    by_contra hB
    have hBnonpos : B ≤ 0 := le_of_not_gt hB
    have : B * |x| ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hBnonpos (abs_nonneg x)
    linarith
  change |(A / B) / x| ≤ |A| / s0
  rw [abs_div, abs_div, abs_of_pos hBpos]
  rw [div_div]
  exact div_le_div_of_nonneg_left (abs_nonneg A) hs0 hprod

end

end ProofProject
