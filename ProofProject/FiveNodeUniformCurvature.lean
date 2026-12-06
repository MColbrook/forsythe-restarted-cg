module

public import ProofProject.FiveNodePerturbedOrientation
public import ProofProject.FiveNodePivotDriftSign

@[expose] public section


/-!
# Uniform curvature and drift bounds for five-node returns

On a fixed finite spectrum, a positive probability weight has uniformly
positive reciprocal curvature once all pivot-to-node gaps are bounded by a
common radius.  This elementary estimate supplies the bounded drift
coefficient needed by the perturbed orientation argument.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

/-- A probability weight whose pivot gaps are at most `R` has reciprocal
curvature at least `1 / R²`. -/
theorem fiveNode_one_div_sq_le_momentCurvature
    {lam w : Fin 5 → ℝ} {R : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i : Fin 5, w i = 1)
    (hgap : ∀ i, lam i - fiveNodePivot lam w ≠ 0)
    (hR : 0 < R)
    (hgapBound : ∀ i, |lam i - fiveNodePivot lam w| ≤ R) :
    1 / R ^ 2 ≤
      fiveNodeMomentCurvature lam w (fiveNodePivot lam w) := by
  let theta := fiveNodePivot lam w
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  have hterm (i : Fin 5) :
      w i / R ^ 2 ≤ w i / (lam i - theta) ^ 2 := by
    have hx : lam i - theta ≠ 0 := by
      simpa [theta] using hgap i
    have hx2 : 0 < (lam i - theta) ^ 2 := sq_pos_of_ne_zero hx
    have hsquare : (lam i - theta) ^ 2 ≤ R ^ 2 := by
      have hp := pow_le_pow_left₀
        (abs_nonneg (lam i - theta)) (hgapBound i) 2
      simpa [sq_abs] using hp
    exact div_le_div_of_nonneg_left (hw i) hx2 hsquare
  calc
    1 / R ^ 2 = ∑ i : Fin 5, w i / R ^ 2 := by
      rw [← Finset.sum_div, hsum]
    _ ≤ ∑ i : Fin 5, w i / (lam i - theta) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ hterm i
    _ = fiveNodeMomentCurvature lam w theta := rfl

/-- A convenient fixed radius containing every pivot-to-node gap for a
positive five-node weight. -/
def fiveNodeUniformGapRadius (lam : Fin 5 → ℝ) : ℝ :=
  2 * (∑ i : Fin 5, |lam i|) + 1

theorem fiveNodeUniformGapRadius_pos (lam : Fin 5 → ℝ) :
    0 < fiveNodeUniformGapRadius lam := by
  unfold fiveNodeUniformGapRadius
  have hsum : 0 ≤ ∑ i : Fin 5, |lam i| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith

theorem fiveNode_abs_gap_lt_uniformGapRadius
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) (i : Fin 5) :
    |lam i - fiveNodePivot lam w| < fiveNodeUniformGapRadius lam := by
  let B : ℝ := ∑ j : Fin 5, |lam j|
  have hi : |lam i| ≤ B :=
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (lam j))
      (Finset.mem_univ i)
  have hnodeLower (j : Fin 5) : -B ≤ lam j := by
    have hj : |lam j| ≤ B :=
      Finset.single_le_sum (fun k _ ↦ abs_nonneg (lam k))
        (Finset.mem_univ j)
    exact (abs_le.mp hj).1
  have hnodeUpper (j : Fin 5) : lam j ≤ B := by
    have hj : |lam j| ≤ B :=
      Finset.single_le_sum (fun k _ ↦ abs_nonneg (lam k))
        (Finset.mem_univ j)
    exact (abs_le.mp hj).2
  have hpivot := fiveNodePivot_mem_Icc hlam hw hnodeLower hnodeUpper
  have hpivotAbs : |fiveNodePivot lam w| ≤ B :=
    abs_le.mpr hpivot
  calc
    |lam i - fiveNodePivot lam w| ≤
        |lam i| + |fiveNodePivot lam w| := abs_sub _ _
    _ ≤ B + B := add_le_add hi hpivotAbs
    _ < fiveNodeUniformGapRadius lam := by
      unfold fiveNodeUniformGapRadius
      dsimp only [B]
      linarith

/-- On the conservative `1/32` chart, the exact pivot drift divided by the
incoming normal is uniformly bounded by `3 R²`. -/
theorem fiveNode_abs_returnPivotDriftCoefficient_le
    {lam w wplus : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) (hwplus : ∀ i, 0 < wplus i)
    (hsum : ∑ i : Fin 5, w i = 1)
    (hgap : ∀ i, lam i - fiveNodePivot lam w ≠ 0)
    (hreturn : ∀ i, wplus i = w i *
      (1 - fiveNodePivotDisplacement lam w /
        (lam i - fiveNodePivot lam w)) ^ 2 /
      fiveNodeReturnNormalization lam w)
    (hsmall : ∀ i,
      |fiveNodePivotDisplacement lam w /
        (lam i - fiveNodePivot lam w)| ≤ 1 / 32) :
    |fiveNodeReturnPivotDriftCoefficient lam w wplus| ≤
      3 * fiveNodeUniformGapRadius lam ^ 2 := by
  let theta := fiveNodePivot lam w
  let A := fiveNodeMomentNormal lam w theta
  let B := fiveNodeMomentCurvature lam w theta
  let delta := fiveNodePivotDisplacement lam w
  let t := fiveNodePivot lam wplus - theta
  let R := fiveNodeUniformGapRadius lam
  have hR : 0 < R := fiveNodeUniformGapRadius_pos lam
  have hcurv : 1 / R ^ 2 ≤ B := by
    apply fiveNode_one_div_sq_le_momentCurvature
      (fun i ↦ (hw i).le) hsum hgap hR
    intro i
    exact (fiveNode_abs_gap_lt_uniformGapRadius hlam hw i).le
  have hBpos : 0 < B :=
    (div_pos (by norm_num) (sq_pos_of_pos hR)).trans_le hcurv
  have hinvB : 1 / B ≤ R ^ 2 := by
    apply (div_le_iff₀ hBpos).2
    have h := (div_le_iff₀ (sq_pos_of_pos hR)).1 hcurv
    nlinarith
  have htError : |t - 2 * delta| ≤ (1 / 32) * |delta| := by
    simpa [t, delta, theta, B] using
      (fiveNode_abs_returnedPivotIncrement_sub_two_displacement_le
        hlam hw hwplus hgap hBpos.ne' hreturn
        (eps := (1 : ℝ) / 32) (by norm_num) hsmall)
  have ht : |t| ≤ 3 * |delta| := by
    calc
      |t| = |(t - 2 * delta) + 2 * delta| := by ring_nf
      _ ≤ |t - 2 * delta| + |2 * delta| := abs_add_le _ _
      _ ≤ (1 / 32) * |delta| + 2 * |delta| := by
        simpa [abs_mul] using add_le_add htError (le_refl |2 * delta|)
      _ ≤ 3 * |delta| := by nlinarith [abs_nonneg delta]
  by_cases hA : A = 0
  · simp [fiveNodeReturnPivotDriftCoefficient, A, theta, hA]
    positivity
  · have hdeltaAbs : |delta| = |A| / B := by
      change |A / B| = |A| / B
      rw [abs_div, abs_of_pos hBpos]
    have hAabs : 0 < |A| := abs_pos.mpr hA
    have hcoeffEq :
        |fiveNodeReturnPivotDriftCoefficient lam w wplus| = |t| / |A| := by
      simp [fiveNodeReturnPivotDriftCoefficient, A, theta, t, hA,
        abs_div]
    rw [hcoeffEq]
    calc
      |t| / |A| ≤ (3 * |delta|) / |A| :=
        div_le_div_of_nonneg_right ht hAabs.le
      _ = 3 / B := by rw [hdeltaAbs]; field_simp [hAabs.ne', hBpos.ne']
      _ ≤ 3 * R ^ 2 := by
        have := mul_le_mul_of_nonneg_left hinvB (by norm_num : (0 : ℝ) ≤ 3)
        simpa [div_eq_mul_inv] using this

/-- The same exact drift coefficient is nonnegative on the conservative
small-displacement chart. -/
theorem fiveNode_returnPivotDriftCoefficient_nonneg
    {lam w wplus : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) (hwplus : ∀ i, 0 < wplus i)
    (hsum : ∑ i : Fin 5, w i = 1)
    (hgap : ∀ i, lam i - fiveNodePivot lam w ≠ 0)
    (hreturn : ∀ i, wplus i = w i *
      (1 - fiveNodePivotDisplacement lam w /
        (lam i - fiveNodePivot lam w)) ^ 2 /
      fiveNodeReturnNormalization lam w)
    (hsmall : ∀ i,
      |fiveNodePivotDisplacement lam w /
        (lam i - fiveNodePivot lam w)| ≤ 1 / 32) :
    0 ≤ fiveNodeReturnPivotDriftCoefficient lam w wplus := by
  let A := fiveNodeMomentNormal lam w (fiveNodePivot lam w)
  have hsign := fiveNode_returnedPivotIncrement_sign
    hlam hw hwplus hsum hgap hreturn hsmall
  by_cases hA : A = 0
  · simp [fiveNodeReturnPivotDriftCoefficient, A, hA]
  · by_cases hApos : 0 < A
    · have ht : 0 < fiveNodePivot lam wplus - fiveNodePivot lam w := by
        linarith [hsign.1 hApos]
      simp [fiveNodeReturnPivotDriftCoefficient, A, hA]
      exact div_nonneg ht.le hApos.le
    · have hAneg : A < 0 := lt_of_le_of_ne (le_of_not_gt hApos) hA
      have ht : fiveNodePivot lam wplus - fiveNodePivot lam w < 0 := by
        linarith [hsign.2.1 hAneg]
      simp [fiveNodeReturnPivotDriftCoefficient, A, hA]
      exact div_nonneg_of_nonpos ht.le hAneg.le

end

end ProofProject
