module

public import ProofProject.FiveNodeNormalReturn
public import ProofProject.FiveNodeEndpointBounds

@[expose] public section


/-!
# Small-displacement bounds for the five-node return

The returned-pivot quotient has a useful exact form.  If
`r i = delta / (lambda i - theta)`, its error from `2 * delta` is
`-delta` times a positive weighted average of the `r i`.  Consequently the
error has constant one, uniformly at either endpoint.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

/-- A positive weighted average of numbers in `[-eps, eps]` remains in that
interval.  The weights here are the return weights `bᵢ / (1-rᵢ)^2`. -/
theorem fiveNode_abs_weighted_return_average_le
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {b r : ι → ℝ} {eps : ℝ}
    (hb : ∀ i, 0 < b i) (heps : eps ≤ 1 / 2)
    (hr : ∀ i, |r i| ≤ eps) :
    |(∑ i, b i * r i / (1 - r i) ^ 2) /
        (∑ i, b i / (1 - r i) ^ 2)| ≤ eps := by
  have heps0 : 0 ≤ eps := by
    exact (abs_nonneg (r (Classical.choice (inferInstance : Nonempty ι)))).trans
      (hr _)
  have hrhalf (i : ι) : |r i| ≤ 1 / 2 := (hr i).trans heps
  have hterm (i : ι) : 0 < b i / (1 - r i) ^ 2 := by
    exact div_pos (hb i) (sq_pos_of_ne_zero (fiveNode_one_sub_ne_zero (hrhalf i)))
  have hden : 0 < ∑ i, b i / (1 - r i) ^ 2 := by
    let i0 : ι := Classical.choice (inferInstance : Nonempty ι)
    exact (hterm i0).trans_le
      (Finset.single_le_sum (fun i _ ↦ (hterm i).le) (Finset.mem_univ i0))
  have hsummand (i : ι) :
      |b i * r i / (1 - r i) ^ 2| ≤
        eps * (b i / (1 - r i) ^ 2) := by
    have hsquare : 0 < (1 - r i) ^ 2 :=
      sq_pos_of_ne_zero (fiveNode_one_sub_ne_zero (hrhalf i))
    rw [abs_div, abs_mul, abs_of_pos (hb i), abs_of_pos hsquare]
    calc
      b i * |r i| / (1 - r i) ^ 2 ≤
          b i * eps / (1 - r i) ^ 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hr i) (hb i).le) hsquare.le
      _ = eps * (b i / (1 - r i) ^ 2) := by ring
  rw [abs_div, abs_of_pos hden]
  apply (div_le_iff₀ hden).2
  calc
    |∑ i, b i * r i / (1 - r i) ^ 2| ≤
        ∑ i, |b i * r i / (1 - r i) ^ 2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, eps * (b i / (1 - r i) ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ hsummand i
    _ = eps * ∑ i, b i / (1 - r i) ^ 2 := by
      rw [Finset.mul_sum]

/-- Exact numerator identity behind the returned-pivot orientation estimate. -/
theorem fiveNode_returnedPivot_error_numerator
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i)
    (hgap : ∀ i, lam i - fiveNodePivot lam w ≠ 0)
    (hsmall : ∀ i,
      |fiveNodePivotDisplacement lam w /
        (lam i - fiveNodePivot lam w)| ≤ 1 / 2) :
    fiveNodeReturnedPivotNumerator lam w -
        2 * fiveNodePivotDisplacement lam w *
          fiveNodeReturnedPivotDenominator lam w =
      -fiveNodePivotDisplacement lam w *
        ∑ i : Fin 5, fiveNodeDualWeight lam w i *
          (fiveNodePivotDisplacement lam w /
            (lam i - fiveNodePivot lam w)) /
          (1 - fiveNodePivotDisplacement lam w /
            (lam i - fiveNodePivot lam w)) ^ 2 := by
  let theta := fiveNodePivot lam w
  let delta := fiveNodePivotDisplacement lam w
  let b : Fin 5 → ℝ := fun i ↦ fiveNodeDualWeight lam w i
  let x : Fin 5 → ℝ := fun i ↦ lam i - theta
  let r : Fin 5 → ℝ := fun i ↦ delta / x i
  have hb (i : Fin 5) : 0 < b i := by
    dsimp [b, fiveNodeDualWeight]
    exact div_pos (sq_pos_of_ne_zero (fiveNode_nodalWeight_ne_zero hlam i)) (hw i)
  have hbsum : (∑ i : Fin 5, b i) ≠ 0 := by
    apply ne_of_gt
    exact (hb 0).trans_le
      (Finset.single_le_sum (fun i _ ↦ (hb i).le) (Finset.mem_univ 0))
  have hpivot : theta = (∑ i : Fin 5, b i * lam i) / ∑ i : Fin 5, b i := by
    simpa [theta, b, fiveNodeDualWeight] using fiveNodePivot_eq_weightedMean lam w
  have hcenter : ∑ i : Fin 5, b i * x i = 0 := by
    dsimp [x]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hpivot]
    field_simp [hbsum]
    ring
  have hx (i : Fin 5) : x i ≠ 0 := by
    simpa [x, theta] using hgap i
  have hrhalf (i : Fin 5) : |r i| ≤ 1 / 2 := by
    simpa [r, x, delta, theta] using hsmall i
  have hone (i : Fin 5) : 1 - r i ≠ 0 :=
    fiveNode_one_sub_ne_zero (hrhalf i)
  have hxd (i : Fin 5) : x i - delta ≠ 0 := by
    intro hzero
    have : r i = 1 := by
      dsimp [r]
      apply (div_eq_one_iff_eq (hx i)).2
      linarith
    apply hone i
    rw [this]
    norm_num
  have hterm (i : Fin 5) :
      b i * x i ^ 3 / (x i - delta) ^ 2 -
          2 * delta * (b i * x i ^ 2 / (x i - delta) ^ 2) =
        b i * x i -
          delta * (b i * r i / (1 - r i) ^ 2) := by
    dsimp [r]
    field_simp [hx i, hxd i]
    ring
  change (∑ i : Fin 5, b i * x i ^ 3 / (x i - delta) ^ 2) -
      2 * delta * (∑ i : Fin 5, b i * x i ^ 2 / (x i - delta) ^ 2) =
    -delta * ∑ i : Fin 5, b i * r i / (1 - r i) ^ 2
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    (∑ i : Fin 5, (
        b i * x i ^ 3 / (x i - delta) ^ 2 -
          2 * delta * (b i * x i ^ 2 / (x i - delta) ^ 2))) =
        ∑ i : Fin 5,
          (b i * x i - delta * (b i * r i / (1 - r i) ^ 2)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact hterm i
    _ = (∑ i : Fin 5, b i * x i) -
        delta * ∑ i : Fin 5, b i * r i / (1 - r i) ^ 2 := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = -delta * ∑ i : Fin 5, b i * r i / (1 - r i) ^ 2 := by
      rw [hcenter]
      ring

/-- If every relative pivot displacement is at most `eps ≤ 1/2`, the exact
returned-pivot quotient differs from `2 * delta` by at most
`eps * |delta|`. -/
theorem fiveNode_abs_returnedPivotQuotient_sub_two_displacement_le
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i)
    (hgap : ∀ i, lam i - fiveNodePivot lam w ≠ 0)
    {eps : ℝ} (heps : eps ≤ 1 / 2)
    (hsmall : ∀ i,
      |fiveNodePivotDisplacement lam w /
        (lam i - fiveNodePivot lam w)| ≤ eps) :
    |fiveNodeReturnedPivotNumerator lam w /
          fiveNodeReturnedPivotDenominator lam w -
        2 * fiveNodePivotDisplacement lam w| ≤
      eps * |fiveNodePivotDisplacement lam w| := by
  let theta := fiveNodePivot lam w
  let delta := fiveNodePivotDisplacement lam w
  let b : Fin 5 → ℝ := fun i ↦ fiveNodeDualWeight lam w i
  let x : Fin 5 → ℝ := fun i ↦ lam i - theta
  let r : Fin 5 → ℝ := fun i ↦ delta / x i
  have hb (i : Fin 5) : 0 < b i := by
    dsimp [b, fiveNodeDualWeight]
    exact div_pos (sq_pos_of_ne_zero (fiveNode_nodalWeight_ne_zero hlam i)) (hw i)
  have hr (i : Fin 5) : |r i| ≤ eps := by
    simpa [r, x, delta, theta] using hsmall i
  have hrhalf (i : Fin 5) : |r i| ≤ 1 / 2 := (hr i).trans heps
  have hx (i : Fin 5) : x i ≠ 0 := by
    simpa [x, theta] using hgap i
  have hdenTerm (i : Fin 5) : 0 < b i / (1 - r i) ^ 2 := by
    exact div_pos (hb i)
      (sq_pos_of_ne_zero (fiveNode_one_sub_ne_zero (hrhalf i)))
  have hratioDen : 0 < ∑ i : Fin 5, b i / (1 - r i) ^ 2 := by
    exact (hdenTerm 0).trans_le
      (Finset.single_le_sum (fun i _ ↦ (hdenTerm i).le) (Finset.mem_univ 0))
  have hdenEq : fiveNodeReturnedPivotDenominator lam w =
      ∑ i : Fin 5, b i / (1 - r i) ^ 2 := by
    change (∑ i : Fin 5, b i * x i ^ 2 / (x i - delta) ^ 2) = _
    apply Finset.sum_congr rfl
    intro i _
    dsimp [r]
    field_simp [hx i]
  have hdenPos : 0 < fiveNodeReturnedPivotDenominator lam w := by
    rw [hdenEq]
    exact hratioDen
  have hnum := fiveNode_returnedPivot_error_numerator hlam hw hgap
    (fun i ↦ (hsmall i).trans heps)
  have hquotient :
      fiveNodeReturnedPivotNumerator lam w /
            fiveNodeReturnedPivotDenominator lam w -
          2 * delta =
        (-delta * ∑ i : Fin 5, b i * r i / (1 - r i) ^ 2) /
          fiveNodeReturnedPivotDenominator lam w := by
    change fiveNodeReturnedPivotNumerator lam w -
        2 * delta * fiveNodeReturnedPivotDenominator lam w =
      -delta * ∑ i : Fin 5, b i * r i / (1 - r i) ^ 2 at hnum
    field_simp [hdenPos.ne']
    nlinarith [hnum]
  rw [hquotient, hdenEq]
  have havg := fiveNode_abs_weighted_return_average_le hb heps hr
  rw [abs_div, abs_mul, abs_neg, abs_of_pos hratioDen]
  rw [abs_div, abs_of_pos hratioDen] at havg
  calc
    |delta| * |∑ i : Fin 5, b i * r i / (1 - r i) ^ 2| /
          ∑ i : Fin 5, b i / (1 - r i) ^ 2 =
        |delta| *
          (|∑ i : Fin 5, b i * r i / (1 - r i) ^ 2| /
            ∑ i : Fin 5, b i / (1 - r i) ^ 2) := by ring
    _ ≤ |delta| * eps :=
      mul_le_mul_of_nonneg_left havg (abs_nonneg delta)
    _ = eps * |delta| := by ring

/-- Actual returned-pivot increment version, using the exact positive-weight
return formula. -/
theorem fiveNode_abs_returnedPivotIncrement_sub_two_displacement_le
    {lam w wplus : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) (hwplus : ∀ i, 0 < wplus i)
    (hgap : ∀ i, lam i - fiveNodePivot lam w ≠ 0)
    (hB : fiveNodeMomentCurvature lam w (fiveNodePivot lam w) ≠ 0)
    (hreturn : ∀ i, wplus i = w i *
      (1 - fiveNodePivotDisplacement lam w /
        (lam i - fiveNodePivot lam w)) ^ 2 /
      fiveNodeReturnNormalization lam w)
    {eps : ℝ} (heps : eps ≤ 1 / 2)
    (hsmall : ∀ i,
      |fiveNodePivotDisplacement lam w /
        (lam i - fiveNodePivot lam w)| ≤ eps) :
    |(fiveNodePivot lam wplus - fiveNodePivot lam w) -
        2 * fiveNodePivotDisplacement lam w| ≤
      eps * |fiveNodePivotDisplacement lam w| := by
  rw [fiveNode_returnedPivot_of_weight_formula
    hlam hw hwplus hgap hB hreturn]
  exact fiveNode_abs_returnedPivotQuotient_sub_two_displacement_le
    hlam hw hgap heps hsmall

/-- Positive probability weights and a half-gap displacement make the exact
return normalization strictly positive. -/
theorem fiveNode_returnNormalization_pos
    {lam w : Fin 5 → ℝ} (hw : ∀ i, 0 < w i)
    (hsumw : ∑ i : Fin 5, w i = 1)
    (hsmall : ∀ i,
      |fiveNodePivotDisplacement lam w /
        (lam i - fiveNodePivot lam w)| ≤ 1 / 2) :
    0 < fiveNodeReturnNormalization lam w := by
  have hterm (i : Fin 5) :
      0 < w i *
        (1 - fiveNodePivotDisplacement lam w /
          (lam i - fiveNodePivot lam w)) ^ 2 := by
    exact mul_pos (hw i)
      (sq_pos_of_ne_zero (fiveNode_one_sub_ne_zero (hsmall i)))
  rw [← fiveNode_returnProfile_sum hsumw]
  exact (hterm 0).trans_le
    (Finset.single_le_sum (fun i _ ↦ (hterm i).le) (Finset.mem_univ 0))

/-- Scalar estimate used term by term in the return tail. -/
theorem fiveNode_abs_returnTail_summand_le
    {weight x t delta : ℝ} (hweight : 0 ≤ weight)
    (hx : x ≠ 0) (hxt : x - t ≠ 0)
    (htd : |t - delta| ≤ 2 * |delta|)
    (hrelative : |delta / (x - t)| ≤ 1 / 16) :
    |(t - delta) ^ 2 * (weight / (x ^ 2 * (x - t)))| ≤
      (1 / 4) * |delta| * (weight / x ^ 2) := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hxtAbs : 0 < |x - t| := abs_pos.mpr hxt
  have hq : 0 ≤ weight / x ^ 2 := div_nonneg hweight hx2.le
  have htdSq : |t - delta| ^ 2 ≤ 4 * |delta| ^ 2 := by
    nlinarith [abs_nonneg (t - delta), abs_nonneg delta,
      sq_nonneg (2 * |delta| - |t - delta|)]
  have hrelative' : |delta| / |x - t| ≤ 1 / 16 := by
    simpa [abs_div] using hrelative
  have heq :
      |(t - delta) ^ 2 * (weight / (x ^ 2 * (x - t)))| =
        |t - delta| ^ 2 * (weight / x ^ 2) / |x - t| := by
    rw [abs_mul, abs_pow, abs_div, abs_mul, abs_pow,
      abs_of_nonneg hweight]
    rw [sq_abs x]
    field_simp [hx, hxtAbs.ne']
  rw [heq]
  calc
    |t - delta| ^ 2 * (weight / x ^ 2) / |x - t| ≤
        (4 * |delta| ^ 2) * (weight / x ^ 2) / |x - t| :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right htdSq hq) hxtAbs.le
    _ = (4 * |delta| * (weight / x ^ 2)) *
        (|delta| / |x - t|) := by ring
    _ ≤ (4 * |delta| * (weight / x ^ 2)) * (1 / 16) :=
      mul_le_mul_of_nonneg_left hrelative'
        (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg delta)) hq)
    _ = (1 / 4) * |delta| * (weight / x ^ 2) := by ring

/-- Quantitative estimate at the conservative threshold `1/32`.
The returned reciprocal normal changes by less than one third of the old
normal after multiplication by the exact return normalization. -/
theorem fiveNode_normalReturn_error_le_nine_thirtytwo
    {lam w wplus : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) (hwplus : ∀ i, 0 < wplus i)
    (hgap : ∀ i, lam i - fiveNodePivot lam w ≠ 0)
    (hgapPlus : ∀ i, lam i - fiveNodePivot lam wplus ≠ 0)
    (hreturn : ∀ i, wplus i = w i *
      (1 - fiveNodePivotDisplacement lam w /
        (lam i - fiveNodePivot lam w)) ^ 2 /
      fiveNodeReturnNormalization lam w)
    (hsmall : ∀ i,
      |fiveNodePivotDisplacement lam w /
        (lam i - fiveNodePivot lam w)| ≤ 1 / 32) :
    |fiveNodeReturnNormalization lam w *
          fiveNodeMomentNormal lam wplus (fiveNodePivot lam wplus) -
        fiveNodeMomentNormal lam w (fiveNodePivot lam w)| ≤
      (9 / 32) *
        |fiveNodeMomentNormal lam w (fiveNodePivot lam w)| := by
  let theta := fiveNodePivot lam w
  let thetaPlus := fiveNodePivot lam wplus
  let A := fiveNodeMomentNormal lam w theta
  let B := fiveNodeMomentCurvature lam w theta
  let delta := fiveNodePivotDisplacement lam w
  let t := thetaPlus - theta
  let x : Fin 5 → ℝ := fun i ↦ lam i - theta
  let S := fiveNodeReturnTail lam w wplus
  have hx (i : Fin 5) : x i ≠ 0 := by
    simpa [x, theta] using hgap i
  have hxt (i : Fin 5) : x i - t ≠ 0 := by
    have heq : x i - t = lam i - thetaPlus := by
      dsimp [x, t]
      ring
    rw [heq]
    simpa [thetaPlus] using hgapPlus i
  have hBterm (i : Fin 5) : 0 < w i / x i ^ 2 :=
    div_pos (hw i) (sq_pos_of_ne_zero (hx i))
  have hBpos : 0 < B := by
    change 0 < ∑ i : Fin 5, w i / x i ^ 2
    exact (hBterm 0).trans_le
      (Finset.single_le_sum (fun i _ ↦ (hBterm i).le) (Finset.mem_univ 0))
  have hdelta : delta = A / B := rfl
  have hdeltaAbsB : |delta| * B = |A| := by
    rw [hdelta, abs_div, abs_of_pos hBpos]
    field_simp [hBpos.ne']
  have htError : |t - 2 * delta| ≤ (1 / 32) * |delta| := by
    simpa [t, delta, theta, thetaPlus] using
      (fiveNode_abs_returnedPivotIncrement_sub_two_displacement_le
        hlam hw hwplus hgap hBpos.ne' hreturn
        (eps := (1 : ℝ) / 32) (by norm_num) hsmall)
  have htd : |t - delta| ≤ 2 * |delta| := by
    calc
      |t - delta| = |(t - 2 * delta) + delta| := by ring_nf
      _ ≤ |t - 2 * delta| + |delta| := abs_add_le _ _
      _ ≤ (1 / 32) * |delta| + |delta| :=
        add_le_add htError (le_refl _)
      _ ≤ 2 * |delta| := by nlinarith [abs_nonneg delta]
  have htRatio (i : Fin 5) : |t / x i| ≤ 1 / 2 := by
    have hxAbs : 0 < |x i| := abs_pos.mpr (hx i)
    have herrorDiv :
        |(t - 2 * delta) / x i| ≤
          (1 / 32) * |delta / x i| := by
      rw [abs_div, abs_div]
      calc
        |t - 2 * delta| / |x i| ≤
            ((1 / 32) * |delta|) / |x i| :=
          div_le_div_of_nonneg_right htError hxAbs.le
        _ = (1 / 32) * (|delta| / |x i|) := by ring
    have htDecomp :
        t / x i = (t - 2 * delta) / x i + 2 * (delta / x i) := by
      field_simp [hx i]
      ring
    rw [htDecomp]
    calc
      |(t - 2 * delta) / x i + 2 * (delta / x i)| ≤
          |(t - 2 * delta) / x i| + |2 * (delta / x i)| :=
        abs_add_le _ _
      _ ≤ (1 / 32) * |delta / x i| +
          2 * |delta / x i| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact add_le_add herrorDiv (le_refl _)
      _ ≤ 1 / 2 := by
        nlinarith [hsmall i, abs_nonneg (delta / x i)]
  have hrelative (i : Fin 5) : |delta / (x i - t)| ≤ 1 / 16 := by
    have heq : delta / (x i - t) =
        (delta / x i) / (1 - t / x i) := by
      field_simp [hx i, hxt i]
    rw [heq]
    calc
      |(delta / x i) / (1 - t / x i)| ≤
          2 * |delta / x i| :=
        fiveNode_abs_div_one_sub_le_two_abs (htRatio i)
      _ ≤ 1 / 16 := by
        nlinarith [hsmall i]
  have hlinear : |(t - 2 * delta) * B| ≤ (1 / 32) * |A| := by
    rw [abs_mul, abs_of_pos hBpos]
    calc
      |t - 2 * delta| * B ≤ ((1 / 32) * |delta|) * B :=
        mul_le_mul_of_nonneg_right htError hBpos.le
      _ = (1 / 32) * |A| := by rw [← hdeltaAbsB]; ring
  have htail : |(t - delta) ^ 2 * S| ≤ (1 / 4) * |A| := by
    change |(t - delta) ^ 2 *
        (∑ i : Fin 5, w i / (x i ^ 2 * (x i - t)))| ≤ _
    rw [Finset.mul_sum]
    calc
      |∑ i : Fin 5,
          (t - delta) ^ 2 * (w i / (x i ^ 2 * (x i - t)))| ≤
          ∑ i : Fin 5,
            |(t - delta) ^ 2 * (w i / (x i ^ 2 * (x i - t)))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 5,
          (1 / 4) * |delta| * (w i / x i ^ 2) := by
        exact Finset.sum_le_sum fun i _ ↦
          fiveNode_abs_returnTail_summand_le (hw i).le (hx i) (hxt i)
            htd (hrelative i)
      _ = (1 / 4) * |delta| * B := by
        change (∑ i : Fin 5, (1 / 4) * |delta| * (w i / x i ^ 2)) =
          (1 / 4) * |delta| * (∑ i : Fin 5, w i / x i ^ 2)
        rw [Finset.mul_sum]
      _ = (1 / 4) * |A| := by rw [← hdeltaAbsB]; ring
  have hnormal :=
    fiveNode_normalReturn_of_weight_formula hwplus hgap hgapPlus hreturn
  change fiveNodeReturnNormalization lam w *
      fiveNodeMomentNormal lam wplus thetaPlus =
    A + (t - 2 * delta) * B + (t - delta) ^ 2 * S at hnormal
  have hdiff :
      fiveNodeReturnNormalization lam w *
          fiveNodeMomentNormal lam wplus thetaPlus - A =
        (t - 2 * delta) * B + (t - delta) ^ 2 * S := by
    rw [hnormal]
    ring
  change |fiveNodeReturnNormalization lam w *
      fiveNodeMomentNormal lam wplus thetaPlus - A| ≤ (9 / 32) * |A|
  rw [hdiff]
  calc
    |(t - 2 * delta) * B + (t - delta) ^ 2 * S| ≤
        |(t - 2 * delta) * B| + |(t - delta) ^ 2 * S| :=
      abs_add_le _ _
    _ ≤ (1 / 32) * |A| + (1 / 4) * |A| :=
      add_le_add hlinear htail
    _ = (9 / 32) * |A| := by ring

/-- At relative displacement at most `1/32`, the reciprocal normal keeps its
strict sign under the exact five-node return. -/
theorem fiveNode_normalReturn_strict_sign
    {lam w wplus : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) (hwplus : ∀ i, 0 < wplus i)
    (hsumw : ∑ i : Fin 5, w i = 1)
    (hgap : ∀ i, lam i - fiveNodePivot lam w ≠ 0)
    (hgapPlus : ∀ i, lam i - fiveNodePivot lam wplus ≠ 0)
    (hreturn : ∀ i, wplus i = w i *
      (1 - fiveNodePivotDisplacement lam w /
        (lam i - fiveNodePivot lam w)) ^ 2 /
      fiveNodeReturnNormalization lam w)
    (hsmall : ∀ i,
      |fiveNodePivotDisplacement lam w /
        (lam i - fiveNodePivot lam w)| ≤ 1 / 32) :
    (0 < fiveNodeMomentNormal lam w (fiveNodePivot lam w) →
      0 < fiveNodeMomentNormal lam wplus (fiveNodePivot lam wplus)) ∧
    (fiveNodeMomentNormal lam w (fiveNodePivot lam w) < 0 →
      fiveNodeMomentNormal lam wplus (fiveNodePivot lam wplus) < 0) := by
  let A := fiveNodeMomentNormal lam w (fiveNodePivot lam w)
  let Aplus := fiveNodeMomentNormal lam wplus (fiveNodePivot lam wplus)
  let N := fiveNodeReturnNormalization lam w
  have hNpos : 0 < N := by
    dsimp [N]
    exact fiveNode_returnNormalization_pos hw hsumw
      (fun i ↦ (hsmall i).trans (by norm_num))
  have herr : |N * Aplus - A| ≤ (9 / 32) * |A| := by
    simpa [N, Aplus, A] using
      fiveNode_normalReturn_error_le_nine_thirtytwo
        hlam hw hwplus hgap hgapPlus hreturn hsmall
  constructor
  · intro hA
    have hlower := (abs_le.mp herr).1
    rw [abs_of_pos hA] at hlower
    have hprod : 0 < N * Aplus := by nlinarith
    rcases mul_pos_iff.mp hprod with h | h
    · exact h.2
    · exact (not_lt_of_ge hNpos.le h.1).elim
  · intro hA
    have hupper := (abs_le.mp herr).2
    rw [abs_of_neg hA] at hupper
    have hprod : N * Aplus < 0 := by nlinarith
    rcases mul_neg_iff.mp hprod with h | h
    · exact h.2
    · exact (not_lt_of_ge hNpos.le h.1).elim

end

end ProofProject
