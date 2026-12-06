module

public import ProofProject.FiveNodeSignBounds

@[expose] public section


/-!
# Variable small-displacement bound for the five-node normal return

The fixed `1 / 32` estimate in `FiveNodeSignBounds` is enough for exact
one-crossing. A geometrically perturbed orbit needs the sharper fact that
the relative normal-return error tends to zero with the relative pivot
displacement. This module gives that variable version on the conservative
range `eps ≤ 1 / 8`.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

/-- Variable version of the scalar return-tail estimate. -/
theorem fiveNode_abs_returnTail_summand_le_eight_mul
    {weight x t delta eps : ℝ} (hweight : 0 ≤ weight)
    (hx : x ≠ 0) (hxt : x - t ≠ 0)
    (heps : 0 ≤ eps)
    (htd : |t - delta| ≤ 2 * |delta|)
    (hrelative : |delta / (x - t)| ≤ 2 * eps) :
    |(t - delta) ^ 2 * (weight / (x ^ 2 * (x - t)))| ≤
      (8 * eps) * |delta| * (weight / x ^ 2) := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hxtAbs : 0 < |x - t| := abs_pos.mpr hxt
  have hq : 0 ≤ weight / x ^ 2 := div_nonneg hweight hx2.le
  have htdSq : |t - delta| ^ 2 ≤ 4 * |delta| ^ 2 := by
    nlinarith [abs_nonneg (t - delta), abs_nonneg delta,
      sq_nonneg (2 * |delta| - |t - delta|)]
  have hrelative' : |delta| / |x - t| ≤ 2 * eps := by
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
    _ ≤ (4 * |delta| * (weight / x ^ 2)) * (2 * eps) :=
      mul_le_mul_of_nonneg_left hrelative'
        (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg delta)) hq)
    _ = (8 * eps) * |delta| * (weight / x ^ 2) := by ring

/-- If the relative pivot displacement is at most `eps ≤ 1/8`, then the
normal return differs from the identity by at most `9 eps`, after the exact
positive normalization. -/
theorem fiveNode_normalReturn_error_le_nine_mul
    {lam w wplus : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) (hwplus : ∀ i, 0 < wplus i)
    (hgap : ∀ i, lam i - fiveNodePivot lam w ≠ 0)
    (hgapPlus : ∀ i, lam i - fiveNodePivot lam wplus ≠ 0)
    (hreturn : ∀ i, wplus i = w i *
      (1 - fiveNodePivotDisplacement lam w /
        (lam i - fiveNodePivot lam w)) ^ 2 /
      fiveNodeReturnNormalization lam w)
    {eps : ℝ} (heps0 : 0 ≤ eps) (heps : eps ≤ 1 / 8)
    (hsmall : ∀ i,
      |fiveNodePivotDisplacement lam w /
        (lam i - fiveNodePivot lam w)| ≤ eps) :
    |fiveNodeReturnNormalization lam w *
          fiveNodeMomentNormal lam wplus (fiveNodePivot lam wplus) -
        fiveNodeMomentNormal lam w (fiveNodePivot lam w)| ≤
      (9 * eps) *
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
      (Finset.single_le_sum (fun i _ ↦ (hBterm i).le)
        (Finset.mem_univ 0))
  have hdelta : delta = A / B := rfl
  have hdeltaAbsB : |delta| * B = |A| := by
    rw [hdelta, abs_div, abs_of_pos hBpos]
    field_simp [hBpos.ne']
  have htError : |t - 2 * delta| ≤ eps * |delta| := by
    simpa [t, delta, theta, thetaPlus] using
      (fiveNode_abs_returnedPivotIncrement_sub_two_displacement_le
        hlam hw hwplus hgap hBpos.ne' hreturn
        (eps := eps) (heps.trans (by norm_num)) hsmall)
  have htd : |t - delta| ≤ 2 * |delta| := by
    calc
      |t - delta| = |(t - 2 * delta) + delta| := by ring_nf
      _ ≤ |t - 2 * delta| + |delta| := abs_add_le _ _
      _ ≤ eps * |delta| + |delta| :=
        add_le_add htError (le_refl _)
      _ ≤ 2 * |delta| := by
        have heps1 : eps ≤ 1 := heps.trans (by norm_num)
        nlinarith [abs_nonneg delta]
  have htRatio (i : Fin 5) : |t / x i| ≤ 1 / 2 := by
    have hxAbs : 0 < |x i| := abs_pos.mpr (hx i)
    have herrorDiv :
        |(t - 2 * delta) / x i| ≤
          eps * |delta / x i| := by
      rw [abs_div, abs_div]
      calc
        |t - 2 * delta| / |x i| ≤
            (eps * |delta|) / |x i| :=
          div_le_div_of_nonneg_right htError hxAbs.le
        _ = eps * (|delta| / |x i|) := by ring
    have htDecomp :
        t / x i = (t - 2 * delta) / x i + 2 * (delta / x i) := by
      field_simp [hx i]
      ring
    rw [htDecomp]
    calc
      |(t - 2 * delta) / x i + 2 * (delta / x i)| ≤
          |(t - 2 * delta) / x i| + |2 * (delta / x i)| :=
        abs_add_le _ _
      _ ≤ eps * |delta / x i| + 2 * |delta / x i| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact add_le_add herrorDiv (le_refl _)
      _ ≤ 1 / 2 := by
        have hr := hsmall i
        nlinarith [abs_nonneg (delta / x i)]
  have hrelative (i : Fin 5) :
      |delta / (x i - t)| ≤ 2 * eps := by
    have heq : delta / (x i - t) =
        (delta / x i) / (1 - t / x i) := by
      field_simp [hx i, hxt i]
    rw [heq]
    exact (fiveNode_abs_div_one_sub_le_two_abs (htRatio i)).trans
      (mul_le_mul_of_nonneg_left (hsmall i) (by norm_num))
  have hlinear : |(t - 2 * delta) * B| ≤ eps * |A| := by
    rw [abs_mul, abs_of_pos hBpos]
    calc
      |t - 2 * delta| * B ≤ (eps * |delta|) * B :=
        mul_le_mul_of_nonneg_right htError hBpos.le
      _ = eps * |A| := by rw [← hdeltaAbsB]; ring
  have htail : |(t - delta) ^ 2 * S| ≤
      (8 * eps) * |A| := by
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
          (8 * eps) * |delta| * (w i / x i ^ 2) := by
        exact Finset.sum_le_sum fun i _ ↦
          fiveNode_abs_returnTail_summand_le_eight_mul
            (hw i).le (hx i) (hxt i) heps0 htd (hrelative i)
      _ = (8 * eps) * |delta| * B := by
        change (∑ i : Fin 5,
          (8 * eps) * |delta| * (w i / x i ^ 2)) =
            (8 * eps) * |delta| * (∑ i : Fin 5, w i / x i ^ 2)
        rw [Finset.mul_sum]
      _ = (8 * eps) * |A| := by rw [← hdeltaAbsB]; ring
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
      fiveNodeMomentNormal lam wplus thetaPlus - A| ≤
        (9 * eps) * |A|
  rw [hdiff]
  calc
    |(t - 2 * delta) * B + (t - delta) ^ 2 * S| ≤
        |(t - 2 * delta) * B| + |(t - delta) ^ 2 * S| :=
      abs_add_le _ _
    _ ≤ eps * |A| + (8 * eps) * |A| :=
      add_le_add hlinear htail
    _ = (9 * eps) * |A| := by ring

/-- The scalar multiplier carrying the reciprocal normal through one exact
five-node return.  The value at a zero normal is its continuous target `1`.
-/
def fiveNodeNormalReturnMultiplier
    (lam w wplus : Fin 5 → ℝ) : ℝ :=
  let A := fiveNodeMomentNormal lam w (fiveNodePivot lam w)
  let Aplus := fiveNodeMomentNormal lam wplus (fiveNodePivot lam wplus)
  if A = 0 then 1 else Aplus / A

/-- The multiplier definition gives an exact scalar recurrence, including
the zero-normal case. -/
theorem fiveNodeNormalReturnMultiplier_mul_normal
    (lam w wplus : Fin 5 → ℝ)
    (hzero : fiveNodeMomentNormal lam w (fiveNodePivot lam w) = 0 →
      fiveNodeMomentNormal lam wplus (fiveNodePivot lam wplus) = 0) :
    fiveNodeNormalReturnMultiplier lam w wplus *
        fiveNodeMomentNormal lam w (fiveNodePivot lam w) =
      fiveNodeMomentNormal lam wplus (fiveNodePivot lam wplus) := by
  let A := fiveNodeMomentNormal lam w (fiveNodePivot lam w)
  let Aplus := fiveNodeMomentNormal lam wplus (fiveNodePivot lam wplus)
  by_cases hA : A = 0
  · simp [fiveNodeNormalReturnMultiplier, A, Aplus, hA, hzero hA]
  · simp [fiveNodeNormalReturnMultiplier, A, Aplus, hA]

/-- The variable return estimate controls the normalized multiplier itself.
-/
theorem fiveNode_abs_normalization_mul_normalReturnMultiplier_sub_one_le
    {lam w wplus : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) (hwplus : ∀ i, 0 < wplus i)
    (hgap : ∀ i, lam i - fiveNodePivot lam w ≠ 0)
    (hgapPlus : ∀ i, lam i - fiveNodePivot lam wplus ≠ 0)
    (hreturn : ∀ i, wplus i = w i *
      (1 - fiveNodePivotDisplacement lam w /
        (lam i - fiveNodePivot lam w)) ^ 2 /
      fiveNodeReturnNormalization lam w)
    {eps : ℝ} (heps0 : 0 ≤ eps) (heps : eps ≤ 1 / 8)
    (hsmall : ∀ i,
      |fiveNodePivotDisplacement lam w /
        (lam i - fiveNodePivot lam w)| ≤ eps) :
    |fiveNodeReturnNormalization lam w *
        fiveNodeNormalReturnMultiplier lam w wplus - 1| ≤ 9 * eps := by
  let A := fiveNodeMomentNormal lam w (fiveNodePivot lam w)
  let Aplus := fiveNodeMomentNormal lam wplus (fiveNodePivot lam wplus)
  let N := fiveNodeReturnNormalization lam w
  by_cases hA : A = 0
  · have hN : N = 1 := by
      simp [N, fiveNodeReturnNormalization, fiveNodePivotDisplacement,
        A, hA]
    simp [fiveNodeNormalReturnMultiplier, A, Aplus, hA, N, hN, heps0]
  · have herr := fiveNode_normalReturn_error_le_nine_mul
      hlam hw hwplus hgap hgapPlus hreturn heps0 heps hsmall
    have hAabs : 0 < |A| := abs_pos.mpr hA
    have heq :
        |N * fiveNodeNormalReturnMultiplier lam w wplus - 1| =
          |N * Aplus - A| / |A| := by
      simp only [fiveNodeNormalReturnMultiplier, A, hA, if_false]
      change |N * (Aplus / A) - 1| = |N * Aplus - A| / |A|
      rw [show N * (Aplus / A) - 1 = (N * Aplus - A) / A by
        field_simp [hA]]
      exact abs_div _ _
    rw [heq]
    apply (div_le_iff₀ hAabs).2
    change |N * Aplus - A| ≤ 9 * eps * |A|
    simpa [N, Aplus, A] using herr

/-- Along an exact-return sequence whose relative displacement tends to
zero, the scalar normal multiplier tends to one. -/
theorem tendsto_fiveNodeNormalReturnMultiplier_one
    {w wplus : ℕ → Fin 5 → ℝ} {lam : Fin 5 → ℝ}
    (hlam : Function.Injective lam)
    (hw : ∀ n i, 0 < w n i) (hwplus : ∀ n i, 0 < wplus n i)
    (hgap : ∀ n i, lam i - fiveNodePivot lam (w n) ≠ 0)
    (hgapPlus : ∀ n i, lam i - fiveNodePivot lam (wplus n) ≠ 0)
    (hreturn : ∀ n i, wplus n i = w n i *
      (1 - fiveNodePivotDisplacement lam (w n) /
        (lam i - fiveNodePivot lam (w n))) ^ 2 /
      fiveNodeReturnNormalization lam (w n))
    (hsmall : ∀ eps : ℝ, 0 < eps → ∀ᶠ n in Filter.atTop,
      ∀ i,
        |fiveNodePivotDisplacement lam (w n) /
          (lam i - fiveNodePivot lam (w n))| ≤ eps)
    (hnormalization : Filter.Tendsto
      (fun n ↦ fiveNodeReturnNormalization lam (w n))
      Filter.atTop (nhds 1)) :
    Filter.Tendsto
      (fun n ↦ fiveNodeNormalReturnMultiplier lam (w n) (wplus n))
      Filter.atTop (nhds 1) := by
  let N : ℕ → ℝ := fun n ↦ fiveNodeReturnNormalization lam (w n)
  let M : ℕ → ℝ := fun n ↦
    fiveNodeNormalReturnMultiplier lam (w n) (wplus n)
  have hNM : Filter.Tendsto (fun n ↦ N n * M n)
      Filter.atTop (nhds 1) := by
    apply Metric.tendsto_atTop.mpr
    intro epsilon hepsilon
    let eps : ℝ := min (epsilon / 18) (1 / 8)
    have heps0 : 0 < eps := lt_min
      (div_pos hepsilon (by norm_num)) (by norm_num)
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hsmall eps heps0)
    refine ⟨N₀, fun n hnN ↦ ?_⟩
    have hn := hN₀ n hnN
    have hb :=
      fiveNode_abs_normalization_mul_normalReturnMultiplier_sub_one_le
        hlam (hw n) (hwplus n) (hgap n) (hgapPlus n)
          (hreturn n) heps0.le (min_le_right _ _) hn
    change dist (N n * M n) 1 < epsilon
    rw [Real.dist_eq]
    calc
      |N n * M n - 1| ≤ 9 * eps := by simpa [N, M] using hb
      _ < epsilon := by
        have hepsLe : eps ≤ epsilon / 18 := min_le_left _ _
        nlinarith
  have hquot := hNM.div hnormalization (by norm_num : (1 : ℝ) ≠ 0)
  have heq :
      ((fun n ↦ N n * M n) /
          fun n ↦ fiveNodeReturnNormalization lam (w n)) =ᶠ[Filter.atTop]
        M := by
    filter_upwards
      [hnormalization.eventually_ne (by norm_num : (1 : ℝ) ≠ 0)]
        with n hn
    dsimp [N, M]
    field_simp [hn]
  have ht := hquot.congr' heq
  simpa [M] using ht

end

end ProofProject
