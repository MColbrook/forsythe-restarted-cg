module

public import ProofProject.SixNodeActualCoordinateDerivative
public import ProofProject.SixNodeLinearizedReturn
public import ProofProject.SixNodeLocalFactorChart
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section


/-!
# The actual clean six-node first return jet

This file identifies the derivative of the actual two-block weight return in
the explicit `(H,K,U)` coordinates at a positive clean coprime fixed sheet.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

/-! ## The weight-side energy minimum -/

/-- The product of the two consecutive canonical cubics has weighted mean
equal to the current cubic energy. -/
theorem sixNode_weightProduct_mean
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i) :
    ∑ i : Fin 6, w i *
        threeStepWeightEval lam w (lam i) *
        threeStepWeightEval lam (threeStepWeightMap lam w) (lam i) =
      threeStepWeightEnergy lam w := by
  let a := generalMonicCoefficients 3 lam w
  let b := generalMonicCoefficients 3 lam (threeStepWeightMap lam w)
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have horth : ∀ j : Fin 3,
      ∑ i : Fin 6, w i * generalMonicEval 3 a (lam i) *
        lam i ^ (j : ℕ) = 0 := by
    intro j
    exact generalMonicCoefficients_orthogonal 3 lam w hdet j
  have hcross : ∑ i : Fin 6,
      w i * generalMonicEval 3 a (lam i) *
        lowerPolynomialEval (b - a) (lam i) = 0 :=
    generalMonic_orthogonal_lowerPolynomial horth (b - a)
  unfold threeStepWeightEnergy cubicMonicEnergy
  calc
    (∑ i : Fin 6, w i *
        threeStepWeightEval lam w (lam i) *
        threeStepWeightEval lam (threeStepWeightMap lam w) (lam i)) =
      (∑ i : Fin 6, w i * generalMonicEval 3 a (lam i) ^ 2) +
        ∑ i : Fin 6, w i * generalMonicEval 3 a (lam i) *
          lowerPolynomialEval (b - a) (lam i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hd := generalMonicEval_sub b a (lam i)
      change generalMonicEval 3 b (lam i) -
          generalMonicEval 3 a (lam i) =
        lowerPolynomialEval (b - a) (lam i) at hd
      simp only [threeStepWeightEval, a, b]
      rw [← hd]
      ring
    _ = ∑ i : Fin 6, w i * generalMonicEval 3 a (lam i) ^ 2 := by
      rw [hcross, add_zero]

/-- The squared product moment is the product of the two consecutive cubic
energies. -/
theorem sixNode_weightProduct_secondMoment
    {lam w : Fin 6 → ℝ}
    (hH : threeStepWeightEnergy lam w ≠ 0) :
    ∑ i : Fin 6, w i *
        (threeStepWeightEval lam w (lam i) *
          threeStepWeightEval lam (threeStepWeightMap lam w) (lam i)) ^ 2 =
      threeStepWeightEnergy lam w *
        threeStepWeightEnergy lam (threeStepWeightMap lam w) := by
  rw [show threeStepWeightEnergy lam (threeStepWeightMap lam w) =
      ∑ i : Fin 6, threeStepWeightMap lam w i *
        threeStepWeightEval lam (threeStepWeightMap lam w) (lam i) ^ 2 by
    rfl]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show threeStepWeightMap lam w i =
      w i * threeStepWeightEval lam w (lam i) ^ 2 /
        threeStepWeightEnergy lam w by rfl]
  field_simp [hH]

/-- On the positive regular probability chart, one squared-weight update
cannot decrease the canonical cubic energy. -/
theorem sixNode_threeStepWeightEnergy_le_next
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0) :
    threeStepWeightEnergy lam w ≤
      threeStepWeightEnergy lam (threeStepWeightMap lam w) := by
  let H := threeStepWeightEnergy lam w
  let J := threeStepWeightEnergy lam (threeStepWeightMap lam w)
  let q : Fin 6 → ℝ := fun i ↦
    threeStepWeightEval lam w (lam i) *
      threeStepWeightEval lam (threeStepWeightMap lam w) (lam i)
  have hHpos : 0 < H := by
    simpa [H] using sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hw₁ : ∀ i, 0 < threeStepWeightMap lam w i := fun i ↦
    threeStepWeightMap_pos (hw i) (heval i) hHpos
  have hJpos : 0 < J := by
    simpa [J] using
      sixNode_threeStepWeightEnergy_pos_of_positive hlam hw₁
  have hmean : ∑ i : Fin 6, w i * q i = H := by
    calc
      ∑ i : Fin 6, w i * q i =
          ∑ i : Fin 6, w i *
            threeStepWeightEval lam w (lam i) *
            threeStepWeightEval lam (threeStepWeightMap lam w) (lam i) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [q]
        ring
      _ = H := by
        simpa [H] using sixNode_weightProduct_mean hlam hw
  have hsecond : ∑ i : Fin 6, w i * q i ^ 2 = H * J := by
    simpa [q, H, J] using
      sixNode_weightProduct_secondMoment (lam := lam) (w := w) hHpos.ne'
  have hvariance : ∑ i : Fin 6, w i * (q i - J) ^ 2 =
      J * (J - H) := by
    rw [weighted_centered_sq_sum, hsecond, hmean, hsum]
    ring
  have hnonneg : 0 ≤ ∑ i : Fin 6, w i * (q i - J) ^ 2 := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (hw i).le (sq_nonneg _)
  rw [hvariance] at hnonneg
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hJpos).mp hnonneg)

/-- A positive fixed-sheet factorization is an exact two-block fixed point
of the squared-weight map. -/
theorem sixNode_threeStepWeightReturn_eq_of_positive_fixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    threeStepWeightReturn lam w = w := by
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have heval :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet hlam hw hfixed
  obtain ⟨hHnext, -, -⟩ :=
    sixNode_explicit_fixedSheet_base_coordinates hlam hw hfixed
  funext i
  have hprod := sixNode_product_at_nodes_of_fixedSheet hfixed i
  unfold threeStepWeightReturn
  change (w i * threeStepWeightEval lam w (lam i) ^ 2 /
      threeStepWeightEnergy lam w *
        threeStepWeightEval lam (threeStepWeightMap lam w) (lam i) ^ 2 /
      threeStepWeightEnergy lam (threeStepWeightMap lam w)) = w i
  rw [hHnext]
  simp only [← sixNodeCanonicalCubic_eval] at heval ⊢
  field_simp [hHpos.ne']
  calc
    w i * (sixNodeCanonicalCubic lam w).eval (lam i) ^ 2 *
          (sixNodeCanonicalCubic lam
            (threeStepWeightMap lam w)).eval (lam i) ^ 2 =
        w i * ((sixNodeCanonicalCubic lam w).eval (lam i) *
          (sixNodeCanonicalCubic lam
            (threeStepWeightMap lam w)).eval (lam i)) ^ 2 := by ring
    _ = w i * threeStepWeightEnergy lam w ^ 2 := by rw [hprod]

/-- At the odd phase the same fixed sheet is obtained with the cubic factors
reversed. -/
theorem sixNode_reversed_fixedSheet_of_positive_fixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    sixNodeCanonicalCubic lam (threeStepWeightMap lam w) *
          sixNodeCanonicalCubic lam
            (threeStepWeightMap lam (threeStepWeightMap lam w)) =
      sixNodeNodalPolynomial lam +
        Polynomial.C
          (threeStepWeightEnergy lam (threeStepWeightMap lam w)) := by
  have hreturn :=
    sixNode_threeStepWeightReturn_eq_of_positive_fixedSheet hlam hw hfixed
  obtain ⟨hHnext, -, -⟩ :=
    sixNode_explicit_fixedSheet_base_coordinates hlam hw hfixed
  unfold threeStepWeightReturn at hreturn
  rw [hreturn, hHnext]
  simpa [mul_comm] using hfixed

/-- The odd fixed-sheet weight is positive. -/
theorem sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    ∀ i, 0 < threeStepWeightMap lam w i := by
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have heval :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet hlam hw hfixed
  exact fun i ↦ threeStepWeightMap_pos (hw i) (heval i) hHpos

/-- The lower-degree cubic variation remains orthogonal to the current
canonical cubic. -/
theorem sixNode_cubicDirectionalVariation_cross_sum_zero
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i) :
    ∑ i : Fin 6, w i * (sixNodeCanonicalCubic lam w).eval (lam i) *
        (sixNodeCubicDirectionalVariation
          (sixNodeCanonicalCubic lam) w z).eval (lam i) = 0 := by
  let a := generalMonicCoefficients 3 lam w
  let da : Fin 3 → ℝ := fun j ↦
    (fderiv ℝ (fun v ↦ (sixNodeCanonicalCubic lam v).coeff (j : ℕ)) w) z
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have horth : ∀ j : Fin 3,
      ∑ i : Fin 6, w i * generalMonicEval 3 a (lam i) *
        lam i ^ (j : ℕ) = 0 := by
    intro j
    exact generalMonicCoefficients_orthogonal 3 lam w hdet j
  have hlower := generalMonic_orthogonal_lowerPolynomial horth da
  have hPeval (t : ℝ) :
      (sixNodeCanonicalCubic lam w).eval t = generalMonicEval 3 a t := by
    simp [a, sixNodeCanonicalCubic_eval, threeStepWeightEval]
  have hdEval (t : ℝ) :
      (sixNodeCubicDirectionalVariation
        (sixNodeCanonicalCubic lam) w z).eval t =
          lowerPolynomialEval da t := by
    simp [sixNodeCubicDirectionalVariation, da, lowerPolynomialEval,
      Fin.sum_univ_three]
    ring
  simpa only [hPeval, hdEval] using hlower

/-- Directional derivative of the canonical cubic energy.  Orthogonality
kills the coefficient-variation cross term, leaving only the weight
variation. -/
theorem sixNode_threeStepWeightEnergy_fderiv_apply
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i) :
    (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam v) w) z =
      ∑ i : Fin 6, z i * (sixNodeCanonicalCubic lam w).eval (lam i) ^ 2 := by
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have hmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree
        (sixNodeCanonicalCubic lam (sixNodeAffineWeightLine w z s)) 3 :=
    Filter.Eventually.of_forall fun _ ↦
      sixNodeCanonicalCubic_isMonicOfDegree lam _
  have hPdiff (j : Fin 3) : DifferentiableAt ℝ
      (fun v ↦ (sixNodeCanonicalCubic lam v).coeff (j : ℕ)) w :=
    (contDiffAt_sixNodeCanonicalCubic_coeff hdet j).differentiableAt (by simp)
  have hterm (i : Fin 6) := by
    have hp := hasDerivAt_monicCubicFamily_eval_alongLine
      hmono hPdiff (lam i)
    exact (hasDerivAt_sixNodeAffineWeightLine_apply w z i).mul (hp.pow 2)
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 6)))
    (fun i _ ↦ hterm i)
  have hHdiff : DifferentiableAt ℝ
      (fun v ↦ threeStepWeightEnergy lam v) w :=
    (contDiffAt_threeStepWeightEnergy lam hdet).differentiableAt (by simp)
  have hactual :=
    DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      (z := z) hHdiff
  have hfunEq :
      (fun s ↦ threeStepWeightEnergy lam
        (sixNodeAffineWeightLine w z s)) =ᶠ[nhds 0]
      (∑ i : Fin 6, (fun s ↦ sixNodeAffineWeightLine w z s i) *
        (fun s ↦ (sixNodeCanonicalCubic lam
          (sixNodeAffineWeightLine w z s)).eval (lam i)) ^ 2) := by
    filter_upwards [] with s
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply]
    unfold threeStepWeightEnergy cubicMonicEnergy
    apply Finset.sum_congr rfl
    intro i _
    rw [sixNodeCanonicalCubic_eval]
    rfl
  have hsum' := hsum.congr_of_eventuallyEq hfunEq
  have hderiv := hactual.unique hsum'
  simp only [sixNodeAffineWeightLine_zero, Pi.pow_apply] at hderiv
  rw [Finset.sum_add_distrib] at hderiv
  have hderiv' :
      (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam v) w) z =
        (∑ i : Fin 6, z i * (sixNodeCanonicalCubic lam w).eval (lam i) ^ 2) +
        ∑ i : Fin 6, w i *
          (2 * (sixNodeCanonicalCubic lam w).eval (lam i) *
            (sixNodeCubicDirectionalVariation
              (sixNodeCanonicalCubic lam) w z).eval (lam i)) := by
    simpa using hderiv
  have hcross :=
    sixNode_cubicDirectionalVariation_cross_sum_zero hlam hw (z := z)
  have hcrossScaled :
      ∑ i : Fin 6, w i *
        (2 * (sixNodeCanonicalCubic lam w).eval (lam i) *
          (sixNodeCubicDirectionalVariation
            (sixNodeCanonicalCubic lam) w z).eval (lam i)) = 0 := by
    calc
      _ = 2 * (∑ i : Fin 6, w i *
          (sixNodeCanonicalCubic lam w).eval (lam i) *
          (sixNodeCubicDirectionalVariation
            (sixNodeCanonicalCubic lam) w z).eval (lam i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [hcross]; ring
  rw [hcrossScaled, add_zero] at hderiv'
  exact hderiv'

/-- Coefficientwise derivative of one regular squared-weight update. -/
theorem sixNode_threeStepWeightMap_fderiv_apply
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (i : Fin 6) :
    (fderiv ℝ (threeStepWeightMap lam) w z) i =
      (z i * (sixNodeCanonicalCubic lam w).eval (lam i) ^ 2 +
          2 * w i * (sixNodeCanonicalCubic lam w).eval (lam i) *
            (sixNodeCubicDirectionalVariation
              (sixNodeCanonicalCubic lam) w z).eval (lam i)) /
          threeStepWeightEnergy lam w -
        w i * (sixNodeCanonicalCubic lam w).eval (lam i) ^ 2 *
          (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam v) w) z /
          threeStepWeightEnergy lam w ^ 2 := by
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree
        (sixNodeCanonicalCubic lam (sixNodeAffineWeightLine w z s)) 3 :=
    Filter.Eventually.of_forall fun _ ↦
      sixNodeCanonicalCubic_isMonicOfDegree lam _
  have hPdiff (j : Fin 3) : DifferentiableAt ℝ
      (fun v ↦ (sixNodeCanonicalCubic lam v).coeff (j : ℕ)) w :=
    (contDiffAt_sixNodeCanonicalCubic_coeff hdet j).differentiableAt (by simp)
  have hp := hasDerivAt_monicCubicFamily_eval_alongLine
    hmono hPdiff (lam i)
  have hnum :=
    (hasDerivAt_sixNodeAffineWeightLine_apply w z i).mul (hp.pow 2)
  have hHdiff : DifferentiableAt ℝ
      (fun v ↦ threeStepWeightEnergy lam v) w :=
    (contDiffAt_threeStepWeightEnergy lam hdet).differentiableAt (by simp)
  have hHline :=
    DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      (z := z) hHdiff
  have hquot := hnum.div hHline (by simpa using hHpos.ne')
  have hmapdiff : DifferentiableAt ℝ (threeStepWeightMap lam) w :=
    (contDiffAt_threeStepWeightMap lam hdet hHpos.ne').differentiableAt (by simp)
  have hscalarDiff : DifferentiableAt ℝ
      (fun v ↦ threeStepWeightMap lam v i) w :=
    by
      change DifferentiableAt ℝ
        ((fun v : Fin 6 → ℝ ↦ v i) ∘ threeStepWeightMap lam) w
      exact (differentiableAt_apply i _).comp w hmapdiff
  have hactual :=
    DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      (z := z) hscalarDiff
  have hfunEq :
      (fun s ↦ threeStepWeightMap lam
        (sixNodeAffineWeightLine w z s) i) =ᶠ[nhds 0]
      ((fun s ↦ sixNodeAffineWeightLine w z s i) *
        (fun s ↦ (sixNodeCanonicalCubic lam
          (sixNodeAffineWeightLine w z s)).eval (lam i)) ^ 2 /
        fun s ↦ threeStepWeightEnergy lam
          (sixNodeAffineWeightLine w z s)) := by
    filter_upwards [] with s
    simp [threeStepWeightMap, sixNodeCanonicalCubic_eval]
  have hquot' := hquot.congr_of_eventuallyEq hfunEq
  have hderiv := hactual.unique hquot'
  have happly :
      (fderiv ℝ (fun v ↦ threeStepWeightMap lam v i) w) z =
        (fderiv ℝ (threeStepWeightMap lam) w z) i := by
    have happ := congrArg (fun L ↦ L z) (fderiv_apply hmapdiff i)
    simpa using happ
  rw [happly] at hderiv
  simp only [sixNodeAffineWeightLine_zero, Pi.pow_apply, Pi.mul_apply] at hderiv
  convert hderiv using 1 <;> field_simp [hHpos.ne'] <;> ring

end

end ProofProject
