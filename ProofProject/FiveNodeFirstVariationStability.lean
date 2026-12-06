module

public import ProofProject.FiveNodeMultiplierFirstJetCancellation
public import ProofProject.FiveNodeCompletionCoefficientPointFaceQuadratic

@[expose] public section


/-!
# Stability of the five-node product first variation

The first variation is linear in the two lower-cubic
coefficient displacements and in the scalar displacement. This module gives
explicit point-evaluation bounds for changing those displacements. They are
the bridge from the actual multiplier coefficient point to the exact
five-node face coefficient point.
-/

namespace ProofProject

noncomputable section

open Polynomial
open Filter

/-- Evaluation of a lower-cubic variation is controlled by the coefficient
sup norm. -/
theorem abs_monicCubicLowerVariationEval_le_stability
    (d : Fin 3 → ℝ) (t : ℝ) :
    |monicCubicLowerVariationEval d t| ≤
      (1 + |t| + |t| ^ 2) * ‖d‖ := by
  have hd (i : Fin 3) : |d i| ≤ ‖d‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm d i
  unfold monicCubicLowerVariationEval
  calc
    |(d 2 * t ^ 2 + d 1 * t) + d 0| ≤
        |d 2 * t ^ 2 + d 1 * t| + |d 0| := abs_add_le _ _
    _ ≤ |d 2 * t ^ 2| + |d 1 * t| + |d 0| := by
      linarith [abs_add_le (d 2 * t ^ 2) (d 1 * t)]
    _ = |d 2| * |t| ^ 2 + |d 1| * |t| + |d 0| := by
      rw [abs_mul, abs_pow, abs_mul]
    _ ≤ ‖d‖ * |t| ^ 2 + ‖d‖ * |t| + ‖d‖ := by
      exact add_le_add
        (add_le_add
          (mul_le_mul_of_nonneg_right (hd 2) (sq_nonneg |t|))
          (mul_le_mul_of_nonneg_right (hd 1) (abs_nonneg t)))
        (hd 0)
    _ = (1 + |t| + |t| ^ 2) * ‖d‖ := by ring

/-- Derivative evaluation of a lower-cubic variation has the corresponding
explicit coefficient bound. -/
theorem abs_monicCubicLowerVariation_derivative_eval_le_stability
    (d : Fin 3 → ℝ) (t : ℝ) :
    |(monicCubicLowerVariationPolynomial d).derivative.eval t| ≤
      (1 + 2 * |t|) * ‖d‖ := by
  have hd (i : Fin 3) : |d i| ≤ ‖d‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm d i
  have heval :
      (monicCubicLowerVariationPolynomial d).derivative.eval t =
        2 * d 2 * t + d 1 := by
    simp [monicCubicLowerVariationPolynomial, Fin.sum_univ_succ]
    ring
  rw [heval]
  calc
    |2 * d 2 * t + d 1| ≤ |2 * d 2 * t| + |d 1| := abs_add_le _ _
    _ = 2 * |t| * |d 2| + |d 1| := by
      rw [abs_mul, abs_mul]
      norm_num
      ring
    _ ≤ 2 * |t| * ‖d‖ + ‖d‖ := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hd 2)
          (mul_nonneg (by norm_num) (abs_nonneg t)))
        (hd 1)
    _ = (1 + 2 * |t|) * ‖d‖ := by ring

/-- A change in the three displacement blocks changes the distinct
first-variation evaluation by at most an explicit multiple of their product
sup norm. -/
theorem abs_fiveNodeCoefficientProductFirstVariation_eval_sub_le
    (a b da db ea eb : Fin 3 → ℝ) (dx ex t : ℝ) :
    |(fiveNodeCoefficientProductFirstVariationPolynomial
          a b da db dx).eval t -
        (fiveNodeCoefficientProductFirstVariationPolynomial
          a b ea eb ex).eval t| ≤
      ((1 + |t| + |t| ^ 2) *
          (|monicCubicCoefficientEval b t| +
            |monicCubicCoefficientEval a t|) + 1) *
        max (max ‖da - ea‖ ‖db - eb‖) |dx - ex| := by
  let C0 := 1 + |t| + |t| ^ 2
  let M := max (max ‖da - ea‖ ‖db - eb‖) |dx - ex|
  have hC0 : 0 ≤ C0 := by dsimp only [C0]; positivity
  have hda : ‖da - ea‖ ≤ M :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hdb : ‖db - eb‖ ≤ M :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hdx : |dx - ex| ≤ M := le_max_right _ _
  have hdaEval :=
    abs_monicCubicLowerVariationEval_le_stability (da - ea) t
  have hdbEval :=
    abs_monicCubicLowerVariationEval_le_stability (db - eb) t
  have heq :
      (fiveNodeCoefficientProductFirstVariationPolynomial
            a b da db dx).eval t -
          (fiveNodeCoefficientProductFirstVariationPolynomial
            a b ea eb ex).eval t =
        monicCubicLowerVariationEval (da - ea) t *
            monicCubicCoefficientEval b t +
          monicCubicCoefficientEval a t *
            monicCubicLowerVariationEval (db - eb) t -
          (dx - ex) := by
    simp only [fiveNodeCoefficientProductFirstVariationPolynomial_eval]
    unfold monicCubicLowerVariationEval
    simp only [Pi.sub_apply]
    ring
  rw [heq]
  calc
    |monicCubicLowerVariationEval (da - ea) t *
          monicCubicCoefficientEval b t +
        monicCubicCoefficientEval a t *
          monicCubicLowerVariationEval (db - eb) t -
        (dx - ex)| ≤
      |monicCubicLowerVariationEval (da - ea) t| *
          |monicCubicCoefficientEval b t| +
        |monicCubicCoefficientEval a t| *
          |monicCubicLowerVariationEval (db - eb) t| +
        |dx - ex| := by
      have hsum := abs_add_le
        (monicCubicLowerVariationEval (da - ea) t *
          monicCubicCoefficientEval b t)
        (monicCubicCoefficientEval a t *
          monicCubicLowerVariationEval (db - eb) t)
      have hsub := abs_sub
        (monicCubicLowerVariationEval (da - ea) t *
            monicCubicCoefficientEval b t +
          monicCubicCoefficientEval a t *
            monicCubicLowerVariationEval (db - eb) t)
        (dx - ex)
      simpa only [abs_mul] using hsub.trans (add_le_add hsum le_rfl)
    _ ≤ (C0 * M) * |monicCubicCoefficientEval b t| +
          |monicCubicCoefficientEval a t| * (C0 * M) + M := by
      apply add_le_add
      · apply add_le_add
        · exact mul_le_mul_of_nonneg_right
            (hdaEval.trans (mul_le_mul_of_nonneg_left hda hC0))
            (abs_nonneg _)
        · exact mul_le_mul_of_nonneg_left
            (hdbEval.trans (mul_le_mul_of_nonneg_left hdb hC0))
            (abs_nonneg _)
      · exact hdx
    _ = ((1 + |t| + |t| ^ 2) *
          (|monicCubicCoefficientEval b t| +
            |monicCubicCoefficientEval a t|) + 1) * M := by
      dsimp only [C0]
      ring

/-- The analogous stability estimate for the confluent derivative
evaluation.  The scalar displacement has no contribution after
differentiation, but retaining it in the common product norm makes this
lemma directly compatible with `FiveNodeMultiplierCoefficientPoint`. -/
theorem abs_fiveNodeCoefficientProductFirstVariation_derivative_eval_sub_le
    (a b da db ea eb : Fin 3 → ℝ) (dx ex t : ℝ) :
    |(fiveNodeCoefficientProductFirstVariationPolynomial
          a b da db dx).derivative.eval t -
        (fiveNodeCoefficientProductFirstVariationPolynomial
          a b ea eb ex).derivative.eval t| ≤
      ((1 + 2 * |t|) *
            (|(generalMonicPolynomial 3 b).eval t| +
              |(generalMonicPolynomial 3 a).eval t|) +
          (1 + |t| + |t| ^ 2) *
            (|(generalMonicPolynomial 3 b).derivative.eval t| +
              |(generalMonicPolynomial 3 a).derivative.eval t|)) *
        max (max ‖da - ea‖ ‖db - eb‖) |dx - ex| := by
  let C0 := 1 + |t| + |t| ^ 2
  let C1 := 1 + 2 * |t|
  let M := max (max ‖da - ea‖ ‖db - eb‖) |dx - ex|
  have hC0 : 0 ≤ C0 := by dsimp only [C0]; positivity
  have hC1 : 0 ≤ C1 := by dsimp only [C1]; positivity
  have hda : ‖da - ea‖ ≤ M :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hdb : ‖db - eb‖ ≤ M :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hda0 :=
    abs_monicCubicLowerVariationEval_le_stability (da - ea) t
  have hdb0 :=
    abs_monicCubicLowerVariationEval_le_stability (db - eb) t
  have hda1 :=
    abs_monicCubicLowerVariation_derivative_eval_le_stability (da - ea) t
  have hdb1 :=
    abs_monicCubicLowerVariation_derivative_eval_le_stability (db - eb) t
  have hform (d e : Fin 3 → ℝ) (x : ℝ) :
      (fiveNodeCoefficientProductFirstVariationPolynomial
          a b d e x).derivative.eval t =
        (monicCubicLowerVariationPolynomial d).derivative.eval t *
            (generalMonicPolynomial 3 b).eval t +
          monicCubicLowerVariationEval d t *
            (generalMonicPolynomial 3 b).derivative.eval t +
          (generalMonicPolynomial 3 a).derivative.eval t *
            monicCubicLowerVariationEval e t +
          (generalMonicPolynomial 3 a).eval t *
            (monicCubicLowerVariationPolynomial e).derivative.eval t := by
    simp [fiveNodeCoefficientProductFirstVariationPolynomial,
      monicCubicLowerVariationPolynomial_eval]
    ring
  rw [hform da db dx, hform ea eb ex]
  have heq :
      ((monicCubicLowerVariationPolynomial da).derivative.eval t *
            (generalMonicPolynomial 3 b).eval t +
          monicCubicLowerVariationEval da t *
            (generalMonicPolynomial 3 b).derivative.eval t +
          (generalMonicPolynomial 3 a).derivative.eval t *
            monicCubicLowerVariationEval db t +
          (generalMonicPolynomial 3 a).eval t *
            (monicCubicLowerVariationPolynomial db).derivative.eval t) -
        ((monicCubicLowerVariationPolynomial ea).derivative.eval t *
            (generalMonicPolynomial 3 b).eval t +
          monicCubicLowerVariationEval ea t *
            (generalMonicPolynomial 3 b).derivative.eval t +
          (generalMonicPolynomial 3 a).derivative.eval t *
            monicCubicLowerVariationEval eb t +
          (generalMonicPolynomial 3 a).eval t *
            (monicCubicLowerVariationPolynomial eb).derivative.eval t) =
        (monicCubicLowerVariationPolynomial (da - ea)).derivative.eval t *
            (generalMonicPolynomial 3 b).eval t +
          monicCubicLowerVariationEval (da - ea) t *
            (generalMonicPolynomial 3 b).derivative.eval t +
          (generalMonicPolynomial 3 a).derivative.eval t *
            monicCubicLowerVariationEval (db - eb) t +
          (generalMonicPolynomial 3 a).eval t *
            (monicCubicLowerVariationPolynomial (db - eb)).derivative.eval t := by
    unfold monicCubicLowerVariationEval
    simp [monicCubicLowerVariationPolynomial, Fin.sum_univ_succ]
    ring
  rw [heq]
  let T1 := (monicCubicLowerVariationPolynomial (da - ea)).derivative.eval t *
      (generalMonicPolynomial 3 b).eval t
  let T2 := monicCubicLowerVariationEval (da - ea) t *
      (generalMonicPolynomial 3 b).derivative.eval t
  let T3 := (generalMonicPolynomial 3 a).derivative.eval t *
      monicCubicLowerVariationEval (db - eb) t
  let T4 := (generalMonicPolynomial 3 a).eval t *
      (monicCubicLowerVariationPolynomial (db - eb)).derivative.eval t
  have habs : |T1 + T2 + T3 + T4| ≤ |T1| + |T2| + |T3| + |T4| := by
    calc
      |T1 + T2 + T3 + T4| ≤ |T1 + T2 + T3| + |T4| := abs_add_le _ _
      _ ≤ (|T1 + T2| + |T3|) + |T4| := by
        gcongr
        exact abs_add_le _ _
      _ ≤ (|T1| + |T2| + |T3|) + |T4| := by
        gcongr
        exact abs_add_le _ _
  calc
    |T1 + T2 + T3 + T4| ≤ |T1| + |T2| + |T3| + |T4| := habs
    _ ≤ (C1 * M) * |(generalMonicPolynomial 3 b).eval t| +
          (C0 * M) * |(generalMonicPolynomial 3 b).derivative.eval t| +
          |(generalMonicPolynomial 3 a).derivative.eval t| * (C0 * M) +
          |(generalMonicPolynomial 3 a).eval t| * (C1 * M) := by
      dsimp only [T1, T2, T3, T4]
      simp only [abs_mul]
      apply add_le_add
      · apply add_le_add
        · apply add_le_add
          · exact mul_le_mul_of_nonneg_right
              (hda1.trans (mul_le_mul_of_nonneg_left hda hC1))
              (abs_nonneg _)
          · exact mul_le_mul_of_nonneg_right
              (hda0.trans (mul_le_mul_of_nonneg_left hda hC0))
              (abs_nonneg _)
        · exact mul_le_mul_of_nonneg_left
            (hdb0.trans (mul_le_mul_of_nonneg_left hdb hC0))
            (abs_nonneg _)
      · exact mul_le_mul_of_nonneg_left
          (hdb1.trans (mul_le_mul_of_nonneg_left hdb hC1))
          (abs_nonneg _)
    _ = ((1 + 2 * |t|) *
            (|(generalMonicPolynomial 3 b).eval t| +
              |(generalMonicPolynomial 3 a).eval t|) +
          (1 + |t| + |t| ^ 2) *
            (|(generalMonicPolynomial 3 b).derivative.eval t| +
              |(generalMonicPolynomial 3 a).derivative.eval t|)) * M := by
      dsimp only [C0, C1]
      ring

/-! ## Actual coefficient point versus the exact five-node face -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- On a five-node completion tail, replacing the actual multiplier
coefficient displacement by the displacement of the exact face return
changes a distinct first-variation evaluation by only `O(X_n^2)`. -/
theorem eventually_abs_fiveNodeCoefficientProductFirstVariation_actual_sub_face_eval_le_energyDefect_sq
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty)
    (t : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      let mu := orderedCompletionSpectrum hlam data hcard
      let w := orderedCompletionRetraction hlam data hcard
      let p := fiveNodeOrbitMultiplierCoefficientPoint lam y n
      let pFace : FiveNodeMultiplierCoefficientPoint :=
        ((generalMonicCoefficients 3 mu (w n),
            generalMonicCoefficients 3 mu
              (threeStepWeightMap mu (w n))),
          threeStepWeightEnergy mu (threeStepWeightMap mu (w n)))
      let pStar := fiveNodeLimitMultiplierCoefficientPoint data
      let dD := fiveNodeCoefficientProductFirstVariationPolynomial
        data.cEven data.cOdd (p - pStar).1.1 (p - pStar).1.2
          (p - pStar).2
      let dDFace := fiveNodeCoefficientProductFirstVariationPolynomial
        data.cEven data.cOdd (pFace - pStar).1.1 (pFace - pStar).1.2
          (pFace - pStar).2
      |dD.eval t - dDFace.eval t| ≤
        K * fiveNodeCompletionEnergyDefect data n ^ 2 := by
  obtain ⟨C, hC, hpoint⟩ :=
    eventually_norm_fiveNodeOrbitMultiplierCoefficientPoint_sub_faceReturn_le_energyDefect_sq
      hlam hblock hnonzero data hcard hneutral
  let A :=
    (1 + |t| + |t| ^ 2) *
        (|monicCubicCoefficientEval data.cOdd t| +
          |monicCubicCoefficientEval data.cEven t|) + 1
  let K := (A + 1) * C
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hK : 0 < K := mul_pos (by linarith) hC
  refine ⟨K, hK, ?_⟩
  filter_upwards [hpoint] with n hn
  let mu := orderedCompletionSpectrum hlam data hcard
  let w := orderedCompletionRetraction hlam data hcard
  let p := fiveNodeOrbitMultiplierCoefficientPoint lam y n
  let pFace : FiveNodeMultiplierCoefficientPoint :=
    ((generalMonicCoefficients 3 mu (w n),
        generalMonicCoefficients 3 mu
          (threeStepWeightMap mu (w n))),
      threeStepWeightEnergy mu (threeStepWeightMap mu (w n)))
  let pStar := fiveNodeLimitMultiplierCoefficientPoint data
  let dD := fiveNodeCoefficientProductFirstVariationPolynomial
    data.cEven data.cOdd (p - pStar).1.1 (p - pStar).1.2
      (p - pStar).2
  let dDFace := fiveNodeCoefficientProductFirstVariationPolynomial
    data.cEven data.cOdd (pFace - pStar).1.1 (pFace - pStar).1.2
      (pFace - pStar).2
  have hraw := abs_fiveNodeCoefficientProductFirstVariation_eval_sub_le
    data.cEven data.cOdd
    (p - pStar).1.1 (p - pStar).1.2
    (pFace - pStar).1.1 (pFace - pStar).1.2
    (p - pStar).2 (pFace - pStar).2 t
  have hpoint' : ‖p - pFace‖ ≤
      C * fiveNodeCompletionEnergyDefect data n ^ 2 := by
    simpa only [mu, w, p, pFace] using hn
  have hM :
      max
          (max
            ‖(p - pStar).1.1 - (pFace - pStar).1.1‖
            ‖(p - pStar).1.2 - (pFace - pStar).1.2‖)
          |(p - pStar).2 - (pFace - pStar).2| =
        ‖p - pFace‖ := by
    simp only [Prod.sub_def, Prod.norm_def, Real.norm_eq_abs]
    congr 2 <;> ring
  change |dD.eval t - dDFace.eval t| ≤
    K * fiveNodeCompletionEnergyDefect data n ^ 2
  calc
    _ ≤ A * ‖p - pFace‖ := by
      simpa only [A, dD, dDFace, hM] using hraw
    _ ≤ A * (C * fiveNodeCompletionEnergyDefect data n ^ 2) :=
      mul_le_mul_of_nonneg_left hpoint' hA
    _ ≤ K * fiveNodeCompletionEnergyDefect data n ^ 2 := by
      dsimp only [K]
      have hX : 0 ≤ fiveNodeCompletionEnergyDefect data n ^ 2 := sq_nonneg _
      nlinarith [mul_nonneg hC.le hX]

/-- The confluent derivative version of the actual-to-face
first-variation comparison. -/
theorem eventually_abs_fiveNodeCoefficientProductFirstVariation_actual_sub_face_derivative_eval_le_energyDefect_sq
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty)
    (t : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      let mu := orderedCompletionSpectrum hlam data hcard
      let w := orderedCompletionRetraction hlam data hcard
      let p := fiveNodeOrbitMultiplierCoefficientPoint lam y n
      let pFace : FiveNodeMultiplierCoefficientPoint :=
        ((generalMonicCoefficients 3 mu (w n),
            generalMonicCoefficients 3 mu
              (threeStepWeightMap mu (w n))),
          threeStepWeightEnergy mu (threeStepWeightMap mu (w n)))
      let pStar := fiveNodeLimitMultiplierCoefficientPoint data
      let dD := fiveNodeCoefficientProductFirstVariationPolynomial
        data.cEven data.cOdd (p - pStar).1.1 (p - pStar).1.2
          (p - pStar).2
      let dDFace := fiveNodeCoefficientProductFirstVariationPolynomial
        data.cEven data.cOdd (pFace - pStar).1.1 (pFace - pStar).1.2
          (pFace - pStar).2
      |dD.derivative.eval t - dDFace.derivative.eval t| ≤
        K * fiveNodeCompletionEnergyDefect data n ^ 2 := by
  obtain ⟨C, hC, hpoint⟩ :=
    eventually_norm_fiveNodeOrbitMultiplierCoefficientPoint_sub_faceReturn_le_energyDefect_sq
      hlam hblock hnonzero data hcard hneutral
  let A :=
    (1 + 2 * |t|) *
          (|(generalMonicPolynomial 3 data.cOdd).eval t| +
            |(generalMonicPolynomial 3 data.cEven).eval t|) +
        (1 + |t| + |t| ^ 2) *
          (|(generalMonicPolynomial 3 data.cOdd).derivative.eval t| +
            |(generalMonicPolynomial 3 data.cEven).derivative.eval t|)
  let K := (A + 1) * C
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hK : 0 < K := mul_pos (by linarith) hC
  refine ⟨K, hK, ?_⟩
  filter_upwards [hpoint] with n hn
  let mu := orderedCompletionSpectrum hlam data hcard
  let w := orderedCompletionRetraction hlam data hcard
  let p := fiveNodeOrbitMultiplierCoefficientPoint lam y n
  let pFace : FiveNodeMultiplierCoefficientPoint :=
    ((generalMonicCoefficients 3 mu (w n),
        generalMonicCoefficients 3 mu
          (threeStepWeightMap mu (w n))),
      threeStepWeightEnergy mu (threeStepWeightMap mu (w n)))
  let pStar := fiveNodeLimitMultiplierCoefficientPoint data
  let dD := fiveNodeCoefficientProductFirstVariationPolynomial
    data.cEven data.cOdd (p - pStar).1.1 (p - pStar).1.2
      (p - pStar).2
  let dDFace := fiveNodeCoefficientProductFirstVariationPolynomial
    data.cEven data.cOdd (pFace - pStar).1.1 (pFace - pStar).1.2
      (pFace - pStar).2
  have hraw :=
    abs_fiveNodeCoefficientProductFirstVariation_derivative_eval_sub_le
      data.cEven data.cOdd
      (p - pStar).1.1 (p - pStar).1.2
      (pFace - pStar).1.1 (pFace - pStar).1.2
      (p - pStar).2 (pFace - pStar).2 t
  have hpoint' : ‖p - pFace‖ ≤
      C * fiveNodeCompletionEnergyDefect data n ^ 2 := by
    simpa only [mu, w, p, pFace] using hn
  have hM :
      max
          (max
            ‖(p - pStar).1.1 - (pFace - pStar).1.1‖
            ‖(p - pStar).1.2 - (pFace - pStar).1.2‖)
          |(p - pStar).2 - (pFace - pStar).2| =
        ‖p - pFace‖ := by
    simp only [Prod.sub_def, Prod.norm_def, Real.norm_eq_abs]
    congr 2 <;> ring
  change |dD.derivative.eval t - dDFace.derivative.eval t| ≤
    K * fiveNodeCompletionEnergyDefect data n ^ 2
  calc
    _ ≤ A * ‖p - pFace‖ := by
      simpa only [A, dD, dDFace, hM] using hraw
    _ ≤ A * (C * fiveNodeCompletionEnergyDefect data n ^ 2) :=
      mul_le_mul_of_nonneg_left hpoint' hA
    _ ≤ K * fiveNodeCompletionEnergyDefect data n ^ 2 := by
      dsimp only [K]
      have hX : 0 ≤ fiveNodeCompletionEnergyDefect data n ^ 2 := sq_nonneg _
      nlinarith [mul_nonneg hC.le hX]

end

end ProofProject
