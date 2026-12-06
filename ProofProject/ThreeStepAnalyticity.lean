module

public import ProofProject.ThreeStepSmoothness
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section


/-!
# Analyticity of the restart-three weight map

The canonical cubic and the weight map are rational functions of the weights wherever the moment Gram matrix is invertible.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

private theorem analyticAt_pi_apply (i : ι) (w : ι → ℝ) :
    AnalyticAt ℝ (fun v : ι → ℝ ↦ v i) w :=
  (ContinuousLinearMap.proj (R := ℝ) i).analyticAt w

/-- A determinant is analytic whenever all of its entries are analytic. -/
private theorem analyticAt_matrix_det
    {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype n] [DecidableEq n]
    (A : E → Matrix n n ℝ) (x : E)
    (hA : ∀ i j, AnalyticAt ℝ (fun y ↦ A y i j) x) :
    AnalyticAt ℝ (fun y ↦ (A y).det) x := by
  simp only [Matrix.det_apply']
  apply Finset.univ.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.mul
    (Finset.univ.analyticAt_fun_prod fun i _ ↦ hA (σ i) i)

theorem analyticAt_finiteMomentGram_entry
    (r : ℕ) (lam : ι → ℝ) (j k : Fin r) (w : ι → ℝ) :
    AnalyticAt ℝ (fun v : ι → ℝ ↦ finiteMomentGram r lam v j k) w := by
  unfold finiteMomentGram
  apply Finset.univ.analyticAt_fun_sum
  intro i _
  exact (analyticAt_pi_apply i w).mul analyticAt_const

theorem analyticAt_generalMonicMomentTail_entry
    (r : ℕ) (lam : ι → ℝ) (j : Fin r) (w : ι → ℝ) :
    AnalyticAt ℝ (fun v : ι → ℝ ↦ generalMonicMomentTail r lam v j) w := by
  unfold generalMonicMomentTail
  apply Finset.univ.analyticAt_fun_sum
  intro i _
  exact (analyticAt_pi_apply i w).mul analyticAt_const

theorem analyticAt_finiteMomentGram_det
    (r : ℕ) (lam : ι → ℝ) (w : ι → ℝ) :
    AnalyticAt ℝ (fun v : ι → ℝ ↦ (finiteMomentGram r lam v).det) w := by
  exact analyticAt_matrix_det (finiteMomentGram r lam) w fun i j ↦
    analyticAt_finiteMomentGram_entry r lam i j w

/-- Every entry of the inverse cubic moment Gram matrix is analytic at a
nonsingular weight. -/
theorem analyticAt_finiteMomentGram_three_inv_entry
    (lam : ι → ℝ) {w : ι → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0) :
    ∀ i j : Fin 3, AnalyticAt ℝ
      (fun v : ι → ℝ ↦ (finiteMomentGram 3 lam v)⁻¹ i j) w := by
  intro i j
  have hdetAnalytic : AnalyticAt ℝ
      (fun v : ι → ℝ ↦ (finiteMomentGram 3 lam v).det) w :=
    analyticAt_finiteMomentGram_det 3 lam w
  have hinv : AnalyticAt ℝ
      (fun v : ι → ℝ ↦ ((finiteMomentGram 3 lam v).det)⁻¹) w :=
    hdetAnalytic.inv hdet
  have hadj : AnalyticAt ℝ
      (fun v : ι → ℝ ↦ (finiteMomentGram 3 lam v).adjugate i j) w := by
    rw [show (fun v : ι → ℝ ↦
        (finiteMomentGram 3 lam v).adjugate i j) =
        fun v ↦ ((finiteMomentGram 3 lam v).updateRow j
          (Pi.single i (1 : ℝ))).det by
      funext v
      exact Matrix.adjugate_apply _ _ _]
    apply analyticAt_matrix_det _ w
    intro a b
    by_cases hab : a = j
    · subst a
      simpa only [Matrix.updateRow_self] using
        (analyticAt_const : AnalyticAt ℝ
          (fun _ : ι → ℝ ↦
            (Pi.single i (1 : ℝ) : Fin 3 → ℝ) b) w)
    · simpa only [Matrix.updateRow_ne hab] using
        analyticAt_finiteMomentGram_entry 3 lam a b w
  rw [show (fun v : ι → ℝ ↦ (finiteMomentGram 3 lam v)⁻¹ i j) =
      fun v ↦ ((finiteMomentGram 3 lam v).det)⁻¹ *
        (finiteMomentGram 3 lam v).adjugate i j by
    funext v
    simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
      Ring.inverse_eq_inv]]
  exact hinv.mul hadj

theorem analyticAt_generalMonicCoefficients_three
    (lam : ι → ℝ) {w : ι → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0) :
    AnalyticAt ℝ
      (fun v : ι → ℝ ↦ generalMonicCoefficients 3 lam v) w := by
  apply AnalyticAt.pi
  intro j
  unfold generalMonicCoefficients Matrix.mulVec
  simp only [Pi.neg_apply]
  apply AnalyticAt.neg
  apply Finset.univ.analyticAt_fun_sum
  intro k _
  exact (analyticAt_finiteMomentGram_three_inv_entry lam hdet j k).mul
    (analyticAt_generalMonicMomentTail_entry 3 lam k w)

theorem analyticAt_threeStepWeightEval
    (lam : ι → ℝ) {w : ι → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0) (t : ℝ) :
    AnalyticAt ℝ (fun v : ι → ℝ ↦ threeStepWeightEval lam v t) w := by
  unfold threeStepWeightEval generalMonicEval lowerPolynomialEval
  apply AnalyticAt.add analyticAt_const
  apply Finset.univ.analyticAt_fun_sum
  intro j _
  have hj : AnalyticAt ℝ
      (fun v : ι → ℝ ↦ generalMonicCoefficients 3 lam v j) w := by
    exact (ContinuousLinearMap.proj j).analyticAt _ |>.comp
      (analyticAt_generalMonicCoefficients_three lam hdet)
  exact hj.mul analyticAt_const

theorem analyticAt_threeStepWeightEnergy
    (lam : ι → ℝ) {w : ι → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0) :
    AnalyticAt ℝ (fun v : ι → ℝ ↦ threeStepWeightEnergy lam v) w := by
  unfold threeStepWeightEnergy cubicMonicEnergy
  apply Finset.univ.analyticAt_fun_sum
  intro i _
  exact (analyticAt_pi_apply i w).mul
    ((analyticAt_threeStepWeightEval lam hdet (lam i)).pow 2)

theorem analyticAt_threeStepWeightMap
    (lam : ι → ℝ) {w : ι → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0) :
    AnalyticAt ℝ (fun v : ι → ℝ ↦ threeStepWeightMap lam v) w := by
  apply AnalyticAt.pi
  intro i
  unfold threeStepWeightMap
  exact (analyticAt_pi_apply i w).mul
      ((analyticAt_threeStepWeightEval lam hdet (lam i)).pow 2) |>.div
    (analyticAt_threeStepWeightEnergy lam hdet) henergy

theorem analyticAt_threeStepWeightReturn
    (lam : ι → ℝ) {w : ι → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0) :
    AnalyticAt ℝ (fun v : ι → ℝ ↦ threeStepWeightReturn lam v) w := by
  unfold threeStepWeightReturn
  exact (analyticAt_threeStepWeightMap lam hdetNext henergyNext).comp
    (analyticAt_threeStepWeightMap lam hdet henergy)

end

end ProofProject
