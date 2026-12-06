module

public import ProofProject.GeneralSquaredWeightOrbit
public import ProofProject.ThreeStepAnalyticity

@[expose] public section


/-!
# Analyticity of the canonical squared-weight map in arbitrary degree

The moment-Gram formula makes the canonical monic coefficients rational in
the weight. This module gives the degree-independent analytic statement and
its one- and two-block consumers. It is the analytic input for the explicit
restart-four affine chart.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

private theorem analyticAt_matrix_det_general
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

private theorem analyticAt_pi_apply_general (i : ι) (w : ι → ℝ) :
    AnalyticAt ℝ (fun v : ι → ℝ ↦ v i) w :=
  (ContinuousLinearMap.proj (R := ℝ) i).analyticAt w

/-- Every entry of an inverse moment Gram matrix is analytic wherever its
determinant is nonzero. -/
theorem analyticAt_finiteMomentGram_inv_entry
    (r : ℕ) (lam : ι → ℝ) {w : ι → ℝ}
    (hdet : (finiteMomentGram r lam w).det ≠ 0) :
    ∀ i j : Fin r, AnalyticAt ℝ
      (fun v : ι → ℝ ↦ (finiteMomentGram r lam v)⁻¹ i j) w := by
  intro i j
  have hdetAnalytic : AnalyticAt ℝ
      (fun v : ι → ℝ ↦ (finiteMomentGram r lam v).det) w :=
    analyticAt_finiteMomentGram_det r lam w
  have hinv : AnalyticAt ℝ
      (fun v : ι → ℝ ↦ ((finiteMomentGram r lam v).det)⁻¹) w :=
    hdetAnalytic.inv hdet
  have hadj : AnalyticAt ℝ
      (fun v : ι → ℝ ↦ (finiteMomentGram r lam v).adjugate i j) w := by
    rw [show (fun v : ι → ℝ ↦
        (finiteMomentGram r lam v).adjugate i j) =
        fun v ↦ ((finiteMomentGram r lam v).updateRow j
          (Pi.single i (1 : ℝ))).det by
      funext v
      exact Matrix.adjugate_apply _ _ _]
    apply analyticAt_matrix_det_general _ w
    intro a b
    by_cases hab : a = j
    · subst a
      simpa only [Matrix.updateRow_self] using
        (analyticAt_const : AnalyticAt ℝ
          (fun _ : ι → ℝ ↦
            (Pi.single i (1 : ℝ) : Fin r → ℝ) b) w)
    · simpa only [Matrix.updateRow_ne hab] using
        analyticAt_finiteMomentGram_entry r lam a b w
  rw [show (fun v : ι → ℝ ↦ (finiteMomentGram r lam v)⁻¹ i j) =
      fun v ↦ ((finiteMomentGram r lam v).det)⁻¹ *
        (finiteMomentGram r lam v).adjugate i j by
    funext v
    simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
      Ring.inverse_eq_inv]]
  exact hinv.mul hadj

/-- The full lower-coefficient vector of the canonical monic polynomial is
analytic at every nonsingular weight. -/
theorem analyticAt_generalMonicCoefficients
    (r : ℕ) (lam : ι → ℝ) {w : ι → ℝ}
    (hdet : (finiteMomentGram r lam w).det ≠ 0) :
    AnalyticAt ℝ
      (fun v : ι → ℝ ↦ generalMonicCoefficients r lam v) w := by
  apply AnalyticAt.pi
  intro j
  unfold generalMonicCoefficients Matrix.mulVec
  simp only [Pi.neg_apply]
  apply AnalyticAt.neg
  apply Finset.univ.analyticAt_fun_sum
  intro k _
  exact (analyticAt_finiteMomentGram_inv_entry r lam hdet j k).mul
    (analyticAt_generalMonicMomentTail_entry r lam k w)

/-- Evaluation of the canonical monic polynomial at a fixed scalar is
analytic in the weight. -/
theorem analyticAt_canonicalMonicPolynomial_eval
    (r : ℕ) (lam : ι → ℝ) {w : ι → ℝ}
    (hdet : (finiteMomentGram r lam w).det ≠ 0) (t : ℝ) :
    AnalyticAt ℝ
      (fun v : ι → ℝ ↦ (canonicalMonicPolynomial r lam v).eval t) w := by
  simp only [canonicalMonicPolynomial_eval, generalMonicEval,
    lowerPolynomialEval]
  apply analyticAt_const.add
  apply Finset.univ.analyticAt_fun_sum
  intro j _
  have hj : AnalyticAt ℝ
      (fun v : ι → ℝ ↦ generalMonicCoefficients r lam v j) w :=
    by
      let proj : (Fin r → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) j
      change AnalyticAt ℝ
        (proj ∘ fun v : ι → ℝ ↦ generalMonicCoefficients r lam v) w
      exact (proj.analyticAt _).comp
        (analyticAt_generalMonicCoefficients r lam hdet)
  exact hj.mul analyticAt_const

/-- Evaluation of the normalized canonical residual polynomial is analytic
when its normalizing value at zero is nonzero. -/
theorem analyticAt_canonicalResidualPolynomial_eval
    (r : ℕ) (lam : ι → ℝ) {w : ι → ℝ}
    (hdet : (finiteMomentGram r lam w).det ≠ 0)
    (hzero : (canonicalMonicPolynomial r lam w).eval 0 ≠ 0)
    (t : ℝ) :
    AnalyticAt ℝ
      (fun v : ι → ℝ ↦ (canonicalResidualPolynomial r lam v).eval t) w := by
  rw [show (fun v : ι → ℝ ↦
      (canonicalResidualPolynomial r lam v).eval t) =
      fun v ↦ ((canonicalMonicPolynomial r lam v).eval 0)⁻¹ *
        (canonicalMonicPolynomial r lam v).eval t by
    funext v
    simp [canonicalResidualPolynomial]]
  exact ((analyticAt_canonicalMonicPolynomial_eval r lam hdet 0).inv hzero).mul
    (analyticAt_canonicalMonicPolynomial_eval r lam hdet t)

/-- The normalized residual energy is analytic on the regular locus. -/
theorem analyticAt_canonicalResidualEnergy
    (r : ℕ) (lam : ι → ℝ) {w : ι → ℝ}
    (hdet : (finiteMomentGram r lam w).det ≠ 0)
    (hzero : (canonicalMonicPolynomial r lam w).eval 0 ≠ 0) :
    AnalyticAt ℝ (fun v : ι → ℝ ↦ canonicalResidualEnergy r lam v) w := by
  unfold canonicalResidualEnergy
  apply Finset.univ.analyticAt_fun_sum
  intro i _
  exact (analyticAt_pi_apply_general i w).mul
    ((analyticAt_canonicalResidualPolynomial_eval
      r lam hdet hzero (lam i)).pow 2)

/-- One canonical squared-weight block is analytic wherever the moment Gram
matrix, residual normalization, and residual energy are nonzero. -/
theorem analyticAt_generalSquaredWeightMap
    (r : ℕ) (lam : ι → ℝ) {w : ι → ℝ}
    (hdet : (finiteMomentGram r lam w).det ≠ 0)
    (hzero : (canonicalMonicPolynomial r lam w).eval 0 ≠ 0)
    (henergy : canonicalResidualEnergy r lam w ≠ 0) :
    AnalyticAt ℝ (fun v : ι → ℝ ↦ generalSquaredWeightMap r lam v) w := by
  apply AnalyticAt.pi
  intro i
  unfold generalSquaredWeightMap
  exact ((analyticAt_pi_apply_general i w).mul
      ((analyticAt_canonicalResidualPolynomial_eval
        r lam hdet hzero (lam i)).pow 2)).div
    (analyticAt_canonicalResidualEnergy r lam hdet hzero) henergy

/-- The canonical two-block return is analytic when both phases stay on the
regular nonzero-energy locus. -/
theorem analyticAt_generalSquaredWeightReturn
    (r : ℕ) (lam : ι → ℝ) {w : ι → ℝ}
    (hdet : (finiteMomentGram r lam w).det ≠ 0)
    (hzero : (canonicalMonicPolynomial r lam w).eval 0 ≠ 0)
    (henergy : canonicalResidualEnergy r lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram r lam (generalSquaredWeightMap r lam w)).det ≠ 0)
    (hzeroNext :
      (canonicalMonicPolynomial r lam
        (generalSquaredWeightMap r lam w)).eval 0 ≠ 0)
    (henergyNext : canonicalResidualEnergy r lam
      (generalSquaredWeightMap r lam w) ≠ 0) :
    AnalyticAt ℝ
      (fun v : ι → ℝ ↦ generalSquaredWeightMap r lam
        (generalSquaredWeightMap r lam v)) w := by
  exact (analyticAt_generalSquaredWeightMap r lam
      hdetNext hzeroNext henergyNext).comp
    (analyticAt_generalSquaredWeightMap r lam hdet hzero henergy)

end

end ProofProject
