module

public import ProofProject.GeneralSquaredWeightAnalyticity

@[expose] public section


/-!
# Joint analyticity of canonical squared-weight dynamics

The existing regularity API keeps the spectral nodes fixed.  Degree
elevation and the restart-four Hopf parameter vary the nodes analytically, so
the simplified proof needs the corresponding joint parameter theorem.  The
proof below works directly with the finite moment formulas.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

variable {E ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

private theorem analyticAt_matrix_det_of_entries
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : E → Matrix n n ℝ) (x : E)
    (hA : ∀ i j, AnalyticAt ℝ (fun y ↦ A y i j) x) :
    AnalyticAt ℝ (fun y ↦ (A y).det) x := by
  simp only [Matrix.det_apply']
  apply Finset.univ.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.mul
    (Finset.univ.analyticAt_fun_prod fun i _ ↦ hA (σ i) i)

theorem analyticAt_finiteMomentGram_comp_entry
    (r : ℕ) (lam w : E → ι → ℝ) {x : E}
    (hlam : ∀ i, AnalyticAt ℝ (fun y ↦ lam y i) x)
    (hw : ∀ i, AnalyticAt ℝ (fun y ↦ w y i) x)
    (j k : Fin r) :
    AnalyticAt ℝ
      (fun y ↦ finiteMomentGram r (lam y) (w y) j k) x := by
  unfold finiteMomentGram
  apply Finset.univ.analyticAt_fun_sum
  intro i _
  exact (hw i).mul ((hlam i).pow ((j : ℕ) + (k : ℕ)))

theorem analyticAt_generalMonicMomentTail_comp_entry
    (r : ℕ) (lam w : E → ι → ℝ) {x : E}
    (hlam : ∀ i, AnalyticAt ℝ (fun y ↦ lam y i) x)
    (hw : ∀ i, AnalyticAt ℝ (fun y ↦ w y i) x)
    (j : Fin r) :
    AnalyticAt ℝ
      (fun y ↦ generalMonicMomentTail r (lam y) (w y) j) x := by
  unfold generalMonicMomentTail
  apply Finset.univ.analyticAt_fun_sum
  intro i _
  exact (hw i).mul ((hlam i).pow (r + (j : ℕ)))

theorem analyticAt_finiteMomentGram_comp_det
    (r : ℕ) (lam w : E → ι → ℝ) {x : E}
    (hlam : ∀ i, AnalyticAt ℝ (fun y ↦ lam y i) x)
    (hw : ∀ i, AnalyticAt ℝ (fun y ↦ w y i) x) :
    AnalyticAt ℝ
      (fun y ↦ (finiteMomentGram r (lam y) (w y)).det) x := by
  exact analyticAt_matrix_det_of_entries _ x fun i j ↦
    analyticAt_finiteMomentGram_comp_entry r lam w hlam hw i j

theorem analyticAt_finiteMomentGram_comp_inv_entry
    (r : ℕ) (lam w : E → ι → ℝ) {x : E}
    (hlam : ∀ i, AnalyticAt ℝ (fun y ↦ lam y i) x)
    (hw : ∀ i, AnalyticAt ℝ (fun y ↦ w y i) x)
    (hdet : (finiteMomentGram r (lam x) (w x)).det ≠ 0) :
    ∀ i j : Fin r, AnalyticAt ℝ
      (fun y ↦ (finiteMomentGram r (lam y) (w y))⁻¹ i j) x := by
  intro i j
  have hdetAnalytic :=
    analyticAt_finiteMomentGram_comp_det r lam w hlam hw
  have hinv : AnalyticAt ℝ
      (fun y ↦ ((finiteMomentGram r (lam y) (w y)).det)⁻¹) x :=
    hdetAnalytic.inv hdet
  have hadj : AnalyticAt ℝ
      (fun y ↦ (finiteMomentGram r (lam y) (w y)).adjugate i j) x := by
    rw [show (fun y ↦
        (finiteMomentGram r (lam y) (w y)).adjugate i j) =
      fun y ↦ ((finiteMomentGram r (lam y) (w y)).updateRow j
        (Pi.single i (1 : ℝ))).det by
      funext y
      exact Matrix.adjugate_apply _ _ _]
    apply analyticAt_matrix_det_of_entries _ x
    intro a b
    by_cases hab : a = j
    · subst a
      simpa only [Matrix.updateRow_self] using
        (analyticAt_const : AnalyticAt ℝ
          (fun _ : E ↦ (Pi.single i (1 : ℝ) : Fin r → ℝ) b) x)
    · simpa only [Matrix.updateRow_ne hab] using
        analyticAt_finiteMomentGram_comp_entry r lam w hlam hw a b
  rw [show (fun y ↦ (finiteMomentGram r (lam y) (w y))⁻¹ i j) =
      fun y ↦ ((finiteMomentGram r (lam y) (w y)).det)⁻¹ *
        (finiteMomentGram r (lam y) (w y)).adjugate i j by
    funext y
    simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
      Ring.inverse_eq_inv]]
  exact hinv.mul hadj

theorem analyticAt_generalMonicCoefficients_comp
    (r : ℕ) (lam w : E → ι → ℝ) {x : E}
    (hlam : ∀ i, AnalyticAt ℝ (fun y ↦ lam y i) x)
    (hw : ∀ i, AnalyticAt ℝ (fun y ↦ w y i) x)
    (hdet : (finiteMomentGram r (lam x) (w x)).det ≠ 0) :
    AnalyticAt ℝ
      (fun y ↦ generalMonicCoefficients r (lam y) (w y)) x := by
  apply AnalyticAt.pi
  intro j
  unfold generalMonicCoefficients Matrix.mulVec
  simp only [Pi.neg_apply]
  apply AnalyticAt.neg
  apply Finset.univ.analyticAt_fun_sum
  intro k _
  exact (analyticAt_finiteMomentGram_comp_inv_entry
      r lam w hlam hw hdet j k).mul
    (analyticAt_generalMonicMomentTail_comp_entry r lam w hlam hw k)

theorem analyticAt_canonicalMonicPolynomial_comp_eval
    (r : ℕ) (lam w : E → ι → ℝ) (t : E → ℝ) {x : E}
    (hlam : ∀ i, AnalyticAt ℝ (fun y ↦ lam y i) x)
    (hw : ∀ i, AnalyticAt ℝ (fun y ↦ w y i) x)
    (ht : AnalyticAt ℝ t x)
    (hdet : (finiteMomentGram r (lam x) (w x)).det ≠ 0) :
    AnalyticAt ℝ
      (fun y ↦ (canonicalMonicPolynomial r (lam y) (w y)).eval (t y)) x := by
  simp only [canonicalMonicPolynomial_eval, generalMonicEval,
    lowerPolynomialEval]
  apply (ht.pow r).add
  apply Finset.univ.analyticAt_fun_sum
  intro j _
  have hc : AnalyticAt ℝ
      (fun y ↦ generalMonicCoefficients r (lam y) (w y) j) x := by
    let proj : (Fin r → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    change AnalyticAt ℝ
      (proj ∘ fun y ↦ generalMonicCoefficients r (lam y) (w y)) x
    exact (proj.analyticAt _).comp
      (analyticAt_generalMonicCoefficients_comp r lam w hlam hw hdet)
  exact hc.mul (ht.pow (j : ℕ))

theorem analyticAt_canonicalResidualPolynomial_comp_eval
    (r : ℕ) (lam w : E → ι → ℝ) (t : E → ℝ) {x : E}
    (hlam : ∀ i, AnalyticAt ℝ (fun y ↦ lam y i) x)
    (hw : ∀ i, AnalyticAt ℝ (fun y ↦ w y i) x)
    (ht : AnalyticAt ℝ t x)
    (hdet : (finiteMomentGram r (lam x) (w x)).det ≠ 0)
    (hzero : (canonicalMonicPolynomial r (lam x) (w x)).eval 0 ≠ 0) :
    AnalyticAt ℝ
      (fun y ↦ (canonicalResidualPolynomial r (lam y) (w y)).eval (t y)) x := by
  rw [show (fun y ↦
      (canonicalResidualPolynomial r (lam y) (w y)).eval (t y)) =
      fun y ↦ ((canonicalMonicPolynomial r (lam y) (w y)).eval 0)⁻¹ *
        (canonicalMonicPolynomial r (lam y) (w y)).eval (t y) by
    funext y
    simp [canonicalResidualPolynomial]]
  have hzeroAnalytic := analyticAt_canonicalMonicPolynomial_comp_eval
    r lam w (fun _ ↦ 0) hlam hw analyticAt_const hdet
  exact (hzeroAnalytic.inv hzero).mul
    (analyticAt_canonicalMonicPolynomial_comp_eval
      r lam w t hlam hw ht hdet)

theorem analyticAt_canonicalResidualEnergy_comp
    (r : ℕ) (lam w : E → ι → ℝ) {x : E}
    (hlam : ∀ i, AnalyticAt ℝ (fun y ↦ lam y i) x)
    (hw : ∀ i, AnalyticAt ℝ (fun y ↦ w y i) x)
    (hdet : (finiteMomentGram r (lam x) (w x)).det ≠ 0)
    (hzero : (canonicalMonicPolynomial r (lam x) (w x)).eval 0 ≠ 0) :
    AnalyticAt ℝ
      (fun y ↦ canonicalResidualEnergy r (lam y) (w y)) x := by
  unfold canonicalResidualEnergy
  apply Finset.univ.analyticAt_fun_sum
  intro i _
  exact (hw i).mul
    ((analyticAt_canonicalResidualPolynomial_comp_eval
      r lam w (fun y ↦ lam y i) hlam hw (hlam i) hdet hzero).pow 2)

/-- One canonical squared-weight block is jointly analytic in every analytic
parameterization of its nodes and weights. -/
theorem analyticAt_generalSquaredWeightMap_comp
    (r : ℕ) (lam w : E → ι → ℝ) {x : E}
    (hlam : ∀ i, AnalyticAt ℝ (fun y ↦ lam y i) x)
    (hw : ∀ i, AnalyticAt ℝ (fun y ↦ w y i) x)
    (hdet : (finiteMomentGram r (lam x) (w x)).det ≠ 0)
    (hzero : (canonicalMonicPolynomial r (lam x) (w x)).eval 0 ≠ 0)
    (henergy : canonicalResidualEnergy r (lam x) (w x) ≠ 0) :
    AnalyticAt ℝ
      (fun y ↦ generalSquaredWeightMap r (lam y) (w y)) x := by
  apply AnalyticAt.pi
  intro i
  unfold generalSquaredWeightMap
  exact ((hw i).mul
      ((analyticAt_canonicalResidualPolynomial_comp_eval
        r lam w (fun y ↦ lam y i) hlam hw (hlam i) hdet hzero).pow 2)).div
    (analyticAt_canonicalResidualEnergy_comp r lam w hlam hw hdet hzero)
    henergy

/-- The two-block return is jointly analytic in analytic node and
weight families on the regular two-phase locus. -/
theorem analyticAt_generalSquaredWeightReturn_comp
    (r : ℕ) (lam w : E → ι → ℝ) {x : E}
    (hlam : ∀ i, AnalyticAt ℝ (fun y ↦ lam y i) x)
    (hw : ∀ i, AnalyticAt ℝ (fun y ↦ w y i) x)
    (hdet : (finiteMomentGram r (lam x) (w x)).det ≠ 0)
    (hzero : (canonicalMonicPolynomial r (lam x) (w x)).eval 0 ≠ 0)
    (henergy : canonicalResidualEnergy r (lam x) (w x) ≠ 0)
    (hdetNext : (finiteMomentGram r (lam x)
      (generalSquaredWeightMap r (lam x) (w x))).det ≠ 0)
    (hzeroNext : (canonicalMonicPolynomial r (lam x)
      (generalSquaredWeightMap r (lam x) (w x))).eval 0 ≠ 0)
    (henergyNext : canonicalResidualEnergy r (lam x)
      (generalSquaredWeightMap r (lam x) (w x)) ≠ 0) :
    AnalyticAt ℝ
      (fun y ↦ generalSquaredWeightMap r (lam y)
        (generalSquaredWeightMap r (lam y) (w y))) x := by
  have hfirst := analyticAt_generalSquaredWeightMap_comp
    r lam w hlam hw hdet hzero henergy
  have hfirstCoord : ∀ i, AnalyticAt ℝ
      (fun y ↦ generalSquaredWeightMap r (lam y) (w y) i) x := by
    intro i
    let proj : (ι → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ
      (proj ∘ fun y ↦ generalSquaredWeightMap r (lam y) (w y)) x
    exact (proj.analyticAt _).comp hfirst
  exact analyticAt_generalSquaredWeightMap_comp r lam
    (fun y ↦ generalSquaredWeightMap r (lam y) (w y))
    hlam hfirstCoord hdetNext hzeroNext henergyNext

end

end ProofProject
