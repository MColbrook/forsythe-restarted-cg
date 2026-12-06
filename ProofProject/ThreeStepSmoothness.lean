module

public import ProofProject.ThreeStepContinuity
public import ProofProject.ThreeStepWeightMap

@[expose] public section


/-!
# Smoothness of the regular restart-three map

On the nonsingular moment-Gram locus all canonical cubic data are rational
functions of the weights. This module gives the `C^∞` facts needed for
Taylor estimates. Matrix-valued smoothness is kept
entrywise because `Matrix` carries only its product topology; all actual
coordinate vectors below are finite `Pi` spaces.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

theorem contDiff_spectralWeight :
    ContDiff ℝ ⊤ (spectralWeight : (ι → ℝ) → ι → ℝ) := by
  unfold spectralWeight
  fun_prop

theorem contDiff_finiteMomentGram_entry
    (r : ℕ) (lam : ι → ℝ) (j k : Fin r) :
    ContDiff ℝ ⊤ (fun w : ι → ℝ ↦ finiteMomentGram r lam w j k) := by
  unfold finiteMomentGram
  fun_prop

theorem contDiff_generalMonicMomentTail_entry
    (r : ℕ) (lam : ι → ℝ) (j : Fin r) :
    ContDiff ℝ ⊤ (fun w : ι → ℝ ↦ generalMonicMomentTail r lam w j) := by
  unfold generalMonicMomentTail
  fun_prop

theorem contDiff_finiteMomentGram_det (r : ℕ) (lam : ι → ℝ) :
    ContDiff ℝ ⊤ (fun w : ι → ℝ ↦ (finiteMomentGram r lam w).det) := by
  simp only [Matrix.det_apply']
  unfold finiteMomentGram
  fun_prop

/-- Every entry of the inverse cubic moment Gram matrix is smooth at a
nonsingular weight.  The `Fin 3` adjugate is expanded explicitly, avoiding
any topology on the matrix wrapper itself. -/
theorem contDiffAt_finiteMomentGram_three_inv_entry
    (lam : ι → ℝ) {w : ι → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0) :
    ∀ i j : Fin 3, ContDiffAt ℝ ⊤
      (fun v : ι → ℝ ↦ (finiteMomentGram 3 lam v)⁻¹ i j) w := by
  intro i j
  have hdetSmooth : ContDiffAt ℝ ⊤
      (fun v : ι → ℝ ↦ (finiteMomentGram 3 lam v).det) w :=
    (contDiff_finiteMomentGram_det 3 lam).contDiffAt
  have hinv : ContDiffAt ℝ ⊤
      (fun v : ι → ℝ ↦ ((finiteMomentGram 3 lam v).det)⁻¹) w :=
    hdetSmooth.inv hdet
  have hadj : ContDiffAt ℝ ⊤
      (fun v : ι → ℝ ↦ (finiteMomentGram 3 lam v).adjugate i j) w := by
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_three]
      <;> unfold finiteMomentGram
      <;> fun_prop
  simpa only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
    Ring.inverse_eq_inv] using hinv.mul hadj

theorem contDiffAt_generalMonicCoefficients_three
    (lam : ι → ℝ) {w : ι → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0) :
    ContDiffAt ℝ ⊤
      (fun v : ι → ℝ ↦ generalMonicCoefficients 3 lam v) w := by
  rw [contDiffAt_pi]
  intro j
  unfold generalMonicCoefficients Matrix.mulVec
  simp only [Pi.neg_apply]
  apply ContDiffAt.neg
  apply ContDiffAt.sum
  intro k _
  exact (contDiffAt_finiteMomentGram_three_inv_entry lam hdet j k).mul
    (contDiff_generalMonicMomentTail_entry 3 lam k).contDiffAt

theorem contDiffAt_threeStepWeightEval
    (lam : ι → ℝ) {w : ι → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0) (t : ℝ) :
    ContDiffAt ℝ ⊤ (fun v : ι → ℝ ↦ threeStepWeightEval lam v t) w := by
  unfold threeStepWeightEval generalMonicEval lowerPolynomialEval
  apply ContDiffAt.add contDiffAt_const
  apply ContDiffAt.sum
  intro j _
  have hj : ContDiffAt ℝ ⊤
      (fun v : ι → ℝ ↦ generalMonicCoefficients 3 lam v j) w :=
    (contDiffAt_apply ℝ (fun _ : Fin 3 ↦ ℝ) j (generalMonicCoefficients 3 lam w)).comp w
      (contDiffAt_generalMonicCoefficients_three lam hdet)
  exact hj.mul contDiffAt_const

theorem contDiffAt_threeStepWeightEnergy
    (lam : ι → ℝ) {w : ι → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0) :
    ContDiffAt ℝ ⊤ (fun v : ι → ℝ ↦ threeStepWeightEnergy lam v) w := by
  unfold threeStepWeightEnergy cubicMonicEnergy
  apply ContDiffAt.sum
  intro i _
  exact ((contDiffAt_apply ℝ (fun _ : ι ↦ ℝ) i w).mul
    ((contDiffAt_threeStepWeightEval lam hdet (lam i)).pow 2))

theorem contDiffAt_threeStepWeightMap
    (lam : ι → ℝ) {w : ι → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0) :
    ContDiffAt ℝ ⊤ (fun v : ι → ℝ ↦ threeStepWeightMap lam v) w := by
  rw [contDiffAt_pi]
  intro i
  unfold threeStepWeightMap
  exact ((contDiffAt_apply ℝ (fun _ : ι ↦ ℝ) i w).mul
      ((contDiffAt_threeStepWeightEval lam hdet (lam i)).pow 2)).div
    (contDiffAt_threeStepWeightEnergy lam hdet) henergy

theorem contDiffAt_threeStepWeightReturn
    (lam : ι → ℝ) {w : ι → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0) :
    ContDiffAt ℝ ⊤ (fun v : ι → ℝ ↦ threeStepWeightReturn lam v) w := by
  unfold threeStepWeightReturn
  exact (contDiffAt_threeStepWeightMap lam hdetNext henergyNext).comp w
    (contDiffAt_threeStepWeightMap lam hdet henergy)

/-- Smoothness of the canonical cubic coefficients as functions of signed
spectral coordinates. -/
theorem contDiffAt_threeStepCoefficients
    (lam : ι → ℝ) {z : ι → ℝ}
    (hdet : (finiteMomentGram 3 lam (spectralWeight z)).det ≠ 0) :
    ContDiffAt ℝ ⊤ (fun u : ι → ℝ ↦ threeStepCoefficients lam u) z := by
  unfold threeStepCoefficients
  exact (contDiffAt_generalMonicCoefficients_three lam hdet).comp z
    contDiff_spectralWeight.contDiffAt

theorem contDiffAt_threeStepEval_smooth
    (lam : ι → ℝ) {z : ι → ℝ}
    (hdet : (finiteMomentGram 3 lam (spectralWeight z)).det ≠ 0) (t : ℝ) :
    ContDiffAt ℝ ⊤ (fun u : ι → ℝ ↦ threeStepEval lam u t) z := by
  change ContDiffAt ℝ ⊤
    ((fun w : ι → ℝ ↦ threeStepWeightEval lam w t) ∘ spectralWeight) z
  exact (contDiffAt_threeStepWeightEval lam hdet t).comp z
    contDiff_spectralWeight.contDiffAt

theorem contDiffAt_threeStepEnergy_smooth
    (lam : ι → ℝ) {z : ι → ℝ}
    (hdet : (finiteMomentGram 3 lam (spectralWeight z)).det ≠ 0) :
    ContDiffAt ℝ ⊤ (fun u : ι → ℝ ↦ threeStepEnergy lam u) z := by
  change ContDiffAt ℝ ⊤
    ((fun w : ι → ℝ ↦ threeStepWeightEnergy lam w) ∘ spectralWeight) z
  exact (contDiffAt_threeStepWeightEnergy lam hdet).comp z
    contDiff_spectralWeight.contDiffAt

end

end ProofProject
