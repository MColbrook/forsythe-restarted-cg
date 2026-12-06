module

public import ProofProject.ThreeStepDynamics

@[expose] public section


/-!
# The restart-three map on squared spectral weights

This is the weight-side form of the canonical cubic update already packaged by
`IsThreeStepSpectralBlock`.  It records the one-block map, its two-block
return, and the elementary simplex and support facts used by the limiting-face
dynamics.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Evaluation of the canonical monic cubic constructed directly from a
spectral weight. -/
def threeStepWeightEval (lam w : ι → ℝ) (t : ℝ) : ℝ :=
  generalMonicEval 3 (generalMonicCoefficients 3 lam w) t

/-- Squared weighted norm of the canonical monic cubic. -/
def threeStepWeightEnergy (lam w : ι → ℝ) : ℝ :=
  cubicMonicEnergy lam w (generalMonicCoefficients 3 lam w)

/-- One exact restart-three update on squared spectral weights. -/
def threeStepWeightMap (lam w : ι → ℝ) : ι → ℝ := fun i ↦
  w i * threeStepWeightEval lam w (lam i) ^ 2 /
    threeStepWeightEnergy lam w

/-- The two-block return on squared spectral weights. -/
def threeStepWeightReturn (lam w : ι → ℝ) : ι → ℝ :=
  threeStepWeightMap lam (threeStepWeightMap lam w)

@[simp]
theorem threeStepWeightEval_spectralWeight (lam y : ι → ℝ) (t : ℝ) :
    threeStepWeightEval lam (spectralWeight y) t = threeStepEval lam y t := by
  rfl

@[simp]
theorem threeStepWeightEnergy_spectralWeight (lam y : ι → ℝ) :
    threeStepWeightEnergy lam (spectralWeight y) = threeStepEnergy lam y := by
  rfl

theorem spectralWeight_eq_threeStepWeightMap
    {lam y z : ι → ℝ} (h : IsThreeStepSpectralBlock lam y z) :
    spectralWeight z = threeStepWeightMap lam (spectralWeight y) := by
  funext i
  simpa [threeStepWeightMap] using
    isThreeStepSpectralBlock_weight_update h i

theorem spectralWeight_eq_threeStepWeightReturn
    {lam y z u : ι → ℝ}
    (hyz : IsThreeStepSpectralBlock lam y z)
    (hzu : IsThreeStepSpectralBlock lam z u) :
    spectralWeight u = threeStepWeightReturn lam (spectralWeight y) := by
  calc
    spectralWeight u = threeStepWeightMap lam (spectralWeight z) :=
      spectralWeight_eq_threeStepWeightMap hzu
    _ = threeStepWeightReturn lam (spectralWeight y) := by
      rw [spectralWeight_eq_threeStepWeightMap hyz]
      rfl

theorem threeStepOrbit_weight_return
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (k : ℕ) :
    spectralWeight (y (k + 2)) =
      threeStepWeightReturn lam (spectralWeight (y k)) := by
  simpa [Nat.add_assoc] using
    spectralWeight_eq_threeStepWeightReturn (hblock k) (hblock (k + 1))

theorem threeStepWeightMap_nonneg
    {lam w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (i : ι) :
    0 ≤ threeStepWeightMap lam w i := by
  unfold threeStepWeightMap threeStepWeightEnergy cubicMonicEnergy
  exact div_nonneg (mul_nonneg (hw i) (sq_nonneg _))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (sq_nonneg _))

theorem threeStepWeightMap_pos
    {lam w : ι → ℝ} {i : ι}
    (hwi : 0 < w i)
    (heval : threeStepWeightEval lam w (lam i) ≠ 0)
    (hH : 0 < threeStepWeightEnergy lam w) :
    0 < threeStepWeightMap lam w i := by
  unfold threeStepWeightMap
  exact div_pos (mul_pos hwi (sq_pos_of_ne_zero heval)) hH

theorem threeStepWeightMap_sum
    {lam w : ι → ℝ} (hH : threeStepWeightEnergy lam w ≠ 0) :
    ∑ i, threeStepWeightMap lam w i = 1 := by
  unfold threeStepWeightMap threeStepWeightEnergy cubicMonicEnergy
  rw [← Finset.sum_div]
  exact div_self hH

theorem threeStepWeightMap_zero_of_zero
    {lam w : ι → ℝ} {i : ι} (hi : w i = 0) :
    threeStepWeightMap lam w i = 0 := by
  simp [threeStepWeightMap, hi]

theorem threeStepWeightMap_supported
    [DecidableEq ι] {lam w : ι → ℝ} {S : Finset ι}
    (hw : ∀ i ∉ S, w i = 0) :
    ∀ i ∉ S, threeStepWeightMap lam w i = 0 := by
  intro i hi
  exact threeStepWeightMap_zero_of_zero (hw i hi)

theorem threeStepWeightReturn_nonneg
    {lam w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (i : ι) :
    0 ≤ threeStepWeightReturn lam w i := by
  unfold threeStepWeightReturn
  exact threeStepWeightMap_nonneg
    (fun j ↦ threeStepWeightMap_nonneg hw j) i

theorem threeStepWeightReturn_sum
    {lam w : ι → ℝ}
    (hH : threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0) :
    ∑ i, threeStepWeightReturn lam w i = 1 := by
  exact threeStepWeightMap_sum hH

theorem threeStepWeightReturn_zero_of_zero
    {lam w : ι → ℝ} {i : ι} (hi : w i = 0) :
    threeStepWeightReturn lam w i = 0 := by
  apply threeStepWeightMap_zero_of_zero
  exact threeStepWeightMap_zero_of_zero hi

theorem threeStepWeightReturn_supported
    [DecidableEq ι] {lam w : ι → ℝ} {S : Finset ι}
    (hw : ∀ i ∉ S, w i = 0) :
    ∀ i ∉ S, threeStepWeightReturn lam w i = 0 := by
  intro i hi
  exact threeStepWeightReturn_zero_of_zero (hw i hi)

end

end ProofProject
