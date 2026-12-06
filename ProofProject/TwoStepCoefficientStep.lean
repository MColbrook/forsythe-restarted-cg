module

public import ProofProject.TwoStepBounds

@[expose] public section


/-!
# Energy-increment bounds for restart-two coefficient changes
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

theorem twoStep_defect_sq_sum {lam y z u : ι → ℝ}
    (hyz : IsTwoStepSpectralBlock lam y z)
    (hzu : IsTwoStepSpectralBlock lam z u) :
    ∑ i, spectralWeight y i *
        (twoBlockProduct lam (spectralWeight y) (spectralWeight z) (lam i) -
          twoMonicEnergy lam (spectralWeight z)) ^ 2 =
      twoMonicEnergy lam (spectralWeight z) *
        (twoMonicEnergy lam (spectralWeight z) -
          twoMonicEnergy lam (spectralWeight y)) := by
  have hzu' := hzu
  dsimp [IsTwoStepSpectralBlock] at hzu'
  have hJ := hzu'.2.2.2.1
  have hv := twoStep_energy_variance hyz hzu
  calc
    ∑ i, spectralWeight y i *
        (twoBlockProduct lam (spectralWeight y) (spectralWeight z) (lam i) -
          twoMonicEnergy lam (spectralWeight z)) ^ 2 =
        twoMonicEnergy lam (spectralWeight z) *
          ((twoMonicEnergy lam (spectralWeight z))⁻¹ *
            ∑ i, spectralWeight y i *
              (twoBlockProduct lam (spectralWeight y) (spectralWeight z) (lam i) -
                twoMonicEnergy lam (spectralWeight z)) ^ 2) := by
      rw [← mul_assoc, mul_inv_cancel₀ hJ.ne', one_mul]
    _ = twoMonicEnergy lam (spectralWeight z) *
        (twoMonicEnergy lam (spectralWeight z) -
          twoMonicEnergy lam (spectralWeight y)) := by rw [← hv]

theorem abs_weighted_defect_sum_le {lam y z u : ι → ℝ}
    (hyz : IsTwoStepSpectralBlock lam y z)
    (hzu : IsTwoStepSpectralBlock lam z u)
    (φ : ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hφ : ∀ i,
      |twoMonicEval lam (spectralWeight y) (lam i) * φ i| ≤ B) :
    |∑ i, spectralWeight y i *
        twoMonicEval lam (spectralWeight y) (lam i) * φ i *
        (twoBlockProduct lam (spectralWeight y) (spectralWeight z) (lam i) -
          twoMonicEnergy lam (spectralWeight z)) ^ 2| ≤
      B * twoMonicEnergy lam (spectralWeight z) *
        (twoMonicEnergy lam (spectralWeight z) -
          twoMonicEnergy lam (spectralWeight y)) := by
  let Δ : ι → ℝ := fun i ↦
    twoBlockProduct lam (spectralWeight y) (spectralWeight z) (lam i) -
      twoMonicEnergy lam (spectralWeight z)
  calc
    |∑ i, spectralWeight y i *
        twoMonicEval lam (spectralWeight y) (lam i) * φ i * Δ i ^ 2| ≤
        ∑ i, |spectralWeight y i *
          twoMonicEval lam (spectralWeight y) (lam i) * φ i * Δ i ^ 2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, spectralWeight y i * B * Δ i ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_mul, abs_mul, abs_sq]
      have hwy : 0 ≤ spectralWeight y i := sq_nonneg _
      rw [abs_of_nonneg hwy]
      calc
        spectralWeight y i *
            |twoMonicEval lam (spectralWeight y) (lam i)| * |φ i| * Δ i ^ 2 =
            spectralWeight y i *
              |twoMonicEval lam (spectralWeight y) (lam i) * φ i| * Δ i ^ 2 := by
          rw [abs_mul]
          ring
        _ ≤ spectralWeight y i * B * Δ i ^ 2 := by
          gcongr
          exact hφ i
    _ = B * ∑ i, spectralWeight y i * Δ i ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = B * twoMonicEnergy lam (spectralWeight z) *
        (twoMonicEnergy lam (spectralWeight z) -
          twoMonicEnergy lam (spectralWeight y)) := by
      rw [twoStep_defect_sq_sum hyz hzu]
      ring

theorem twoStep_double_orthogonality_abs_le {lam y z u v : ι → ℝ}
    (hyz : IsTwoStepSpectralBlock lam y z)
    (hzu : IsTwoStepSpectralBlock lam z u)
    (huv : IsTwoStepSpectralBlock lam u v)
    (c d : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hφ : ∀ i,
      |twoMonicEval lam (spectralWeight y) (lam i) * (c * lam i + d)| ≤ B) :
    |∑ i, spectralWeight u i *
        (twoMonicEval lam (spectralWeight u) (lam i) -
          twoMonicEval lam (spectralWeight y) (lam i)) *
        (c * lam i + d)| ≤
      (B / twoMonicEnergy lam (spectralWeight y)) *
        (twoMonicEnergy lam (spectralWeight z) -
          twoMonicEnergy lam (spectralWeight y)) := by
  have hyz' := hyz
  have hzu' := hzu
  dsimp [IsTwoStepSpectralBlock] at hyz' hzu'
  have hH := hyz'.2.2.2.1
  have hJ := hzu'.2.2.2.1
  rw [twoStep_double_orthogonality hyz hzu huv c d, abs_mul, abs_neg,
    abs_inv, abs_mul]
  have hsum := abs_weighted_defect_sum_le hyz hzu
    (fun i ↦ c * lam i + d) hB hφ
  rw [abs_of_pos hH, abs_of_pos hJ]
  calc
    (twoMonicEnergy lam (spectralWeight y) *
        twoMonicEnergy lam (spectralWeight z))⁻¹ *
      |∑ i, spectralWeight y i *
        twoMonicEval lam (spectralWeight y) (lam i) * (c * lam i + d) *
        (twoBlockProduct lam (spectralWeight y) (spectralWeight z) (lam i) -
          twoMonicEnergy lam (spectralWeight z)) ^ 2| ≤
      (twoMonicEnergy lam (spectralWeight y) *
        twoMonicEnergy lam (spectralWeight z))⁻¹ *
        (B * twoMonicEnergy lam (spectralWeight z) *
          (twoMonicEnergy lam (spectralWeight z) -
            twoMonicEnergy lam (spectralWeight y))) := by
      gcongr
    _ = (B / twoMonicEnergy lam (spectralWeight y)) *
        (twoMonicEnergy lam (spectralWeight z) -
          twoMonicEnergy lam (spectralWeight y)) := by
      field_simp [hH.ne', hJ.ne']

end

end ProofProject
