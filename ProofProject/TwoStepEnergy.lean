module

public import ProofProject.TwoStepTrajectory

@[expose] public section


/-!
# Monotone energy for the restart-two spectral map
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

def twoBlockProduct (lam w v : ι → ℝ) (t : ℝ) : ℝ :=
  twoMonicEval lam w t * twoMonicEval lam v t

theorem twoMonicEnergy_le_monicQuadraticEnergy {lam w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hdet : twoMomentDet lam w ≠ 0)
    (a b : ℝ) :
    twoMonicEnergy lam w ≤
      ∑ i, w i * (lam i ^ 2 + a * lam i + b) ^ 2 := by
  have h0 := twoMonic_orthogonal_zero (lam := lam) (w := w) hdet
  have h1 := twoMonic_orthogonal_one (lam := lam) (w := w) hdet
  let L : ι → ℝ := fun i ↦
    (twoMonicLinearCoeff lam w - a) * lam i +
      (twoMonicConstantCoeff lam w - b)
  have hcross : ∑ i, w i * twoMonicEval lam w (lam i) * L i = 0 := by
    dsimp [L]
    calc
      ∑ i, w i * twoMonicEval lam w (lam i) *
          ((twoMonicLinearCoeff lam w - a) * lam i +
            (twoMonicConstantCoeff lam w - b)) =
          (twoMonicLinearCoeff lam w - a) *
              (∑ i, w i * twoMonicEval lam w (lam i) * lam i) +
            (twoMonicConstantCoeff lam w - b) *
              (∑ i, w i * twoMonicEval lam w (lam i)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [h1, h0]; ring
  have hexpand : (∑ i, w i * (lam i ^ 2 + a * lam i + b) ^ 2) =
      twoMonicEnergy lam w + ∑ i, w i * L i ^ 2 := by
    unfold twoMonicEnergy
    calc
      ∑ i, w i * (lam i ^ 2 + a * lam i + b) ^ 2 =
          ∑ i, w i * (twoMonicEval lam w (lam i) - L i) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [L]
        unfold twoMonicEval
        ring
      _ = (∑ i, w i * twoMonicEval lam w (lam i) ^ 2) +
          (∑ i, w i * L i ^ 2) -
            2 * (∑ i, w i * twoMonicEval lam w (lam i) * L i) := by
        rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = (∑ i, w i * twoMonicEval lam w (lam i) ^ 2) +
          ∑ i, w i * L i ^ 2 := by rw [hcross]; ring
  rw [hexpand]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _))

theorem twoMonicEnergy_le_fourthMoment {lam w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hdet : twoMomentDet lam w ≠ 0) :
    twoMonicEnergy lam w ≤ ∑ i, w i * lam i ^ 4 := by
  have h := twoMonicEnergy_le_monicQuadraticEnergy hw hdet 0 0
  refine h.trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem twoStep_product_mean {lam y z : ι → ℝ}
    (h : IsTwoStepSpectralBlock lam y z) :
    ∑ i, spectralWeight y i *
        twoBlockProduct lam (spectralWeight y) (spectralWeight z) (lam i) =
      twoMonicEnergy lam (spectralWeight y) := by
  have h' := h
  dsimp [IsTwoStepSpectralBlock] at h'
  obtain ⟨-, hdet, -, -, -⟩ := h'
  have hc := twoMonic_cross_inner (lam := lam) (w := spectralWeight y)
    (v := spectralWeight z) hdet
  calc
    ∑ i, spectralWeight y i *
        twoBlockProduct lam (spectralWeight y) (spectralWeight z) (lam i) =
        ∑ i, spectralWeight y i *
          twoMonicEval lam (spectralWeight y) (lam i) *
            twoMonicEval lam (spectralWeight z) (lam i) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold twoBlockProduct
      ring
    _ = twoMonicEnergy lam (spectralWeight y) := hc

theorem twoStep_product_second_moment {lam y z : ι → ℝ}
    (h : IsTwoStepSpectralBlock lam y z) :
    ∑ i, spectralWeight y i *
        twoBlockProduct lam (spectralWeight y) (spectralWeight z) (lam i) ^ 2 =
      twoMonicEnergy lam (spectralWeight y) *
        twoMonicEnergy lam (spectralWeight z) := by
  have hv := isTwoStepSpectralBlock_weight_update h
  have h' := h
  dsimp [IsTwoStepSpectralBlock] at h'
  obtain ⟨-, -, -, hH, -⟩ := h'
  rw [show twoMonicEnergy lam (spectralWeight z) =
      ∑ i, spectralWeight z i *
        twoMonicEval lam (spectralWeight z) (lam i) ^ 2 by rfl]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hv i]
  unfold twoBlockProduct
  field_simp [hH.ne']

theorem twoStep_energy_variance {lam y z u : ι → ℝ}
    (hyz : IsTwoStepSpectralBlock lam y z)
    (hzu : IsTwoStepSpectralBlock lam z u) :
    twoMonicEnergy lam (spectralWeight z) -
        twoMonicEnergy lam (spectralWeight y) =
      (twoMonicEnergy lam (spectralWeight z))⁻¹ *
        ∑ i, spectralWeight y i *
          (twoBlockProduct lam (spectralWeight y) (spectralWeight z) (lam i) -
            twoMonicEnergy lam (spectralWeight z)) ^ 2 := by
  have hyz' := hyz
  have hzu' := hzu
  dsimp [IsTwoStepSpectralBlock] at hyz' hzu'
  obtain ⟨hyunit, -, -, hH, -⟩ := hyz'
  obtain ⟨-, -, -, hJ, -⟩ := hzu'
  let w := spectralWeight y
  let q : ι → ℝ := fun i ↦
    twoBlockProduct lam (spectralWeight y) (spectralWeight z) (lam i)
  let H := twoMonicEnergy lam (spectralWeight y)
  let J := twoMonicEnergy lam (spectralWeight z)
  have hwsum : ∑ i, w i = 1 := by simpa [w, spectralWeight] using hyunit
  have hmean : ∑ i, w i * q i = H := by
    simpa [w, q, H] using twoStep_product_mean hyz
  have hsecond : ∑ i, w i * q i ^ 2 = H * J := by
    simpa [w, q, H, J] using twoStep_product_second_moment hyz
  have hvariance : ∑ i, w i * (q i - J) ^ 2 = J * (J - H) := by
    rw [weighted_centered_sq_sum, hsecond, hmean, hwsum]
    ring
  change J - H = J⁻¹ * ∑ i, w i * (q i - J) ^ 2
  rw [hvariance]
  calc
    J - H = 1 * (J - H) := by ring
    _ = (J⁻¹ * J) * (J - H) := by rw [inv_mul_cancel₀ hJ.ne']
    _ = J⁻¹ * (J * (J - H)) := by ring

theorem twoStep_energy_mono {lam y z u : ι → ℝ}
    (hyz : IsTwoStepSpectralBlock lam y z)
    (hzu : IsTwoStepSpectralBlock lam z u) :
    twoMonicEnergy lam (spectralWeight y) ≤
      twoMonicEnergy lam (spectralWeight z) := by
  have hzu' := hzu
  dsimp [IsTwoStepSpectralBlock] at hzu'
  obtain ⟨-, -, -, hJ, -⟩ := hzu'
  have hv := twoStep_energy_variance hyz hzu
  have hsum : 0 ≤ ∑ i, spectralWeight y i *
      (twoBlockProduct lam (spectralWeight y) (spectralWeight z) (lam i) -
        twoMonicEnergy lam (spectralWeight z)) ^ 2 := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hinv : 0 ≤ (twoMonicEnergy lam (spectralWeight z))⁻¹ :=
    inv_nonneg.2 hJ.le
  linarith [mul_nonneg hinv hsum]

theorem twoStep_two_block_recurrence {lam y z u : ι → ℝ}
    (hyz : IsTwoStepSpectralBlock lam y z)
    (hzu : IsTwoStepSpectralBlock lam z u) (i : ι) :
    u i =
      twoBlockProduct lam (spectralWeight y) (spectralWeight z) (lam i) * y i /
        Real.sqrt
          (twoMonicEnergy lam (spectralWeight y) *
            twoMonicEnergy lam (spectralWeight z)) := by
  have hyz' := hyz
  have hzu' := hzu
  dsimp [IsTwoStepSpectralBlock] at hyz' hzu'
  obtain ⟨-, -, -, hH, hyzcoord⟩ := hyz'
  obtain ⟨-, -, -, hJ, hzucord⟩ := hzu'
  rw [hzucord i, hyzcoord i]
  unfold twoBlockProduct
  rw [Real.sqrt_mul hH.le]
  field_simp [(Real.sqrt_pos.2 hH).ne', (Real.sqrt_pos.2 hJ).ne']

theorem twoStep_same_parity_chord {lam y z u : ι → ℝ}
    (hyz : IsTwoStepSpectralBlock lam y z)
    (hzu : IsTwoStepSpectralBlock lam z u) :
    Real.sqrt (twoMonicEnergy lam (spectralWeight z)) -
        Real.sqrt (twoMonicEnergy lam (spectralWeight y)) =
      Real.sqrt (twoMonicEnergy lam (spectralWeight z)) / 2 *
        ∑ i, (u i - y i) ^ 2 := by
  have hyz' := hyz
  have hzu' := hzu
  dsimp [IsTwoStepSpectralBlock] at hyz' hzu'
  obtain ⟨hyunit, -, -, hH, -⟩ := hyz'
  obtain ⟨-, -, -, hJ, -⟩ := hzu'
  have huunit : ∑ i, u i ^ 2 = 1 := isTwoStepSpectralBlock_unit hzu
  have hrec := twoStep_two_block_recurrence hyz hzu
  have hdot : ∑ i, y i * u i =
      Real.sqrt (twoMonicEnergy lam (spectralWeight y)) /
        Real.sqrt (twoMonicEnergy lam (spectralWeight z)) := by
    let H := twoMonicEnergy lam (spectralWeight y)
    let J := twoMonicEnergy lam (spectralWeight z)
    have hmean := twoStep_product_mean hyz
    rw [show (∑ i, y i * u i) =
        (Real.sqrt (H * J))⁻¹ *
          ∑ i, spectralWeight y i *
            twoBlockProduct lam (spectralWeight y) (spectralWeight z) (lam i) by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hrec i]
      dsimp [H, J, spectralWeight]
      field_simp [(Real.sqrt_pos.2 (mul_pos hH hJ)).ne']]
    rw [hmean]
    dsimp [H, J]
    rw [Real.sqrt_mul hH.le]
    field_simp [(Real.sqrt_pos.2 hH).ne', (Real.sqrt_pos.2 hJ).ne']
    rw [Real.sq_sqrt hH.le]
  have hchord : ∑ i, (u i - y i) ^ 2 =
      2 - 2 * (∑ i, y i * u i) := by
    calc
      ∑ i, (u i - y i) ^ 2 =
          (∑ i, u i ^ 2) + (∑ i, y i ^ 2) -
            2 * (∑ i, y i * u i) := by
        rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 2 - 2 * (∑ i, y i * u i) := by rw [huunit, hyunit]; ring
  rw [hchord, hdot]
  field_simp [(Real.sqrt_pos.2 hJ).ne']

end

end ProofProject
