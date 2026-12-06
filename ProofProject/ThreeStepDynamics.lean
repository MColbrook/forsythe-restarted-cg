module

public import ProofProject.ThreeStepRecognition
public import ProofProject.GeneralMonic
public import ProofProject.MomentPositivity

@[expose] public section


/-!
# Canonical restart-three spectral dynamics

The one-block recognition witness is unique.  We therefore express every
cubic, energy, weight update, and two-block identity through the canonical
degree-three moment solve.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

def threeStepCoefficients (lam y : ι → ℝ) : Fin 3 → ℝ :=
  generalMonicCoefficients 3 lam (spectralWeight y)

def threeStepEval (lam y : ι → ℝ) (t : ℝ) : ℝ :=
  generalMonicEval 3 (threeStepCoefficients lam y) t

def threeStepEnergy (lam y : ι → ℝ) : ℝ :=
  cubicMonicEnergy lam (spectralWeight y) (threeStepCoefficients lam y)

def threeStepBlockProduct (lam y z : ι → ℝ) (t : ℝ) : ℝ :=
  threeStepEval lam y t * threeStepEval lam z t

/-- Every existential cubic witness in a recognized block is the canonical
moment-Gram solution. -/
theorem isThreeStepSpectralBlock_canonical {lam y z : ι → ℝ}
    (h : IsThreeStepSpectralBlock lam y z) :
    (∑ i, y i ^ 2) = 1 ∧
    (finiteMomentGram 3 lam (spectralWeight y)).PosDef ∧
    threeStepCoefficients lam y 0 < 0 ∧
    (∀ j : Fin 3,
      ∑ i, spectralWeight y i * threeStepEval lam y (lam i) *
        lam i ^ (j : ℕ) = 0) ∧
    0 < threeStepEnergy lam y ∧
    ∀ i, z i =
      -(threeStepEval lam y (lam i) * y i) /
        Real.sqrt (threeStepEnergy lam y) := by
  dsimp [IsThreeStepSpectralBlock] at h
  obtain ⟨a, hy, hG, ha0, haorth, hH, hz⟩ := h
  have hdet : (finiteMomentGram 3 lam (spectralWeight y)).det ≠ 0 :=
    (hG.det_pos).ne'
  have haeq : a = threeStepCoefficients lam y := by
    unfold threeStepCoefficients
    exact generalMonicCoefficients_eq_of_orthogonal hdet haorth
  subst a
  exact ⟨hy, hG, ha0, by simpa [threeStepEval] using haorth,
    by simpa [threeStepEnergy] using hH,
    by simpa [threeStepEval, threeStepEnergy] using hz⟩

theorem isThreeStepSpectralBlock_source_unit {lam y z : ι → ℝ}
    (h : IsThreeStepSpectralBlock lam y z) : ∑ i, y i ^ 2 = 1 :=
  (isThreeStepSpectralBlock_canonical h).1

theorem isThreeStepSpectralBlock_gram_posDef {lam y z : ι → ℝ}
    (h : IsThreeStepSpectralBlock lam y z) :
    (finiteMomentGram 3 lam (spectralWeight y)).PosDef :=
  (isThreeStepSpectralBlock_canonical h).2.1

theorem isThreeStepSpectralBlock_constantCoeff_neg {lam y z : ι → ℝ}
    (h : IsThreeStepSpectralBlock lam y z) :
    threeStepCoefficients lam y 0 < 0 :=
  (isThreeStepSpectralBlock_canonical h).2.2.1

theorem isThreeStepSpectralBlock_orthogonal {lam y z : ι → ℝ}
    (h : IsThreeStepSpectralBlock lam y z) (j : Fin 3) :
    ∑ i, spectralWeight y i * threeStepEval lam y (lam i) *
      lam i ^ (j : ℕ) = 0 :=
  (isThreeStepSpectralBlock_canonical h).2.2.2.1 j

theorem isThreeStepSpectralBlock_energy_pos {lam y z : ι → ℝ}
    (h : IsThreeStepSpectralBlock lam y z) : 0 < threeStepEnergy lam y :=
  (isThreeStepSpectralBlock_canonical h).2.2.2.2.1

theorem isThreeStepSpectralBlock_eq {lam y z : ι → ℝ}
    (h : IsThreeStepSpectralBlock lam y z) (i : ι) :
    z i = -(threeStepEval lam y (lam i) * y i) /
      Real.sqrt (threeStepEnergy lam y) :=
  (isThreeStepSpectralBlock_canonical h).2.2.2.2.2 i

theorem isThreeStepSpectralBlock_weight_update {lam y z : ι → ℝ}
    (h : IsThreeStepSpectralBlock lam y z) (i : ι) :
    spectralWeight z i = spectralWeight y i *
      threeStepEval lam y (lam i) ^ 2 / threeStepEnergy lam y := by
  have hH := isThreeStepSpectralBlock_energy_pos h
  unfold spectralWeight
  rw [isThreeStepSpectralBlock_eq h i]
  rw [div_pow, Real.sq_sqrt hH.le]
  ring

theorem threeStep_product_mean {lam y z : ι → ℝ}
    (h : IsThreeStepSpectralBlock lam y z) :
    ∑ i, spectralWeight y i * threeStepBlockProduct lam y z (lam i) =
      threeStepEnergy lam y := by
  let a := threeStepCoefficients lam y
  let b := threeStepCoefficients lam z
  have hcross : ∑ i, spectralWeight y i * threeStepEval lam y (lam i) *
      lowerPolynomialEval (b - a) (lam i) = 0 := by
    apply generalMonic_orthogonal_lowerPolynomial
    intro j
    simpa [threeStepEval, a] using isThreeStepSpectralBlock_orthogonal h j
  unfold threeStepBlockProduct threeStepEnergy cubicMonicEnergy
  calc
    (∑ i, spectralWeight y i *
        (threeStepEval lam y (lam i) * threeStepEval lam z (lam i))) =
        (∑ i, spectralWeight y i * threeStepEval lam y (lam i) ^ 2) +
          ∑ i, spectralWeight y i * threeStepEval lam y (lam i) *
            lowerPolynomialEval (b - a) (lam i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hd := generalMonicEval_sub b a (lam i)
      change threeStepEval lam z (lam i) - threeStepEval lam y (lam i) =
        lowerPolynomialEval (b - a) (lam i) at hd
      rw [← hd]
      ring
    _ = ∑ i, spectralWeight y i * threeStepEval lam y (lam i) ^ 2 := by
      rw [hcross, add_zero]

theorem threeStep_product_second_moment {lam y z : ι → ℝ}
    (h : IsThreeStepSpectralBlock lam y z) :
    ∑ i, spectralWeight y i * threeStepBlockProduct lam y z (lam i) ^ 2 =
      threeStepEnergy lam y * threeStepEnergy lam z := by
  have hH := isThreeStepSpectralBlock_energy_pos h
  rw [show threeStepEnergy lam z =
      ∑ i, spectralWeight z i * threeStepEval lam z (lam i) ^ 2 by rfl]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [isThreeStepSpectralBlock_weight_update h i]
  unfold threeStepBlockProduct
  field_simp [hH.ne']

theorem threeStep_energy_variance {lam y z u : ι → ℝ}
    (hyz : IsThreeStepSpectralBlock lam y z)
    (hzu : IsThreeStepSpectralBlock lam z u) :
    threeStepEnergy lam z - threeStepEnergy lam y =
      (threeStepEnergy lam z)⁻¹ *
        ∑ i, spectralWeight y i *
          (threeStepBlockProduct lam y z (lam i) - threeStepEnergy lam z) ^ 2 := by
  let w := spectralWeight y
  let q : ι → ℝ := fun i ↦ threeStepBlockProduct lam y z (lam i)
  let H := threeStepEnergy lam y
  let J := threeStepEnergy lam z
  have hJ := isThreeStepSpectralBlock_energy_pos hzu
  have hwsum : ∑ i, w i = 1 := by
    simpa [w, spectralWeight] using isThreeStepSpectralBlock_source_unit hyz
  have hmean : ∑ i, w i * q i = H := by
    simpa [w, q, H] using threeStep_product_mean hyz
  have hsecond : ∑ i, w i * q i ^ 2 = H * J := by
    simpa [w, q, H, J] using threeStep_product_second_moment hyz
  have hvariance : ∑ i, w i * (q i - J) ^ 2 = J * (J - H) := by
    rw [weighted_centered_sq_sum, hsecond, hmean, hwsum]
    ring
  change J - H = J⁻¹ * ∑ i, w i * (q i - J) ^ 2
  rw [hvariance]
  calc
    J - H = 1 * (J - H) := by ring
    _ = (J⁻¹ * J) * (J - H) := by rw [inv_mul_cancel₀ hJ.ne']
    _ = J⁻¹ * (J * (J - H)) := by ring

theorem threeStep_energy_mono {lam y z u : ι → ℝ}
    (hyz : IsThreeStepSpectralBlock lam y z)
    (hzu : IsThreeStepSpectralBlock lam z u) :
    threeStepEnergy lam y ≤ threeStepEnergy lam z := by
  have hJ := isThreeStepSpectralBlock_energy_pos hzu
  have hv := threeStep_energy_variance hyz hzu
  have hsum : 0 ≤ ∑ i, spectralWeight y i *
      (threeStepBlockProduct lam y z (lam i) - threeStepEnergy lam z) ^ 2 := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hinv : 0 ≤ (threeStepEnergy lam z)⁻¹ := inv_nonneg.2 hJ.le
  linarith [mul_nonneg hinv hsum]

theorem threeStep_two_block_recurrence {lam y z u : ι → ℝ}
    (hyz : IsThreeStepSpectralBlock lam y z)
    (hzu : IsThreeStepSpectralBlock lam z u) (i : ι) :
    u i = threeStepBlockProduct lam y z (lam i) * y i /
      Real.sqrt (threeStepEnergy lam y * threeStepEnergy lam z) := by
  have hH := isThreeStepSpectralBlock_energy_pos hyz
  have hJ := isThreeStepSpectralBlock_energy_pos hzu
  rw [isThreeStepSpectralBlock_eq hzu i,
    isThreeStepSpectralBlock_eq hyz i]
  unfold threeStepBlockProduct
  rw [Real.sqrt_mul hH.le]
  field_simp [(Real.sqrt_pos.2 hH).ne', (Real.sqrt_pos.2 hJ).ne']

theorem threeStep_same_parity_chord {lam y z u : ι → ℝ}
    (hyz : IsThreeStepSpectralBlock lam y z)
    (hzu : IsThreeStepSpectralBlock lam z u) :
    Real.sqrt (threeStepEnergy lam z) - Real.sqrt (threeStepEnergy lam y) =
      Real.sqrt (threeStepEnergy lam z) / 2 * ∑ i, (u i - y i) ^ 2 := by
  have hyunit := isThreeStepSpectralBlock_source_unit hyz
  have huunit := isThreeStepSpectralBlock_unit hzu
  have hH := isThreeStepSpectralBlock_energy_pos hyz
  have hJ := isThreeStepSpectralBlock_energy_pos hzu
  have hrec := threeStep_two_block_recurrence hyz hzu
  have hdot : ∑ i, y i * u i =
      Real.sqrt (threeStepEnergy lam y) / Real.sqrt (threeStepEnergy lam z) := by
    let H := threeStepEnergy lam y
    let J := threeStepEnergy lam z
    have hmean := threeStep_product_mean hyz
    rw [show (∑ i, y i * u i) =
        (Real.sqrt (H * J))⁻¹ *
          ∑ i, spectralWeight y i * threeStepBlockProduct lam y z (lam i) by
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
      2 - 2 * ∑ i, y i * u i := by
    calc
      (∑ i, (u i - y i) ^ 2) =
          (∑ i, u i ^ 2) + (∑ i, y i ^ 2) - 2 * (∑ i, y i * u i) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 2 - 2 * ∑ i, y i * u i := by rw [huunit, hyunit]; ring
  rw [hchord, hdot]
  field_simp [(Real.sqrt_pos.2 hJ).ne']

end

end ProofProject
