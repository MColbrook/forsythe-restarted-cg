module

public import ProofProject.MomentPositivity

@[expose] public section


/-!
# Recognition of an exact two-step spectral block

This is the finite algebraic bridge from a Galerkin residual polynomial,
normalised with its CG sign, to the monic quadratic map.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

def quadraticResidualEval (c₀ c₁ t : ℝ) : ℝ :=
  1 - c₀ * t - c₁ * t ^ 2

theorem sum_weight_quadraticResidualEval (lam w : ι → ℝ) (c₀ c₁ : ℝ) :
    ∑ i, w i * quadraticResidualEval c₀ c₁ (lam i) =
      spectralMoment lam w 0 - c₀ * spectralMoment lam w 1 -
        c₁ * spectralMoment lam w 2 := by
  unfold quadraticResidualEval spectralMoment
  simp only [pow_zero, mul_one, pow_one]
  rw [Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem sum_weight_quadraticResidualEval_mul_lam
    (lam w : ι → ℝ) (c₀ c₁ : ℝ) :
    ∑ i, w i * quadraticResidualEval c₀ c₁ (lam i) * lam i =
      spectralMoment lam w 1 - c₀ * spectralMoment lam w 2 -
        c₁ * spectralMoment lam w 3 := by
  unfold quadraticResidualEval spectralMoment
  simp only [pow_one]
  rw [Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem quadraticResidual_eq_twoMonicEval {lam w : ι → ℝ} {c₀ c₁ : ℝ}
    (hdet : twoMomentDet lam w ≠ 0)
    (hp₀ : ∑ i, w i * quadraticResidualEval c₀ c₁ (lam i) = 0)
    (hp₁ : ∑ i, w i * quadraticResidualEval c₀ c₁ (lam i) * lam i = 0) :
    ∀ t, quadraticResidualEval c₀ c₁ t =
      (-c₁) * twoMonicEval lam w t := by
  rw [sum_weight_quadraticResidualEval] at hp₀
  rw [sum_weight_quadraticResidualEval_mul_lam] at hp₁
  have hm₀ : spectralMoment lam w 0 =
      c₀ * spectralMoment lam w 1 + c₁ * spectralMoment lam w 2 := by
    linarith
  have hm₁ : spectralMoment lam w 1 =
      c₀ * spectralMoment lam w 2 + c₁ * spectralMoment lam w 3 := by
    linarith
  have hconst : (-c₁) * twoMonicConstantCoeff lam w = 1 := by
    unfold twoMonicConstantCoeff twoMomentDet
    have hdet' : spectralMoment lam w 0 * spectralMoment lam w 2 -
        spectralMoment lam w 1 ^ 2 ≠ 0 := by
      simpa [twoMomentDet] using hdet
    rw [← mul_div_assoc]
    apply (div_eq_iff hdet').2
    rw [hm₀, hm₁]
    ring
  have hlinear : (-c₁) * twoMonicLinearCoeff lam w = -c₀ := by
    unfold twoMonicLinearCoeff twoMomentDet
    have hdet' : spectralMoment lam w 0 * spectralMoment lam w 2 -
        spectralMoment lam w 1 ^ 2 ≠ 0 := by
      simpa [twoMomentDet] using hdet
    rw [← mul_div_assoc]
    apply (div_eq_iff hdet').2
    rw [hm₀, hm₁]
    ring
  intro t
  unfold quadraticResidualEval twoMonicEval
  calc
    1 - c₀ * t - c₁ * t ^ 2 =
        (-c₁) * t ^ 2 + (-c₀) * t + 1 := by ring
    _ = (-c₁) * t ^ 2 +
        ((-c₁) * twoMonicLinearCoeff lam w) * t +
          (-c₁) * twoMonicConstantCoeff lam w := by rw [hlinear, hconst]
    _ = (-c₁) *
        (t ^ 2 + twoMonicLinearCoeff lam w * t +
          twoMonicConstantCoeff lam w) := by ring

theorem quadraticResidual_leading_ne_zero {lam w : ι → ℝ} {c₀ c₁ : ℝ}
    (hdet : twoMomentDet lam w ≠ 0)
    (hp₀ : ∑ i, w i * quadraticResidualEval c₀ c₁ (lam i) = 0)
    (hp₁ : ∑ i, w i * quadraticResidualEval c₀ c₁ (lam i) * lam i = 0) :
    c₁ ≠ 0 := by
  intro hc₁
  rw [sum_weight_quadraticResidualEval] at hp₀
  rw [sum_weight_quadraticResidualEval_mul_lam] at hp₁
  rw [hc₁, zero_mul, sub_zero] at hp₀ hp₁
  have hm₀ : spectralMoment lam w 0 = c₀ * spectralMoment lam w 1 := by linarith
  have hm₁ : spectralMoment lam w 1 = c₀ * spectralMoment lam w 2 := by linarith
  apply hdet
  unfold twoMomentDet
  rw [hm₀, hm₁]
  ring

theorem isTwoStepSpectralBlock_of_orthogonal_quadratic
    {lam y z : ι → ℝ} {c₀ c₁ scale : ℝ}
    (hlam : ∀ i, 0 < lam i)
    (hy : ∑ i, y i ^ 2 = 1)
    (hzunit : ∑ i, z i ^ 2 = 1)
    (hscale : 0 < scale)
    (hz : ∀ i, z i = scale * quadraticResidualEval c₀ c₁ (lam i) * y i)
    (hp₀ : ∑ i, y i ^ 2 * quadraticResidualEval c₀ c₁ (lam i) = 0)
    (hp₁ : ∑ i, y i ^ 2 * quadraticResidualEval c₀ c₁ (lam i) * lam i = 0) :
    IsTwoStepSpectralBlock lam y z := by
  let w := spectralWeight y
  have hw : ∀ i, 0 ≤ w i := fun i ↦ by
    dsimp [w, spectralWeight]
    exact sq_nonneg _
  have hwsum : ∑ i, w i = 1 := by simpa [w, spectralWeight] using hy
  have hdetpos : 0 < twoMomentDet lam w := by
    have hdetnonneg := twoMomentDet_nonneg (lam := lam) hw hwsum
    apply lt_of_le_of_ne hdetnonneg
    intro hdetzero
    have hconst := (twoMomentDet_eq_zero_iff hw hwsum).mp hdetzero.symm
    let m := spectralMoment lam w 1
    have hp_at_m : quadraticResidualEval c₀ c₁ m = 0 := by
      have hp₀' : ∑ i, w i * quadraticResidualEval c₀ c₁ (lam i) = 0 := by
        simpa [w, spectralWeight] using hp₀
      calc
        quadraticResidualEval c₀ c₁ m =
            ∑ i, w i * quadraticResidualEval c₀ c₁ m := by
          rw [← Finset.sum_mul, hwsum, one_mul]
        _ = ∑ i, w i * quadraticResidualEval c₀ c₁ (lam i) := by
          apply Finset.sum_congr rfl
          intro i _
          rcases hconst i with hwi | hi
          · rw [hwi, zero_mul, zero_mul]
          · rw [hi]
        _ = 0 := hp₀'
    have hz0 : z = 0 := by
      funext i
      rw [hz i]
      rcases hconst i with hwi | hi
      · have hyi : y i = 0 := by
          dsimp [w, spectralWeight] at hwi
          exact sq_eq_zero_iff.mp hwi
        rw [hyi, mul_zero]
        simp
      · rw [hi, hp_at_m, mul_zero, zero_mul]
        simp
    have : (0 : ℝ) = 1 := by simpa [hz0] using hzunit
    norm_num at this
  have hdet : twoMomentDet lam w ≠ 0 := ne_of_gt hdetpos
  have hc₁ : c₁ ≠ 0 := quadraticResidual_leading_ne_zero hdet
    (by simpa [w, spectralWeight] using hp₀)
    (by simpa [w, spectralWeight] using hp₁)
  have hpmono := quadraticResidual_eq_twoMonicEval hdet
    (by simpa [w, spectralWeight] using hp₀)
    (by simpa [w, spectralWeight] using hp₁)
  have hb : 0 < twoMonicConstantCoeff lam w := by
    unfold twoMonicConstantCoeff
    exact div_pos (shiftedMomentDet_pos hlam hw hwsum hdetpos) hdetpos
  have hgamma : 0 < -c₁ := by
    have hconst := congrArg (fun t ↦ t) (hpmono 0)
    simp [quadraticResidualEval, twoMonicEval] at hconst
    nlinarith
  let delta := scale * (-c₁)
  have hdelta : 0 < delta := mul_pos hscale hgamma
  have hzmono : ∀ i, z i = delta * twoMonicEval lam w (lam i) * y i := by
    intro i
    rw [hz i, hpmono]
    dsimp [delta]
    ring
  have hunit_energy : delta ^ 2 * twoMonicEnergy lam w = 1 := by
    rw [← hzunit]
    unfold twoMonicEnergy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hzmono i]
    dsimp [w, spectralWeight]
    ring
  have hH : 0 < twoMonicEnergy lam w := by
    have hdelta_sq : 0 < delta ^ 2 := sq_pos_of_pos hdelta
    nlinarith
  have hsqrt : 0 < Real.sqrt (twoMonicEnergy lam w) := Real.sqrt_pos.2 hH
  have hprod : delta * Real.sqrt (twoMonicEnergy lam w) = 1 := by
    have hsquare : (delta * Real.sqrt (twoMonicEnergy lam w)) ^ 2 = 1 := by
      rw [mul_pow, Real.sq_sqrt hH.le]
      exact hunit_energy
    nlinarith [mul_pos hdelta hsqrt]
  have hdelta_inv : delta = 1 / Real.sqrt (twoMonicEnergy lam w) :=
    (eq_div_iff hsqrt.ne').2 hprod
  dsimp [IsTwoStepSpectralBlock]
  refine ⟨hy, hdet, hb, hH, ?_⟩
  intro i
  rw [hzmono i]
  have hdelta_inv' : delta =
      1 / Real.sqrt (twoMonicEnergy lam (spectralWeight y)) := by
    simpa [w] using hdelta_inv
  rw [hdelta_inv']
  ring

end

end ProofProject
