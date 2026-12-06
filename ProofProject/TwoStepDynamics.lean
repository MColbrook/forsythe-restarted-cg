module

public import ProofProject.Spectral

@[expose] public section


/-!
# The restart-two spectral dynamics

This file develops the finite probability-vector model used in
Part A. Coefficients are kept explicit, which makes continuity
and all moment identities independent of a choice of polynomial basis.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Squared signed coordinates. -/
def spectralWeight (y : ι → ℝ) : ι → ℝ := fun i ↦ y i ^ 2

/-- A finite weighted moment. -/
def spectralMoment (lam w : ι → ℝ) (j : ℕ) : ℝ :=
  ∑ i, w i * lam i ^ j

/-- The determinant of the moment Gram matrix of `1,t`. -/
def twoMomentDet (lam w : ι → ℝ) : ℝ :=
  spectralMoment lam w 0 * spectralMoment lam w 2 -
    spectralMoment lam w 1 ^ 2

/-- Linear coefficient of the monic orthogonal quadratic. -/
def twoMonicLinearCoeff (lam w : ι → ℝ) : ℝ :=
  (spectralMoment lam w 1 * spectralMoment lam w 2 -
    spectralMoment lam w 0 * spectralMoment lam w 3) / twoMomentDet lam w

/-- Constant coefficient of the monic orthogonal quadratic. -/
def twoMonicConstantCoeff (lam w : ι → ℝ) : ℝ :=
  (spectralMoment lam w 1 * spectralMoment lam w 3 -
    spectralMoment lam w 2 ^ 2) / twoMomentDet lam w

/-- Evaluation of the monic orthogonal quadratic. -/
def twoMonicEval (lam w : ι → ℝ) (t : ℝ) : ℝ :=
  t ^ 2 + twoMonicLinearCoeff lam w * t + twoMonicConstantCoeff lam w

/-- Its squared weighted norm. -/
def twoMonicEnergy (lam w : ι → ℝ) : ℝ :=
  ∑ i, w i * twoMonicEval lam w (lam i) ^ 2

theorem spectralMoment_zero (lam w : ι → ℝ) :
    spectralMoment lam w 0 = ∑ i, w i := by
  simp [spectralMoment]

theorem sum_weight_mul_twoMonicEval (lam w : ι → ℝ) :
    (∑ i, w i * twoMonicEval lam w (lam i)) =
      spectralMoment lam w 2 +
        twoMonicLinearCoeff lam w * spectralMoment lam w 1 +
        twoMonicConstantCoeff lam w * spectralMoment lam w 0 := by
  simp only [twoMonicEval, spectralMoment, pow_zero, mul_one]
  rw [Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem sum_weight_mul_twoMonicEval_mul_lam (lam w : ι → ℝ) :
    (∑ i, w i * twoMonicEval lam w (lam i) * lam i) =
      spectralMoment lam w 3 +
        twoMonicLinearCoeff lam w * spectralMoment lam w 2 +
        twoMonicConstantCoeff lam w * spectralMoment lam w 1 := by
  simp only [twoMonicEval, spectralMoment]
  rw [Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem twoMonic_orthogonal_zero {lam w : ι → ℝ}
    (hdet : twoMomentDet lam w ≠ 0) :
    ∑ i, w i * twoMonicEval lam w (lam i) = 0 := by
  rw [sum_weight_mul_twoMonicEval]
  unfold twoMonicLinearCoeff twoMonicConstantCoeff twoMomentDet
  unfold twoMomentDet at hdet
  have hdet' :
      spectralMoment lam w 2 * spectralMoment lam w 0 -
        spectralMoment lam w 1 ^ 2 ≠ 0 := by
    convert hdet using 1 <;> ring
  field_simp [hdet']
  ring

theorem twoMonic_orthogonal_one {lam w : ι → ℝ}
    (hdet : twoMomentDet lam w ≠ 0) :
    ∑ i, w i * twoMonicEval lam w (lam i) * lam i = 0 := by
  rw [sum_weight_mul_twoMonicEval_mul_lam]
  unfold twoMonicLinearCoeff twoMonicConstantCoeff twoMomentDet
  unfold twoMomentDet at hdet
  have hdet' :
      spectralMoment lam w 2 * spectralMoment lam w 0 -
        spectralMoment lam w 1 ^ 2 ≠ 0 := by
    convert hdet using 1 <;> ring
  field_simp [hdet']
  ring

theorem twoMonic_cross_inner {lam w v : ι → ℝ}
    (hdet : twoMomentDet lam w ≠ 0) :
    ∑ i, w i * twoMonicEval lam w (lam i) * twoMonicEval lam v (lam i) =
      twoMonicEnergy lam w := by
  have h0 := twoMonic_orthogonal_zero (lam := lam) (w := w) hdet
  have h1 := twoMonic_orthogonal_one (lam := lam) (w := w) hdet
  unfold twoMonicEnergy
  have hdiff (t : ℝ) :
      twoMonicEval lam v t - twoMonicEval lam w t =
        (twoMonicLinearCoeff lam v - twoMonicLinearCoeff lam w) * t +
          (twoMonicConstantCoeff lam v - twoMonicConstantCoeff lam w) := by
    simp only [twoMonicEval]
    ring
  calc
    ∑ i, w i * twoMonicEval lam w (lam i) * twoMonicEval lam v (lam i) =
        ∑ i, w i * twoMonicEval lam w (lam i) *
          (twoMonicEval lam w (lam i) +
            ((twoMonicLinearCoeff lam v - twoMonicLinearCoeff lam w) * lam i +
             (twoMonicConstantCoeff lam v - twoMonicConstantCoeff lam w))) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [← hdiff]
            ring
    _ = ∑ i, w i * twoMonicEval lam w (lam i) ^ 2 := by
      have hlin : (∑ i, w i * twoMonicEval lam w (lam i) *
          ((twoMonicLinearCoeff lam v - twoMonicLinearCoeff lam w) * lam i)) = 0 := by
        calc
          _ = (twoMonicLinearCoeff lam v - twoMonicLinearCoeff lam w) *
              (∑ i, w i * twoMonicEval lam w (lam i) * lam i) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro i _
                ring
          _ = 0 := by rw [h1]; ring
      have hconst : (∑ i, w i * twoMonicEval lam w (lam i) *
          (twoMonicConstantCoeff lam v - twoMonicConstantCoeff lam w)) = 0 := by
        calc
          _ = (twoMonicConstantCoeff lam v - twoMonicConstantCoeff lam w) *
              (∑ i, w i * twoMonicEval lam w (lam i)) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro i _
                ring
          _ = 0 := by rw [h0]; ring
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [hlin, hconst]
      simp only [add_zero, zero_add]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- One signed spectral restart-two block. -/
def IsTwoStepSpectralBlock (lam y z : ι → ℝ) : Prop :=
  let w := spectralWeight y
  let H := twoMonicEnergy lam w
  (∑ i, y i ^ 2) = 1 ∧
  twoMomentDet lam w ≠ 0 ∧
  0 < twoMonicConstantCoeff lam w ∧
  0 < H ∧
  ∀ i, z i = twoMonicEval lam w (lam i) * y i / Real.sqrt H

theorem isTwoStepSpectralBlock_unit {lam y z : ι → ℝ}
    (h : IsTwoStepSpectralBlock lam y z) : ∑ i, z i ^ 2 = 1 := by
  dsimp [IsTwoStepSpectralBlock] at h
  obtain ⟨hy, hdet, hb, hH, hz⟩ := h
  have hsqrt : Real.sqrt (twoMonicEnergy lam (spectralWeight y)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hH)
  simp_rw [hz]
  simp_rw [div_pow]
  rw [← Finset.sum_div]
  have hnum :
      (∑ i, (twoMonicEval lam (spectralWeight y) (lam i) * y i) ^ 2) =
        twoMonicEnergy lam (spectralWeight y) := by
    unfold twoMonicEnergy spectralWeight
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hnum, Real.sq_sqrt hH.le]
  exact div_self (ne_of_gt hH)

theorem isTwoStepSpectralBlock_weight_update {lam y z : ι → ℝ}
    (h : IsTwoStepSpectralBlock lam y z) (i : ι) :
    spectralWeight z i =
      spectralWeight y i * twoMonicEval lam (spectralWeight y) (lam i) ^ 2 /
        twoMonicEnergy lam (spectralWeight y) := by
  dsimp [IsTwoStepSpectralBlock] at h
  obtain ⟨-, -, -, hH, hz⟩ := h
  rw [spectralWeight, spectralWeight, hz]
  rw [div_pow, Real.sq_sqrt hH.le]
  ring

end

end ProofProject
