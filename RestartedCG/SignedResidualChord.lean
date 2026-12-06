module

public import RestartedCG.SignedResidualChordStatement

@[expose] public section


open scoped BigOperators
open ProofProject

namespace RestartedCG

theorem spectralSignedChordIdentity.{u} : SpectralSignedChordIdentity.{u} := by
  intro ι _ s x η₀ η₁ η₂ a₀ a₁ H₀ H₁ hH₀ hH₁ hunit₀ hunit₂ hnorm horth hstep₀ hstep₁
  let P₀ (i : ι) := generalMonicEval s a₀ (x i)
  let P₁ (i : ι) := generalMonicEval s a₁ (x i)
  have hs : ((-1 : ℝ) ^ s) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm s 2, pow_mul]
    norm_num
  have hroot₀ := Real.sqrt_pos.mpr hH₀
  have hroot₁ := Real.sqrt_pos.mpr hH₁
  have htwo (i : ι) : η₂ i = P₀ i * P₁ i / √(H₀ * H₁) * η₀ i := by
    rw [hstep₁ i, hstep₀ i, Real.sqrt_mul hH₀.le]
    change (((-1 : ℝ) ^ s * P₁ i / √H₁) *
      (((-1 : ℝ) ^ s * P₀ i / √H₀) * η₀ i)) = P₀ i * P₁ i / (√H₀ * √H₁) * η₀ i
    field_simp [hroot₀.ne', hroot₁.ne']
    linear_combination P₀ i * P₁ i * η₀ i * hs
  have horth' : (∑ i, η₀ i ^ 2 * P₀ i * (P₁ i - P₀ i)) = 0 := by
    calc
      _ = ∑ i, ∑ j : Fin s, (a₁ j - a₀ j) * (η₀ i ^ 2 * P₀ i * x i ^ (j : ℕ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        change η₀ i ^ 2 * P₀ i *
          (generalMonicEval s a₁ (x i) - generalMonicEval s a₀ (x i)) = _
        rw [generalMonicEval_sub, lowerPolynomialEval, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        simp only [Pi.sub_apply]
        ring
      _ = 0 := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, P₀, horth, mul_zero, Finset.sum_const_zero]
  have hmoment : (∑ i, η₀ i ^ 2 * (P₀ i * P₁ i)) = H₀ := by
    have hdiff : (∑ i, η₀ i ^ 2 * P₀ i * P₁ i) - (∑ i, η₀ i ^ 2 * P₀ i ^ 2) = 0 := by
      rw [← Finset.sum_sub_distrib, ← horth']
      apply Finset.sum_congr rfl
      intro i hi
      ring
    simpa only [P₀, mul_assoc, ← hnorm] using sub_eq_zero.mp hdiff
  have hdot : (∑ i, η₂ i * η₀ i) = √(H₀ / H₁) := by
    calc
      _ = ∑ i, η₀ i ^ 2 * (P₀ i * P₁ i) / √(H₀ * H₁) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [htwo i]
        ring
      _ = H₀ / √(H₀ * H₁) := by rw [← Finset.sum_div, hmoment]
      _ = √(H₀ / H₁) := by
        rw [Real.sqrt_mul hH₀.le, Real.sqrt_div hH₀.le]
        calc
          _ = H₀ / √H₀ / √H₁ := by ring
          _ = _ := by rw [Real.div_sqrt]
  refine ⟨htwo, hdot, ?_⟩
  calc
    _ = ∑ i, (η₂ i ^ 2 + η₀ i ^ 2 - 2 * (η₂ i * η₀ i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hunit₂, hunit₀, hdot]
      ring

end RestartedCG
