module

public import RestartedCG.DistinctSpectralBridgeSignedStatement
public import RestartedCG.DistinctSpectralBridge

@[expose] public section


open scoped BigOperators
open Polynomial ProofProject

namespace RestartedCG

noncomputable section

theorem spdSignedMonicBlock : SPDSignedMonicBlock := by
  intro n s A hA b x y hr hr' hmin J w w'
  obtain ⟨hx, hw, _, _, R, hR0, hdeg, hmom, hH, hstep, _, hSigned⟩ :=
    spdDistinctSpectralBlock A hA b x y hr hr' hmin
  obtain ⟨_, a, κ, hκ, hEval, hMon, hScale, hK, hStep⟩ :=
    monicSpectralNormalization s (fun μ : J ↦ (μ : ℝ)) w w' R hdeg hmom hH hstep
  let H : ℝ := ∑ μ : J, w μ * R.eval (μ : ℝ) ^ 2
  let K : ℝ := ∑ μ : J, w μ * generalMonicEval s a (μ : ℝ) ^ 2
  let P := orbitMonicPolynomial s a
  have hPcoeff (j : ℕ) (hj : s ≤ j) : P.coeff j = (if j = s then 1 else 0) := by
    dsimp only [P, orbitMonicPolynomial]
    rw [coeff_add, finsetSum_coeff]
    have hz : (∑ i : Fin s, (C (a i) * X ^ (i : ℕ)).coeff j) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [coeff_C_mul, coeff_X_pow, if_neg (by have := i.isLt; omega), mul_zero]
    rw [hz, add_zero, coeff_X_pow]
  have hPdeg : P.natDegree ≤ s := natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
    rw [hPcoeff j hj.le, if_neg hj.ne']
  have hPtop : P.coeff s = 1 := by rw [hPcoeff s le_rfl, if_pos rfl]
  have hPm := monic_of_natDegree_le_of_coeff_eq_one s hPdeg hPtop
  have hPd := natDegree_eq_of_le_of_coeff_ne_zero hPdeg (by rw [hPtop]; exact one_ne_zero)
  have hPeval (t : ℝ) : P.eval t = generalMonicEval s a t := by
    simp only [P, orbitMonicPolynomial, generalMonicEval, lowerPolynomialEval,
      eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
  have hκsign : 0 < (-1 : ℝ) ^ s * κ := by
    have hs0 := positiveNodeMonicSign s (fun μ : J ↦ (μ : ℝ)) w P hPm hPd hx
      (fun μ ↦ (hw μ).1) (by simpa only [hPeval] using hMon)
      (by simpa only [hPeval] using hK)
    simpa only [hPeval, hEval, hR0, mul_one] using hs0
  have hκabs : (-1 : ℝ) ^ s * κ = |κ| := by
    have hs : ((-1 : ℝ) ^ s * κ) ^ 2 = |κ| ^ 2 := by
      rw [sq_abs, mul_pow, ← pow_mul, mul_comm s, pow_mul]
      norm_num
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
    · exact he
    · linarith [abs_nonneg κ]
  have hsqrt : √K = |κ| * √H := by
    change K = κ ^ 2 * H at hScale
    rw [hScale, Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq_eq_abs]
  have hquot (t : ℝ) : (-1 : ℝ) ^ s * generalMonicEval s a t / √K = R.eval t / √H := by
    rw [hEval, hsqrt, ← mul_assoc, hκabs]
    field_simp [abs_ne_zero.mpr hκ, (Real.sqrt_pos.mpr hH).ne']
  refine ⟨a, hK, hStep, hMon, ?_⟩
  intro i
  change spectralCoords hA.isHermitian (normalizedResidual A b y) i =
    (((-1 : ℝ) ^ s * generalMonicEval s a (hA.isHermitian.eigenvalues i)) / √K) *
      spectralCoords hA.isHermitian (normalizedResidual A b x) i
  rw [hquot]
  exact hSigned i

end

end RestartedCG
