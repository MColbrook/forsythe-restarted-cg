module

public import ProofProject.SixNodePositiveQuadraticGcdPrimaryStraightenedCharts

@[expose] public section


/-!
# Positive quadratic-gcd diagonal algebra

The positive collision has no spectral endpoint factor to cancel.  Instead,
the exact recovered-quadratic update identifies the cubic product defect with
the monic quotient of `D * U`.  When one current moving-root normal vanishes,
that quotient is a scalar multiple of the divided difference at the other
recovered root.
-/

namespace ProofProject

noncomputable section

open Polynomial

set_option maxHeartbeats 4000000

/-- A displayed monic division with a sufficiently small remainder determines
the monic quotient. -/
theorem divByMonic_eq_of_factor_remainder_natDegree_lt
    {G K T R : ℝ[X]} {n : ℕ}
    (hK : K.IsMonicOfDegree n)
    (hR : R.natDegree < n)
    (hfactor : G = K * T + R) :
    G /ₘ K = T := by
  have hdegree : R.degree < K.degree := by
    by_cases hRzero : R = 0
    · rw [hRzero, Polynomial.degree_zero,
        Polynomial.degree_eq_natDegree hK.monic.ne_zero,
        hK.natDegree_eq]
      exact WithBot.bot_lt_coe n
    · rw [Polynomial.degree_eq_natDegree hRzero,
        Polynomial.degree_eq_natDegree hK.monic.ne_zero,
        hK.natDegree_eq]
      exact_mod_cast hR
  exact (Polynomial.div_modByMonic_unique T R hK.monic
    ⟨by rw [add_comm]; exact hfactor.symm, hdegree⟩).1

/-- Exact product defect extracted from one monic quadratic factor equation. -/
theorem cubicProduct_sub_nodal_sub_energy_eq_divByMonic_of_factor
    {P Q D K K₁ U : ℝ[X]} {H₁ : ℝ}
    (hK : K.IsMonicOfDegree 2)
    (hK₁ : K₁.IsMonicOfDegree 2)
    (hH₁ : H₁ ≠ 0)
    (hfactor : K * P * Q = D * (K + U) + C H₁ * K₁) :
    P * Q - D - C H₁ = (D * U) /ₘ K := by
  let R := sixNodeFactorRemainder K (D * U)
  let T := (D * U) /ₘ K
  have hupdate : K₁ - K = C (-(1 / H₁)) * R := by
    simpa only [R] using sixNode_factor_update hK hK₁ hH₁ hfactor
  have henergyUpdate : C H₁ * (K₁ - K) = -R := by
    rw [hupdate, ← mul_assoc, ← C_mul]
    have hscalar : H₁ * (-(1 / H₁)) = -1 := by
      field_simp [hH₁]
    rw [hscalar]
    simp
  have hdivision : D * U = K * T + R := by
    simpa only [R, T] using
      sixNode_factorQuotient_remainder_identity K D U
  have hmul :
      K * (P * Q - D - C H₁) = K * T := by
    calc
      K * (P * Q - D - C H₁) =
          (K * P * Q) - D * K - C H₁ * K := by ring
      _ = D * U + C H₁ * (K₁ - K) := by
        rw [hfactor]
        ring
      _ = D * U - R := by rw [henergyUpdate]; ring
      _ = K * T := by rw [hdivision]; ring
  exact mul_left_cancel₀ hK.monic.ne_zero hmul

/-- An affine polynomial is its slope times `X-rho` when it vanishes at
`rho`. -/
theorem affinePolynomial_eq_slope_mul_X_sub_of_eval_eq_zero
    {U : ℝ[X]} {rho : ℝ}
    (hU : U.natDegree ≤ 1) (hUrho : U.eval rho = 0) :
    U = C (U.coeff 1) * (X - C rho) := by
  calc
    U = C (U.coeff 1) * X + C (U.coeff 0) :=
      Polynomial.eq_X_add_C_of_natDegree_le_one hU
    _ = C (U.coeff 1) * (X - C rho) := by
      have heval := affinePolynomial_eval_eq_coefficients hU rho
      rw [hUrho] at heval
      have hc0 : U.coeff 0 = -(U.coeff 1 * rho) := by linarith
      rw [hc0]
      rw [map_neg, map_mul]
      ring

/-- Dividing `D * U` by `(X-rho)(X-sigma)` after `U(rho)=0` leaves the
slope of `U` times the divided difference of `D` at `sigma`. -/
theorem divByMonic_mul_affine_eq_slope_mul_dividedDifference
    {D K U : ℝ[X]} {rho sigma : ℝ}
    (hK : K = (X - C rho) * (X - C sigma))
    (hU : U.natDegree ≤ 1) (hUrho : U.eval rho = 0) :
    (D * U) /ₘ K =
      C (U.coeff 1) * sixNodeDividedDifference D sigma := by
  let J := sixNodeDividedDifference D sigma
  let m := U.coeff 1
  have hUform : U = C m * (X - C rho) := by
    simpa only [m] using
      affinePolynomial_eq_slope_mul_X_sub_of_eval_eq_zero hU hUrho
  have hDform : (X - C sigma) * J + C (D.eval sigma) = D := by
    simpa only [J] using sixNodeDividedDifference_factor D sigma
  let R := C (m * D.eval sigma) * (X - C rho)
  have hRdegree : R.natDegree < 2 := by
    have hle : R.natDegree ≤ 1 := by
      dsimp only [R]
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        (natDegree_X_sub_C_le rho)
    omega
  have hKmonic : K.IsMonicOfDegree 2 := by
    rw [hK]
    exact (Polynomial.isMonicOfDegree_X_sub_one rho).mul
      (Polynomial.isMonicOfDegree_X_sub_one sigma)
  change (D * U) /ₘ K = C m * J
  apply divByMonic_eq_of_factor_remainder_natDegree_lt hKmonic hRdegree
  change D * U = K * (C m * J) + R
  rw [hUform, hK]
  calc
    D * (C m * (X - C rho)) =
        (X - C rho) * C m * D := by ring
    _ = (X - C rho) * C m *
        ((X - C sigma) * J +
          C (D.eval sigma)) := by rw [hDform]
    _ = ((X - C rho) * (X - C sigma)) *
          (C m * J) + R := by
      dsimp only [R]
      rw [C_mul]
      ring

/-- The quotient identity converts the difference of the two incoming
cubic root equations into the required scaled crossing of the opposite
moving-root normal. -/
theorem dividedDifference_scaled_crossing_of_factor
    {P Q D K K₁ U : ℝ[X]} {H₁ alpha beta x₀ x₁ t opposite : ℝ}
    (hKmono : K.IsMonicOfDegree 2)
    (hK₁mono : K₁.IsMonicOfDegree 2)
    (hH₁ : H₁ ≠ 0)
    (hfactor : K * P * Q = D * (K + U) + C H₁ * K₁)
    (hK : K = (X - C alpha) * (X - C beta))
    (hU : U.natDegree ≤ 1)
    (hUalpha : U.eval alpha = 0)
    (hopposite : opposite = U.eval beta)
    (hP₀ : P.eval x₀ = 0) (hP₁ : P.eval x₁ = 0)
    (hDcross : D.eval x₀ - D.eval x₁ = 4 * t ^ 2)
    (hab : alpha ≠ beta) :
    (-(sixNodeDividedDifference D beta).eval x₀ +
          (sixNodeDividedDifference D beta).eval x₁) /
        (beta - alpha) * opposite = 4 * t ^ 2 := by
  let T := (D * U) /ₘ K
  have hdefect :=
    cubicProduct_sub_nodal_sub_energy_eq_divByMonic_of_factor
      hKmono hK₁mono hH₁ hfactor
  have heval₀ := congrArg (fun F : ℝ[X] ↦ F.eval x₀) hdefect
  have heval₁ := congrArg (fun F : ℝ[X] ↦ F.eval x₁) hdefect
  simp only [eval_sub, eval_mul, eval_C] at heval₀ heval₁
  change
    P.eval x₀ * Q.eval x₀ - D.eval x₀ - H₁ = T.eval x₀ at heval₀
  change
    P.eval x₁ * Q.eval x₁ - D.eval x₁ - H₁ = T.eval x₁ at heval₁
  rw [hP₀, zero_mul] at heval₀
  rw [hP₁, zero_mul] at heval₁
  have hT := divByMonic_mul_affine_eq_slope_mul_dividedDifference
    (D := D) hK hU hUalpha
  have hTeval₀ := congrArg (fun F : ℝ[X] ↦ F.eval x₀) hT
  have hTeval₁ := congrArg (fun F : ℝ[X] ↦ F.eval x₁) hT
  simp only [eval_mul, eval_C] at hTeval₀ hTeval₁
  change T.eval x₀ = U.coeff 1 *
    (sixNodeDividedDifference D beta).eval x₀ at hTeval₀
  change T.eval x₁ = U.coeff 1 *
    (sixNodeDividedDifference D beta).eval x₁ at hTeval₁
  have hslope : U.coeff 1 *
      ((sixNodeDividedDifference D beta).eval x₀ -
        (sixNodeDividedDifference D beta).eval x₁) = -4 * t ^ 2 := by
    calc
      _ = U.coeff 1 * (sixNodeDividedDifference D beta).eval x₀ -
          U.coeff 1 * (sixNodeDividedDifference D beta).eval x₁ := by ring
      _ = T.eval x₀ - T.eval x₁ := by rw [hTeval₀, hTeval₁]
      _ = -4 * t ^ 2 := by linarith
  have hUform :=
    affinePolynomial_eq_slope_mul_X_sub_of_eval_eq_zero hU hUalpha
  have hUbeta : U.eval beta = U.coeff 1 * (beta - alpha) := by
    rw [hUform]
    simp
  rw [hopposite, hUbeta]
  have hdenom : beta - alpha ≠ 0 := sub_ne_zero.mpr hab.symm
  field_simp [hdenom]
  nlinarith

end

end ProofProject
