module

public import RestartedCG.QuarticExampleReverseLiftStatement

@[expose] public section


open Polynomial
open scoped BigOperators

namespace ForsytheCG

open ProofProject

theorem prescribedReverseLiftCubic_identity : PrescribedReverseLiftCubic := by
  intro d hd q hq a p qvar u h₀ h₁ c e
  dsimp only
  intro hLift
  let Δ := restartFourDelta d q
  let H := restartFourH d q
  let m := restartFourRemovedRoot d q
  let R := prescribedReverseLiftCubic H a (Δ.eval a) u h₀ h₁ c
  obtain ⟨_, _, _, _, _, hAll, _⟩ := hd
  have hFactor : restartFourFminus q = H * Δ := (hAll q hq).2.2.1
  have he : e = -Δ.eval a * u := by
    have he := congrArg (Polynomial.eval a) hLift
    simp at he
    linarith only [he]
  have hPX (i : Fin 4) : restartFourP.eval (restartFourPRoot i) = 0 := by
    rw [restartFourP, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hR (i : Fin 4) : R.eval (restartFourPRoot i) =
      (restartFourPRoot i - a) * H.eval (restartFourPRoot i) *
        (restartFourQ q).eval (restartFourPRoot i) * p.eval (restartFourPRoot i) := by
    let r := restartFourPRoot i
    have hPhase := congrArg (Polynomial.eval r) hLift
    have hPr : restartFourP.eval r = 0 := hPX i
    simp only [eval_mul, eval_add, eval_sub, eval_X, eval_C, hPr, zero_mul, add_zero, he] at hPhase
    have hf := congrArg (Polynomial.eval r) hFactor
    simp only [restartFourFminus, eval_mul, eval_sub, eval_C, hPr, zero_mul, zero_sub] at hf
    change R.eval r = (r - a) * H.eval r * (restartFourQ q).eval r * p.eval r
    simp only [R, prescribedReverseLiftCubic, eval_mul, eval_add, eval_sub, eval_X, eval_C]
    linear_combination -(H.eval r) * hPhase + ((r - a) * (h₀ + h₁ * r) + u) * hf
  have hAtA : R.eval a = -(restartFourP.eval a * (restartFourQ q).eval a) * u := by
    have hf := congrArg (Polynomial.eval a) hFactor
    simp only [restartFourFminus, eval_mul, eval_sub, eval_C] at hf
    simp only [R, prescribedReverseLiftCubic, eval_sub, eval_mul, eval_add, eval_C, eval_X,
      sub_self, zero_mul, zero_sub]
    linear_combination u * hf
  have hH : H = X ^ 2 - C (m 0 + m 1) * X + C (m 0 * m 1) := by
    unfold H restartFourH
    rw [Fin.prod_univ_two]
    change (X - C (m 0)) * (X - C (m 1)) = _
    simp only [map_add, map_mul]
    ring
  let R₂ := c * (-(m 0 + m 1) - a) - restartFourC * h₁ - Δ.eval a * u
  let R₁ := c * (m 0 * m 1 + a * (m 0 + m 1)) -
    restartFourC * (h₀ - a * h₁) + Δ.eval a * (m 0 + m 1) * u
  let R₀ := -a * (c * (m 0 * m 1) - restartFourC * h₀) - u * (restartFourC + Δ.eval a * (m 0 * m 1))
  have hExpanded : R = C c * X ^ 3 + C R₂ * X ^ 2 + C R₁ * X + C R₀ := by
    dsimp only [R, prescribedReverseLiftCubic, R₂, R₁, R₀]
    rw [hH]
    simp only [map_add, map_sub, map_neg, map_mul]
    ring
  refine ⟨hR, hAtA, ?_, ?_, ?_, ?_⟩
  · change R.natDegree ≤ 3
    rw [hExpanded]
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    have hj₀ : j ≠ 0 := by omega
    have hj₁ : j ≠ 1 := by omega
    have hj₂ : j ≠ 2 := by omega
    have hj₃ : j ≠ 3 := by omega
    simp [coeff_C_mul, coeff_X_pow, coeff_C, coeff_X, hj₀, hj₁, hj₂, hj₃, Ne.symm]
  · change R.coeff 3 = c
    simp [hExpanded, coeff_C_mul, coeff_X_pow]
  · change R.coeff 2 = R₂
    simp [hExpanded, coeff_C_mul, coeff_X_pow]
  · change R.coeff 1 = R₁
    simp [hExpanded, coeff_C_mul, coeff_X_pow]

end ForsytheCG

#print axioms ForsytheCG.prescribedReverseLiftCubic_identity
