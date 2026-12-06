module

public import RestartedCG.GenericCoreQuadraticCoefficientsStatement
public import RestartedCG.GenericCoreQuadraticMoment

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject

theorem genericCoreQuadraticCoefficients : GenericCoreQuadraticCoefficients := by
  intro s ξ w wPlus wNext d DPlus a U ν CPlus Δ D dd e G b hξ hν hC hG hFirst hPlus hNext hOrth he
  let c := generalMonicCoefficients s ξ wNext
  have hEq : G.mulVec (c - d) = U^2 • b := by
    funext j
    rw [generalMonicCoeffDiff_moment_equations]
    have hMoment := genericCoreQuadraticMoment s ξ w wPlus wNext D DPlus (X ^ (j : ℕ))
      a U ν CPlus hξ (by rw [natDegree_X_pow]; exact j.isLt)
      hν hC hFirst hPlus hNext (by simpa only [eval_pow, eval_X] using hOrth j) he
    simp only [eval_pow, eval_X] at hMoment
    change (∑ i, wNext i * D.eval (ξ i) * ξ i ^ (j : ℕ)) =
      (∑ i, w i * D.eval (ξ i) * e i ^ 2 * ξ i ^ (j : ℕ)) / (ν * CPlus) at hMoment
    have hSub : (∑ i, wNext i *
          (generalMonicEval s c (ξ i) - generalMonicEval s d (ξ i)) * ξ i ^ (j : ℕ)) =
        (∑ i, wNext i * generalMonicEval s c (ξ i) * ξ i ^ (j : ℕ)) -
          (∑ i, wNext i * D.eval (ξ i) * ξ i ^ (j : ℕ)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [show D.eval (ξ i) = generalMonicEval s d (ξ i) from generalMonicPolynomial_eval _ _ _]
      ring
    change (∑ i, wNext i * (generalMonicEval s c (ξ i) - generalMonicEval s d (ξ i)) * ξ i ^ (j : ℕ)) = _
    rw [hSub, show (∑ i, wNext i * generalMonicEval s c (ξ i) * ξ i ^ (j : ℕ)) = 0 from
      generalMonicCoefficients_orthogonal s ξ wNext hG j, zero_sub, hMoment]
    have hSq : (∑ i, w i * D.eval (ξ i) * e i ^ 2 * ξ i ^ (j : ℕ)) =
        U^2 * ∑ i, w i * D.eval (ξ i) * (dd.eval (ξ i))^2 * ξ i ^ (j : ℕ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [he, mul_pow]
      ring
    rw [hSq, Pi.smul_apply, smul_eq_mul]
    dsimp only [b]
    ring
  have hLeft : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG)
  calc
    _ = (G⁻¹ * G).mulVec (c - d) := by rw [hLeft, Matrix.one_mulVec]
    _ = G⁻¹.mulVec (G.mulVec (c - d)) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = _ := by rw [hEq, Matrix.mulVec_smul]

end RestartedCG
