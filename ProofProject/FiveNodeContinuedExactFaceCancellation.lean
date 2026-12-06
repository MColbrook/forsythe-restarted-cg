module

public import ProofProject.FiveNodeCompletionTransverseUnforced
public import ProofProject.SixNodeCurvatureResponse

@[expose] public section


/-!
# Collision-safe exact five-node face cancellation

The continued affine factor normal removes the artificial restriction that
the missing completion root be distinct from every retained node.  Starting
from the collision-safe exact factor equation, the full face product defect
with returned energy removed is again exactly a divided difference.
-/

namespace ProofProject

noncomputable section

open Polynomial

set_option maxHeartbeats 3000000

/-- The collision-safe continued normal is affine by construction. -/
theorem fiveNodeContinuedFactorNormalPolynomial_natDegree_le_one
    (mu : Fin 5 → ℝ) (alpha : ℝ) (w : Fin 5 → ℝ) :
    (fiveNodeContinuedFactorNormalPolynomial mu alpha w).natDegree ≤ 1 := by
  rw [fiveNodeContinuedFactorNormalPolynomial_eq_topDefect]
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · exact (Polynomial.natDegree_C_mul_le _ _).trans
      Polynomial.natDegree_X_le
  · rw [Polynomial.natDegree_C]
    omega

/-- Collision-safe: the continued affine normal is reconstructed
from its values at the current recovered root and at the missing root. -/
theorem fiveNodeContinuedFactorNormalPolynomial_eq_transverse_coordinates
    (mu : Fin 5 → ℝ) {alpha : ℝ} (w : Fin 5 → ℝ)
    (hthetaAlpha : fiveNodeCurrentRecoveryPivot mu w ≠ alpha) :
    let theta := fiveNodeCurrentRecoveryPivot mu w
    let g := alpha - theta
    let a := -fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha w
    let e := -fiveNodeContinuedFactorNormalAtMissingRoot mu alpha w / g
    fiveNodeContinuedFactorNormalPolynomial mu alpha w =
      C (a / g) * (X - C alpha) - C e * (X - C theta) := by
  dsimp only
  let theta := fiveNodeCurrentRecoveryPivot mu w
  let g := alpha - theta
  let U := fiveNodeContinuedFactorNormalPolynomial mu alpha w
  let a := -fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha w
  let e := -fiveNodeContinuedFactorNormalAtMissingRoot mu alpha w / g
  have hdegree : U.natDegree ≤ 1 := by
    exact fiveNodeContinuedFactorNormalPolynomial_natDegree_le_one mu alpha w
  change U = C (a / g) * (X - C alpha) - C e * (X - C theta)
  rw [affinePolynomial_eq_of_two_evals hdegree hthetaAlpha]
  have hfirst : U.eval theta / (theta - alpha) = a / g := by
    rw [show U.eval theta =
        fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha w by
      exact fiveNodeContinuedFactorNormalPolynomial_eval_currentPivot
        mu alpha w]
    dsimp only [a, g, theta]
    field_simp [sub_ne_zero.mpr hthetaAlpha,
      sub_ne_zero.mpr hthetaAlpha.symm]
    ring
  have hsecond : U.eval alpha / (alpha - theta) = -e := by
    rw [show U.eval alpha =
        fiveNodeContinuedFactorNormalAtMissingRoot mu alpha w by
      exact fiveNodeContinuedFactorNormalPolynomial_eval_missingRoot
        mu alpha w]
    dsimp only [e, g, theta]
    field_simp [sub_ne_zero.mpr hthetaAlpha,
      sub_ne_zero.mpr hthetaAlpha.symm]
  rw [hfirst, hsecond]
  simp only [map_neg, neg_mul]
  ring

/-- The exact face cancellation identity for the continued factor normal.
It is valid even when the auxiliary completion root is a retained node and
when the two canonical cubics have a common root. -/
theorem fiveNodeContinuedProductDefect_sub_nextEnergy_eq_dividedDifference_normal
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (alpha : ℝ) (hw : ∀ i, 0 < w i)
    (heval : ∀ i, threeStepWeightEval mu w (mu i) ≠ 0) :
    let v := threeStepWeightMap mu w
    let theta := fiveNodeCurrentRecoveryPivot mu w
    let D := Lagrange.nodal Finset.univ mu
    let R := fiveNodeVirtualCubicProductDefect mu alpha w
    let U := fiveNodeContinuedFactorNormalPolynomial mu alpha w
    let J := threeStepWeightEnergy mu v
    R - C J = sixNodeDividedDifference (D * U) theta := by
  dsimp only
  let v := threeStepWeightMap mu w
  let theta := fiveNodeCurrentRecoveryPivot mu w
  let theta1 := fiveNodeCurrentRecoveryPivot mu v
  let D := Lagrange.nodal Finset.univ mu
  let P := threeStepWeightPolynomial mu w
  let Q := threeStepWeightPolynomial mu v
  let R := fiveNodeVirtualCubicProductDefect mu alpha w
  let U := fiveNodeContinuedFactorNormalPolynomial mu alpha w
  let J := threeStepWeightEnergy mu v
  let T : ℝ[X] := X - C theta
  let T1 : ℝ[X] := X - C theta1
  let A : ℝ[X] := X - C alpha
  have hfactor := fiveNode_continued_factor_identity_of_positive_regular
    hmu alpha hw heval
  dsimp only at hfactor
  have hRdef : R = P * Q - D * A := by
    dsimp only [R, fiveNodeVirtualCubicProductDefect, P, Q, D, A, v]
    rw [fiveNodeCompletedNodalPolynomial_eq_lagrange]
  have hprimary : T * R = D * U + C J * T1 := by
    rw [hRdef]
    dsimp only [T, T1, P, Q, D, U, J, theta, theta1, v]
    linear_combination hfactor
  have hDUeval : (D * U).eval theta = J * (theta1 - theta) := by
    have he := congrArg (fun F : ℝ[X] ↦ F.eval theta) hprimary
    dsimp only [T, T1] at he
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self,
      zero_mul, zero_add] at he
    rw [eval_mul]
    linarith
  let G := sixNodeDividedDifference (D * U) theta
  have hGfactor : T * G + C ((D * U).eval theta) = D * U := by
    simpa [T, G] using sixNodeDividedDifference_factor (D * U) theta
  have hleftFactor :
      T * (R - C J) + C ((D * U).eval theta) = D * U := by
    rw [hDUeval]
    calc
      T * (R - C J) + C (J * (theta1 - theta)) =
          T * R - T * C J + C (J * (theta1 - theta)) := by ring
      _ = (D * U + C J * T1) - T * C J +
          C (J * (theta1 - theta)) := by rw [hprimary]
      _ = D * U := by
        dsimp only [T, T1]
        simp only [map_sub, map_mul]
        ring
  have hmul : T * (R - C J) = T * G := by
    linear_combination hleftFactor - hGfactor
  have hTne : T ≠ 0 :=
    (Polynomial.isMonicOfDegree_X_sub_one theta).monic.ne_zero
  exact mul_left_cancel₀ hTne hmul

end

end ProofProject
