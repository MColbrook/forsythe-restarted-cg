module

public import ProofProject.FiveNodeVirtualFactorNormalDynamics
public import ProofProject.FiveNodeCompletionFactorDefect
public import ProofProject.SixNodeCurvatureResponse

@[expose] public section


/-!
# Exact five-node face cancellation identity

For a five-node return, the full product displacement (with the returned energy
removed) is exactly the divided difference of the affine factor normal.
Thus the linear cancellation can be applied to the exact
face return before the quadratic actual-to-face errors are restored.
-/

namespace ProofProject

noncomputable section

open Polynomial

set_option maxHeartbeats 3000000

/-- Away from a missing-root/node collision, the full five-node product
defect with returned energy removed is the divided difference of the nodal
polynomial times the virtual affine factor normal. -/
theorem fiveNodeVirtualProductDefect_sub_nextEnergy_eq_dividedDifference_normal
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {alpha : ℝ} (halpha : ∀ i, alpha ≠ mu i)
    (hw : ∀ i, 0 < w i)
    (heval : ∀ i, threeStepWeightEval mu w (mu i) ≠ 0) :
    let v := threeStepWeightMap mu w
    let theta := fiveNodePivot mu w
    let D := Lagrange.nodal Finset.univ mu
    let R := fiveNodeVirtualCubicProductDefect mu alpha w
    let U := fiveNodeVirtualFactorNormal mu alpha w
    let J := threeStepWeightEnergy mu v
    R - C J = sixNodeDividedDifference (D * U) theta := by
  dsimp only
  let lam6 := fiveNodeVirtualSpectrum mu alpha
  let w6 := fiveNodeVirtualWeight w
  let v := threeStepWeightMap mu w
  let theta := fiveNodePivot mu w
  let theta1 := fiveNodePivot mu v
  let D := Lagrange.nodal Finset.univ mu
  let R := fiveNodeVirtualCubicProductDefect mu alpha w
  let U := fiveNodeVirtualFactorNormal mu alpha w
  let J := threeStepWeightEnergy mu v
  let T : ℝ[X] := X - C theta
  let T1 : ℝ[X] := X - C theta1
  let A : ℝ[X] := X - C alpha
  have hlam6 : Function.Injective lam6 :=
    fiveNodeVirtualSpectrum_injective hmu halpha
  have hH : 0 < threeStepWeightEnergy mu w :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have hv : ∀ i, 0 < v i := by
    intro i
    exact threeStepWeightMap_pos (hw i) (heval i) hH
  have hJ : 0 < J := by
    simpa [J, v] using fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hdet6 : (finiteMomentGram 3 lam6 w6).det ≠ 0 := by
    rw [finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3
      (fiveNodeVirtualWeight_last w)]
    rw [sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum,
      sixNodeFaceRestriction_last_fiveNodeVirtualWeight]
    exact finiteMomentGram_three_det_ne_zero_of_positive_five hmu hw
  have henergy6 : threeStepWeightEnergy lam6 w6 ≠ 0 := by
    rw [threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero
      (fiveNodeVirtualWeight_last w)]
    rw [sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum,
      sixNodeFaceRestriction_last_fiveNodeVirtualWeight]
    exact hH.ne'
  have hmap6 : threeStepWeightMap lam6 w6 = fiveNodeVirtualWeight v := by
    simpa [lam6, w6, v] using
      threeStepWeightMap_fiveNodeVirtualWeight mu w alpha
  have hdetNext6 :
      (finiteMomentGram 3 lam6 (threeStepWeightMap lam6 w6)).det ≠ 0 := by
    rw [hmap6, finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3
      (fiveNodeVirtualWeight_last v)]
    rw [sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum,
      sixNodeFaceRestriction_last_fiveNodeVirtualWeight]
    exact finiteMomentGram_three_det_ne_zero_of_positive_five hmu hv
  have henergyNext6 :
      threeStepWeightEnergy lam6 (threeStepWeightMap lam6 w6) ≠ 0 := by
    rw [hmap6, threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero
      (fiveNodeVirtualWeight_last v)]
    rw [sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum,
      sixNodeFaceRestriction_last_fiveNodeVirtualWeight]
    exact hJ.ne'
  have hfactor := sixNode_explicit_factor_identity_of_regular
    hlam6 hdet6 henergy6 hdetNext6 henergyNext6
  have hK0 : sixNodeExplicitRecoveredQuadratic lam6 w6 = T * A := by
    simpa [lam6, w6, T, A, theta,
      fiveNodeCurrentRecoveryPivot_eq_pivot hmu hw] using
      sixNodeExplicitRecoveredQuadratic_fiveNodeVirtualWeight
        hmu halpha hw
  have hK1 : sixNodeExplicitRecoveredQuadratic lam6
      (threeStepWeightMap lam6 w6) = T1 * A := by
    rw [hmap6]
    simpa [lam6, v, T1, A, theta1,
      fiveNodeCurrentRecoveryPivot_eq_pivot hmu hv] using
      sixNodeExplicitRecoveredQuadratic_fiveNodeVirtualWeight
        hmu halpha hv
  have hD6 : sixNodeNodalPolynomial lam6 = D * A := by
    simpa [lam6, D, A] using
      sixNodeNodalPolynomial_fiveNodeVirtualSpectrum mu alpha
  have hP6 : sixNodeCanonicalCubic lam6 w6 =
      threeStepWeightPolynomial mu w := by
    simpa [lam6, w6] using
      sixNodeCanonicalCubic_fiveNodeVirtualWeight mu w alpha
  have hQ6 : sixNodeCanonicalCubic lam6
      (threeStepWeightMap lam6 w6) =
        threeStepWeightPolynomial mu v := by
    simpa [lam6, w6, v] using
      sixNodeCanonicalCubic_map_fiveNodeVirtualWeight mu w alpha
  have hU6 : sixNodeExplicitFactorNormal lam6 w6 = U := rfl
  have hJ6 : threeStepWeightEnergy lam6
      (threeStepWeightMap lam6 w6) = J := by
    rw [hmap6, threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero
      (fiveNodeVirtualWeight_last v)]
    rw [sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum,
      sixNodeFaceRestriction_last_fiveNodeVirtualWeight]
  rw [hK0, hK1, hD6, hP6, hQ6, hU6, hJ6] at hfactor
  have hRdef : R =
      threeStepWeightPolynomial mu w * threeStepWeightPolynomial mu v -
        D * A := by
    dsimp only [R, fiveNodeVirtualCubicProductDefect, D, A]
    rw [fiveNodeCompletedNodalPolynomial_eq_lagrange]
  have hprimaryMul :
      A * (T * R) = A * (D * U + C J * T1) := by
    rw [hRdef]
    linear_combination hfactor
  have hAne : A ≠ 0 := (isMonicOfDegree_X_sub_one alpha).monic.ne_zero
  have hprimary : T * R = D * U + C J * T1 :=
    mul_left_cancel₀ hAne hprimaryMul
  have hDUeval : (D * U).eval theta = J * (theta1 - theta) := by
    have he := congrArg (fun F : ℝ[X] ↦ F.eval theta) hprimary
    dsimp only [T, T1] at he
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul,
      zero_add] at he
    rw [eval_mul]
    linarith
  let G := sixNodeDividedDifference (D * U) theta
  have hGfactor : T * G + C ((D * U).eval theta) = D * U := by
    simpa [T, G] using sixNodeDividedDifference_factor (D * U) theta
  have hleftFactor : T * (R - C J) + C ((D * U).eval theta) = D * U := by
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
  have hTne : T ≠ 0 := (isMonicOfDegree_X_sub_one theta).monic.ne_zero
  exact mul_left_cancel₀ hTne hmul

end

end ProofProject
