module

public import ProofProject.FiveNodeRegularizedQuotientResponse
public import ProofProject.FiveNodeActualFaceDrift

@[expose] public section


/-!
# Exact factorization of the five-node partner normal

On a five-node support face, the intermediate reciprocal moment normal has
the current pivot displacement as an exact factor.  This is the finite
barycentric identity behind the horizontal-face cancellation used in the
six-node return.  No local-ring or coprimality argument is involved.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

set_option maxHeartbeats 3000000

/-- The one-block image moment normal is exactly the current pivot
displacement times a barycentric quotient of the current cubic. -/
theorem fiveNodeMomentNormal_threeStepWeightMap_eq_pivotDisplacement_mul
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i)
    (heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0)
    (hnextGap : ∀ i,
      fiveNodePivot lam (threeStepWeightMap lam w) ≠ lam i) :
    fiveNodeMomentNormal lam (threeStepWeightMap lam w)
        (fiveNodePivot lam (threeStepWeightMap lam w)) =
      -fiveNodePivotDisplacement lam w *
        (threeStepWeightPolynomial lam w).eval
          (fiveNodePivot lam (threeStepWeightMap lam w)) /
        (Lagrange.nodal Finset.univ lam).eval
          (fiveNodePivot lam (threeStepWeightMap lam w)) := by
  let v := threeStepWeightMap lam w
  let P := threeStepWeightPolynomial lam w
  let H := threeStepWeightEnergy lam w
  let theta := fiveNodePivot lam w
  let theta₁ := fiveNodePivot lam v
  let delta := fiveNodePivotDisplacement lam w
  have hdet : (finiteMomentGram 3 lam w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hlam hw
  have horth : ∀ j : Fin 3,
      ∑ i : Fin 5, w i *
          generalMonicEval 3 (generalMonicCoefficients 3 lam w) (lam i) *
            lam i ^ (j : ℕ) = 0 :=
    generalMonicCoefficients_orthogonal 3 lam w hdet
  have hH : 0 < H := by
    simpa [H] using fiveNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hrecover (i : Fin 5) :
      w i * P.eval (lam i) =
        H * fiveNodeNodalWeight lam i * (lam i - theta) := by
    simpa [P, H, theta, threeStepWeightPolynomial_eval,
      threeStepWeightEval, threeStepWeightEnergy, cubicMonicEnergy,
      generalMonicEnergy] using
        fiveNode_cubic_recovery_pivot hlam hw horth hH i
  have hv (i : Fin 5) :
      v i = fiveNodeNodalWeight lam i *
        (lam i - theta) * P.eval (lam i) := by
    calc
      v i = w i * P.eval (lam i) ^ 2 / H := by
        simp [v, P, H, threeStepWeightMap]
      _ = (w i * P.eval (lam i)) * P.eval (lam i) / H := by ring
      _ = (H * fiveNodeNodalWeight lam i * (lam i - theta)) *
          P.eval (lam i) / H := by rw [hrecover i]
      _ = fiveNodeNodalWeight lam i *
          (lam i - theta) * P.eval (lam i) := by
        field_simp [hH.ne']
  have htheta₁ : theta₁ = theta + delta := by
    simpa [v, theta, theta₁, delta] using
      fiveNodePivot_threeStepWeightMap hlam hw heval
  have hsumP :
      ∑ i : Fin 5, fiveNodeNodalWeight lam i * P.eval (lam i) = 0 := by
    apply fiveNode_nodalWeight_eval_sum_zero_of_natDegree_le_three hlam
    simpa [P] using (threeStepWeightPolynomial_isMonicOfDegree lam w).natDegree_eq.le
  have hgap : ∀ i, theta₁ ≠ lam i := by
    simpa [theta₁, v] using hnextGap
  have hbary :
      ∑ i : Fin 5, fiveNodeNodalWeight lam i * P.eval (lam i) /
          (lam i - theta₁) =
        -P.eval theta₁ / (Lagrange.nodal Finset.univ lam).eval theta₁ := by
    exact fiveNode_nodalWeight_eval_div_sub_sum hlam hgap
      (R := P) (by
        rw [(threeStepWeightPolynomial_isMonicOfDegree lam w).natDegree_eq]
        omega)
  change (∑ i : Fin 5, v i / (lam i - theta₁)) = _
  calc
    (∑ i : Fin 5, v i / (lam i - theta₁)) =
        ∑ i : Fin 5, (
          fiveNodeNodalWeight lam i * P.eval (lam i) +
            delta * (fiveNodeNodalWeight lam i * P.eval (lam i) /
              (lam i - theta₁))) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hv i]
      have hden : lam i - theta₁ ≠ 0 :=
        sub_ne_zero.mpr (hgap i).symm
      rw [htheta₁] at hden ⊢
      field_simp [hden]
      ring
    _ = (∑ i : Fin 5,
          fiveNodeNodalWeight lam i * P.eval (lam i)) +
        delta * (∑ i : Fin 5,
          fiveNodeNodalWeight lam i * P.eval (lam i) /
            (lam i - theta₁)) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = delta *
        (-P.eval theta₁ / (Lagrange.nodal Finset.univ lam).eval theta₁) := by
      rw [hsumP, zero_add, hbary]
    _ = -delta * P.eval theta₁ /
        (Lagrange.nodal Finset.univ lam).eval theta₁ := by ring
    _ = _ := by rfl

end

end ProofProject
