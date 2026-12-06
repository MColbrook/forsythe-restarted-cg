module

public import ProofProject.FiveNodeUniformCurvature

@[expose] public section


/-!
# A uniform five-node nodal quotient bound

Removing the factor belonging to one node turns the quotient of the monic
five-node nodal polynomial by the corresponding pivot gap into a product of
the other four pivot gaps.  The existing uniform gap radius therefore bounds
this quotient by its fourth power.  The statement remains valid when the
pivot is the selected node, since division by zero is zero in `ℝ`.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

/-- The nodal polynomial divided by any one pivot-to-node gap is bounded by
the fourth power of the common five-node gap radius. -/
theorem fiveNode_abs_nodal_eval_div_gap_le_uniformGapRadius_pow_four
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (hw : ∀ i, 0 < w i) (i : Fin 5) :
    |(Lagrange.nodal Finset.univ mu).eval (fiveNodePivot mu w) /
        (mu i - fiveNodePivot mu w)| ≤
      fiveNodeUniformGapRadius mu ^ 4 := by
  let theta := fiveNodePivot mu w
  let R := fiveNodeUniformGapRadius mu
  change |(Lagrange.nodal Finset.univ mu).eval theta / (mu i - theta)| ≤ R ^ 4
  have hR : 0 < R := by
    simpa [R] using fiveNodeUniformGapRadius_pos mu
  by_cases hgap : mu i - theta = 0
  · rw [hgap, div_zero, abs_zero]
    exact (pow_pos hR 4).le
  · have hfactor :
        (Lagrange.nodal Finset.univ mu).eval theta =
          (theta - mu i) *
            (Lagrange.nodal (Finset.univ.erase i) mu).eval theta := by
      have h := congrArg (Polynomial.eval theta)
        (Lagrange.nodal_eq_mul_nodal_erase
          (s := (Finset.univ : Finset (Fin 5))) (v := mu)
          (Finset.mem_univ i))
      simpa using h
    have hquotient :
        (Lagrange.nodal Finset.univ mu).eval theta / (mu i - theta) =
          -(Lagrange.nodal (Finset.univ.erase i) mu).eval theta := by
      rw [hfactor]
      field_simp [hgap]
      ring
    rw [hquotient, abs_neg, Lagrange.eval_nodal, Finset.abs_prod]
    have hprod :
        (∏ j ∈ Finset.univ.erase i, |theta - mu j|) ≤
          ∏ _j ∈ Finset.univ.erase i, R := by
      apply Finset.prod_le_prod₀
      · intro j hj
        exact abs_nonneg _
      · intro j hj
        have hj' := fiveNode_abs_gap_lt_uniformGapRadius hmu hw j
        simpa [theta, R, abs_sub_comm] using hj'.le
    simpa using hprod

end

end ProofProject
