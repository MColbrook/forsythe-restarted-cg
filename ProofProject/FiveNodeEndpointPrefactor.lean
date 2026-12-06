module

public import ProofProject.FiveNodeEndpointBounds
public import ProofProject.FiveNodeNeutralGeometry

@[expose] public section


/-!
# Endpoint-uniform lower bounds for the five-node return prefactor

The conormal coefficient in the five-node completion argument contains

`fiveNodeMomentCurvature lam w theta * |D(theta)|`,

where `D` is the five-node nodal polynomial.  Although the two factors can
respectively diverge and vanish when the pivot approaches an endpoint, their
product stays uniformly positive.  The estimates below make that cancellation
exact, using only a lower bound for the recovered reciprocal ratios.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

/-- One nonnegative curvature summand controls its reciprocal ratio at an
arbitrary pivot. -/
theorem fiveNode_abs_ratio_le_momentCurvature_mul_abs_gap_at
    {lam w : Fin 5 → ℝ} (hw : ∀ j, 0 ≤ w j) (theta : ℝ) (i : Fin 5) :
    |w i / (lam i - theta)| ≤
      fiveNodeMomentCurvature lam w theta * |lam i - theta| := by
  let x := lam i - theta
  have hterm (j : Fin 5) : 0 ≤ w j / (lam j - theta) ^ 2 :=
    div_nonneg (hw j) (sq_nonneg _)
  have hsingle : w i / x ^ 2 ≤
      fiveNodeMomentCurvature lam w theta := by
    dsimp [fiveNodeMomentCurvature]
    exact Finset.single_le_sum (fun j _ ↦ hterm j) (Finset.mem_univ i)
  have hmul := mul_le_mul_of_nonneg_right hsingle (abs_nonneg x)
  change |w i / x| ≤ fiveNodeMomentCurvature lam w theta * |x|
  refine (le_of_eq ?_).trans hmul
  by_cases hx : x = 0
  · simp [hx]
  · rw [abs_div, abs_of_nonneg (hw i)]
    field_simp [hx]
    rw [sq_abs]

/-- On the closed lower pivot gap, the curvature times the nodal factor has
an explicit positive lower bound.  This remains valid at either endpoint;
the ratio hypothesis itself excludes a positive recovered mass at a zero
denominator. -/
theorem fiveNode_lowerGap_momentCurvature_mul_abs_nodal_lower_bound
    {lam w : Fin 5 → ℝ} (hord : FiveNodeStrictOrder lam)
    (hw : ∀ j, 0 ≤ w j) {theta s0 : ℝ} (hs0 : 0 < s0)
    (htheta : theta ∈ Set.Icc (lam 1) (lam 2))
    (hratio : ∀ i, s0 ≤ |w i / (lam i - theta)|) :
    s0 * ((lam 1 - lam 0) * (lam 3 - lam 2) * (lam 4 - lam 2)) *
          ((lam 2 - lam 1) / 2) ≤
      fiveNodeMomentCurvature lam w theta *
        |(Lagrange.nodal Finset.univ lam).eval theta| := by
  rcases hord with ⟨h01, h12, h23, h34⟩
  rcases htheta with ⟨htlo, hthi⟩
  have h42 : lam 2 < lam 4 := lt_trans h23 h34
  have hgap : 0 < (lam 2 - lam 1) / 2 := by linarith
  have hm : 0 < (lam 1 - lam 0) * (lam 3 - lam 2) * (lam 4 - lam 2) := by
    exact mul_pos (mul_pos (sub_pos.mpr h01) (sub_pos.mpr h23))
      (sub_pos.mpr h42)
  have heval :
      |(Lagrange.nodal Finset.univ lam).eval theta| =
        |theta - lam 0| * |theta - lam 1| * |theta - lam 2| *
          |theta - lam 3| * |theta - lam 4| := by
    rw [Lagrange.eval_nodal]
    simp [Fin.prod_univ_succ, abs_mul]
    ring
  rw [heval]
  by_cases hleft : theta ≤ (lam 1 + lam 2) / 2
  · have h0 : lam 1 - lam 0 ≤ |theta - lam 0| := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have h2 : (lam 2 - lam 1) / 2 ≤ |theta - lam 2| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    have h3 : lam 3 - lam 2 ≤ |theta - lam 3| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    have h4 : lam 4 - lam 2 ≤ |theta - lam 4| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    have hrest :
        (lam 1 - lam 0) * ((lam 2 - lam 1) / 2) *
            (lam 3 - lam 2) * (lam 4 - lam 2) ≤
          |theta - lam 0| * |theta - lam 2| *
            |theta - lam 3| * |theta - lam 4| := by
      gcongr <;> positivity
    have hratioB : s0 ≤
        fiveNodeMomentCurvature lam w theta * |lam 1 - theta| :=
      (hratio 1).trans
        (fiveNode_abs_ratio_le_momentCurvature_mul_abs_gap_at hw theta 1)
    have hrest0 : 0 ≤
        |theta - lam 0| * |theta - lam 2| *
          |theta - lam 3| * |theta - lam 4| := by positivity
    calc
      s0 * ((lam 1 - lam 0) * (lam 3 - lam 2) * (lam 4 - lam 2)) *
          ((lam 2 - lam 1) / 2) =
          s0 * ((lam 1 - lam 0) * ((lam 2 - lam 1) / 2) *
            (lam 3 - lam 2) * (lam 4 - lam 2)) := by ring
      _ ≤ s0 * (|theta - lam 0| * |theta - lam 2| *
            |theta - lam 3| * |theta - lam 4|) :=
        mul_le_mul_of_nonneg_left hrest hs0.le
      _ ≤ (fiveNodeMomentCurvature lam w theta * |lam 1 - theta|) *
            (|theta - lam 0| * |theta - lam 2| *
              |theta - lam 3| * |theta - lam 4|) :=
        mul_le_mul_of_nonneg_right hratioB hrest0
      _ = fiveNodeMomentCurvature lam w theta *
            (|theta - lam 0| * |theta - lam 1| * |theta - lam 2| *
              |theta - lam 3| * |theta - lam 4|) := by
        rw [abs_sub_comm (lam 1) theta]
        ring
  · have hmid : (lam 1 + lam 2) / 2 ≤ theta := le_of_not_ge hleft
    have h0 : lam 1 - lam 0 ≤ |theta - lam 0| := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have h1 : (lam 2 - lam 1) / 2 ≤ |theta - lam 1| := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have h3 : lam 3 - lam 2 ≤ |theta - lam 3| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    have h4 : lam 4 - lam 2 ≤ |theta - lam 4| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    have hrest :
        (lam 1 - lam 0) * ((lam 2 - lam 1) / 2) *
            (lam 3 - lam 2) * (lam 4 - lam 2) ≤
          |theta - lam 0| * |theta - lam 1| *
            |theta - lam 3| * |theta - lam 4| := by
      gcongr <;> positivity
    have hratioB : s0 ≤
        fiveNodeMomentCurvature lam w theta * |lam 2 - theta| :=
      (hratio 2).trans
        (fiveNode_abs_ratio_le_momentCurvature_mul_abs_gap_at hw theta 2)
    have hrest0 : 0 ≤
        |theta - lam 0| * |theta - lam 1| *
          |theta - lam 3| * |theta - lam 4| := by positivity
    calc
      s0 * ((lam 1 - lam 0) * (lam 3 - lam 2) * (lam 4 - lam 2)) *
          ((lam 2 - lam 1) / 2) =
          s0 * ((lam 1 - lam 0) * ((lam 2 - lam 1) / 2) *
            (lam 3 - lam 2) * (lam 4 - lam 2)) := by ring
      _ ≤ s0 * (|theta - lam 0| * |theta - lam 1| *
            |theta - lam 3| * |theta - lam 4|) :=
        mul_le_mul_of_nonneg_left hrest hs0.le
      _ ≤ (fiveNodeMomentCurvature lam w theta * |lam 2 - theta|) *
            (|theta - lam 0| * |theta - lam 1| *
              |theta - lam 3| * |theta - lam 4|) :=
        mul_le_mul_of_nonneg_right hratioB hrest0
      _ = fiveNodeMomentCurvature lam w theta *
            (|theta - lam 0| * |theta - lam 1| * |theta - lam 2| *
              |theta - lam 3| * |theta - lam 4|) := by
        rw [abs_sub_comm (lam 2) theta]
        ring

/-- The corresponding endpoint-uniform estimate on the closed upper pivot
gap. -/
theorem fiveNode_upperGap_momentCurvature_mul_abs_nodal_lower_bound
    {lam w : Fin 5 → ℝ} (hord : FiveNodeStrictOrder lam)
    (hw : ∀ j, 0 ≤ w j) {theta s0 : ℝ} (hs0 : 0 < s0)
    (htheta : theta ∈ Set.Icc (lam 2) (lam 3))
    (hratio : ∀ i, s0 ≤ |w i / (lam i - theta)|) :
    s0 * ((lam 2 - lam 0) * (lam 2 - lam 1) * (lam 4 - lam 3)) *
          ((lam 3 - lam 2) / 2) ≤
      fiveNodeMomentCurvature lam w theta *
        |(Lagrange.nodal Finset.univ lam).eval theta| := by
  rcases hord with ⟨h01, h12, h23, h34⟩
  rcases htheta with ⟨htlo, hthi⟩
  have h02 : lam 0 < lam 2 := lt_trans h01 h12
  have hgap : 0 < (lam 3 - lam 2) / 2 := by linarith
  have hm : 0 < (lam 2 - lam 0) * (lam 2 - lam 1) * (lam 4 - lam 3) := by
    exact mul_pos (mul_pos (sub_pos.mpr h02) (sub_pos.mpr h12))
      (sub_pos.mpr h34)
  have heval :
      |(Lagrange.nodal Finset.univ lam).eval theta| =
        |theta - lam 0| * |theta - lam 1| * |theta - lam 2| *
          |theta - lam 3| * |theta - lam 4| := by
    rw [Lagrange.eval_nodal]
    simp [Fin.prod_univ_succ, abs_mul]
    ring
  rw [heval]
  by_cases hleft : theta ≤ (lam 2 + lam 3) / 2
  · have h0 : lam 2 - lam 0 ≤ |theta - lam 0| := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have h1 : lam 2 - lam 1 ≤ |theta - lam 1| := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have h3 : (lam 3 - lam 2) / 2 ≤ |theta - lam 3| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    have h4 : lam 4 - lam 3 ≤ |theta - lam 4| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    have hrest :
        (lam 2 - lam 0) * (lam 2 - lam 1) *
            ((lam 3 - lam 2) / 2) * (lam 4 - lam 3) ≤
          |theta - lam 0| * |theta - lam 1| *
            |theta - lam 3| * |theta - lam 4| := by
      gcongr <;> positivity
    have hratioB : s0 ≤
        fiveNodeMomentCurvature lam w theta * |lam 2 - theta| :=
      (hratio 2).trans
        (fiveNode_abs_ratio_le_momentCurvature_mul_abs_gap_at hw theta 2)
    have hrest0 : 0 ≤
        |theta - lam 0| * |theta - lam 1| *
          |theta - lam 3| * |theta - lam 4| := by positivity
    calc
      s0 * ((lam 2 - lam 0) * (lam 2 - lam 1) * (lam 4 - lam 3)) *
          ((lam 3 - lam 2) / 2) =
          s0 * ((lam 2 - lam 0) * (lam 2 - lam 1) *
            ((lam 3 - lam 2) / 2) * (lam 4 - lam 3)) := by ring
      _ ≤ s0 * (|theta - lam 0| * |theta - lam 1| *
            |theta - lam 3| * |theta - lam 4|) :=
        mul_le_mul_of_nonneg_left hrest hs0.le
      _ ≤ (fiveNodeMomentCurvature lam w theta * |lam 2 - theta|) *
            (|theta - lam 0| * |theta - lam 1| *
              |theta - lam 3| * |theta - lam 4|) :=
        mul_le_mul_of_nonneg_right hratioB hrest0
      _ = fiveNodeMomentCurvature lam w theta *
            (|theta - lam 0| * |theta - lam 1| * |theta - lam 2| *
              |theta - lam 3| * |theta - lam 4|) := by
        rw [abs_sub_comm (lam 2) theta]
        ring
  · have hmid : (lam 2 + lam 3) / 2 ≤ theta := le_of_not_ge hleft
    have h0 : lam 2 - lam 0 ≤ |theta - lam 0| := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have h1 : lam 2 - lam 1 ≤ |theta - lam 1| := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have h2 : (lam 3 - lam 2) / 2 ≤ |theta - lam 2| := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have h4 : lam 4 - lam 3 ≤ |theta - lam 4| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    have hrest :
        (lam 2 - lam 0) * (lam 2 - lam 1) *
            ((lam 3 - lam 2) / 2) * (lam 4 - lam 3) ≤
          |theta - lam 0| * |theta - lam 1| *
            |theta - lam 2| * |theta - lam 4| := by
      gcongr <;> positivity
    have hratioB : s0 ≤
        fiveNodeMomentCurvature lam w theta * |lam 3 - theta| :=
      (hratio 3).trans
        (fiveNode_abs_ratio_le_momentCurvature_mul_abs_gap_at hw theta 3)
    have hrest0 : 0 ≤
        |theta - lam 0| * |theta - lam 1| *
          |theta - lam 2| * |theta - lam 4| := by positivity
    calc
      s0 * ((lam 2 - lam 0) * (lam 2 - lam 1) * (lam 4 - lam 3)) *
          ((lam 3 - lam 2) / 2) =
          s0 * ((lam 2 - lam 0) * (lam 2 - lam 1) *
            ((lam 3 - lam 2) / 2) * (lam 4 - lam 3)) := by ring
      _ ≤ s0 * (|theta - lam 0| * |theta - lam 1| *
            |theta - lam 2| * |theta - lam 4|) :=
        mul_le_mul_of_nonneg_left hrest hs0.le
      _ ≤ (fiveNodeMomentCurvature lam w theta * |lam 3 - theta|) *
            (|theta - lam 0| * |theta - lam 1| *
              |theta - lam 2| * |theta - lam 4|) :=
        mul_le_mul_of_nonneg_right hratioB hrest0
      _ = fiveNodeMomentCurvature lam w theta *
            (|theta - lam 0| * |theta - lam 1| * |theta - lam 2| *
              |theta - lam 3| * |theta - lam 4|) := by
        rw [abs_sub_comm (lam 3) theta]
        ring

end

end ProofProject
