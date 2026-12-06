module

public import ProofProject.FiveNodeGaussianInterlacing

@[expose] public section


/-!
# Gaussian residues for the positive five-node fixed pair

This file connects the abstract cardinal-polynomial positivity theorem to the
completed recovery identities.  The bridge is purely finite algebra: one
barycentric interpolation identity for the affine polynomial `X - theta`.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators
open Set Polynomial

set_option maxHeartbeats 1000000

/-- Barycentric interpolation of the affine function `t - theta` at a point
away from all five nodes. -/
theorem fiveNode_affine_barycentric_at
    {lam : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {theta r : ℝ} (hr : ∀ i : Fin 5, r ≠ lam i) :
    r - theta = (Lagrange.nodal Finset.univ lam).eval r *
      ∑ i : Fin 5, fiveNodeNodalWeight lam i * (r - lam i)⁻¹ *
        (lam i - theta) := by
  have hdeg : (X - C theta : ℝ[X]).degree <
      ((Finset.univ : Finset (Fin 5)).card : WithBot ℕ) := by
    rw [degree_X_sub_C]
    norm_num
  have hinterp : (X - C theta : ℝ[X]) =
      Lagrange.interpolate Finset.univ lam (fun i ↦ lam i - theta) := by
    apply Lagrange.eq_interpolate_of_eval_eq
      (s := Finset.univ) (v := lam) (r := fun i ↦ lam i - theta)
      hlam.injOn hdeg
    intro i hi
    simp
  have hbary := Lagrange.eval_interpolate_not_at_node
    (s := Finset.univ) (v := lam) (r := fun i ↦ lam i - theta) (x := r)
    (by intro i hi; exact hr i)
  rw [← hinterp] at hbary
  simpa [fiveNodeNodalWeight] using hbary

/-- At a simple root of the retained cubic, the common second-kind quadratic
is its derivative times the Gaussian-cardinal weighted sum. -/
theorem fiveNode_cardinal_residue_identity
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {theta alpha H r u v : ℝ} {P Q : ℝ[X]}
    (hru : r ≠ u) (hrv : r ≠ v)
    (hrnodes : ∀ i : Fin 5, r ≠ lam i)
    (hP : P = (X - C r) * (X - C u) * (X - C v))
    (hfactor : P * Q - C H =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hrec : ∀ i : Fin 5,
      w i = fiveNodeNodalWeight lam i * (lam i - theta) * Q.eval (lam i)) :
    P.derivative.eval r *
        (∑ i : Fin 5, w i * (cubicRootCardinal r u v).eval (lam i)) =
      (r - theta) * (r - alpha) := by
  have hprod := fiveNode_product_at_nodes_of_completedFactor hfactor
  have hPr : P.eval r = 0 := by
    rw [hP]
    simp
  have hcompleted : -H =
      (Lagrange.nodal Finset.univ lam).eval r * (r - alpha) := by
    have h := congrArg (fun R : ℝ[X] ↦ R.eval r) hfactor
    simp only [eval_sub, eval_mul, eval_C, eval_X] at h
    rw [hPr, zero_mul, zero_sub] at h
    exact h
  have hbary := fiveNode_affine_barycentric_at hlam (theta := theta) hrnodes
  calc
    P.derivative.eval r *
          (∑ i : Fin 5, w i * (cubicRootCardinal r u v).eval (lam i)) =
        ∑ i : Fin 5, P.derivative.eval r *
          (w i * (cubicRootCardinal r u v).eval (lam i)) := by
      rw [Finset.mul_sum]
    _ = ∑ i : Fin 5, (-H) *
          (fiveNodeNodalWeight lam i * (r - lam i)⁻¹ *
            (lam i - theta)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hp :
          (lam i - r) * (lam i - u) * (lam i - v) * Q.eval (lam i) = H := by
        have hp' := hprod i
        rw [hP] at hp'
        simpa only [eval_mul, eval_sub, eval_X, eval_C] using hp'
      rw [derivative_eval_root_of_three_factors hP, hrec i,
        cubicRootCardinal_eval]
      have hd : (r - u) * (r - v) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr hru) (sub_ne_zero.mpr hrv)
      have hri : r - lam i ≠ 0 := sub_ne_zero.mpr (hrnodes i)
      calc
        ((r - u) * (r - v)) *
              (fiveNodeNodalWeight lam i * (lam i - theta) * Q.eval (lam i) *
                (((r - u) * (r - v))⁻¹ * (lam i - u) * (lam i - v))) =
            fiveNodeNodalWeight lam i * (lam i - theta) *
              ((lam i - u) * (lam i - v) * Q.eval (lam i)) := by
          field_simp [hd]
        _ = (-H) * (fiveNodeNodalWeight lam i * (r - lam i)⁻¹ *
              (lam i - theta)) := by
          rw [← hp]
          field_simp [hri]
          ring
    _ = (-H) * ∑ i : Fin 5,
          fiveNodeNodalWeight lam i * (r - lam i)⁻¹ *
            (lam i - theta) := by
      rw [Finset.mul_sum]
    _ = (r - theta) * (r - alpha) := by
      rw [hcompleted]
      calc
        ((Lagrange.nodal Finset.univ lam).eval r * (r - alpha)) *
              ∑ i : Fin 5, fiveNodeNodalWeight lam i *
                (r - lam i)⁻¹ * (lam i - theta) =
            ((Lagrange.nodal Finset.univ lam).eval r *
              ∑ i : Fin 5, fiveNodeNodalWeight lam i *
                (r - lam i)⁻¹ * (lam i - theta)) *
              (r - alpha) := by ring
        _ = (r - theta) * (r - alpha) := by rw [← hbary]

/-- The elementary Gaussian argument in its reusable sign form.  A positive
five-point completed recovery gives the `+,-,+` signs of the common monic
quadratic at the three ordered roots of the retained cubic. -/
theorem fiveNode_commonQuadratic_signs_at_three_cubic_roots
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {theta alpha H a b c : ℝ} {P Q : ℝ[X]}
    (hw : ∀ i, 0 < w i)
    (hab : a < b) (hbc : b < c)
    (i0 : Fin 5) (hi0 : lam i0 < a)
    (hanodes : ∀ i : Fin 5, a ≠ lam i)
    (hbnodes : ∀ i : Fin 5, b ≠ lam i)
    (hcnodes : ∀ i : Fin 5, c ≠ lam i)
    (hP : P = (X - C a) * (X - C b) * (X - C c))
    (hfactor : P * Q - C H =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hrec : ∀ i : Fin 5,
      w i = fiveNodeNodalWeight lam i * (lam i - theta) * Q.eval (lam i)) :
    0 < (a - theta) * (a - alpha) ∧
      (b - theta) * (b - alpha) < 0 ∧
      0 < (c - theta) * (c - alpha) := by
  have hac : a < c := lt_trans hab hbc
  have hP_b : P = (X - C b) * (X - C a) * (X - C c) := by
    rw [hP]
    ring
  have hP_c : P = (X - C c) * (X - C a) * (X - C b) := by
    rw [hP]
    ring
  have horth := fiveNode_affine_orthogonal_of_completed_recovery
    hlam hfactor hrec
  have hcard_a : (cubicRootCardinal a b c).eval (lam i0) ≠ 0 := by
    rw [cubicRootCardinal_eval]
    exact mul_ne_zero
      (mul_ne_zero
        (inv_ne_zero (mul_ne_zero
          (sub_ne_zero.mpr (ne_of_lt hab))
          (sub_ne_zero.mpr (ne_of_lt hac))))
        (sub_ne_zero.mpr (ne_of_lt (lt_trans hi0 hab))))
      (sub_ne_zero.mpr (ne_of_lt (lt_trans hi0 hac)))
  have hcard_b : (cubicRootCardinal b a c).eval (lam i0) ≠ 0 := by
    rw [cubicRootCardinal_eval]
    exact mul_ne_zero
      (mul_ne_zero
        (inv_ne_zero (mul_ne_zero
          (sub_ne_zero.mpr (ne_of_gt hab))
          (sub_ne_zero.mpr (ne_of_lt hbc))))
        (sub_ne_zero.mpr (ne_of_lt hi0)))
      (sub_ne_zero.mpr (ne_of_lt (lt_trans hi0 hac)))
  have hcard_c : (cubicRootCardinal c a b).eval (lam i0) ≠ 0 := by
    rw [cubicRootCardinal_eval]
    exact mul_ne_zero
      (mul_ne_zero
        (inv_ne_zero (mul_ne_zero
          (sub_ne_zero.mpr (ne_of_gt hac))
          (sub_ne_zero.mpr (ne_of_gt hbc))))
        (sub_ne_zero.mpr (ne_of_lt hi0)))
      (sub_ne_zero.mpr (ne_of_lt (lt_trans hi0 hab)))
  have hsum_a : 0 < ∑ i : Fin 5,
      w i * (cubicRootCardinal a b c).eval (lam i) :=
    cubicRootCardinal_weightedSum_pos hw
      (ne_of_lt hab) (ne_of_lt hac) hP horth i0 hcard_a
  have hsum_b : 0 < ∑ i : Fin 5,
      w i * (cubicRootCardinal b a c).eval (lam i) :=
    cubicRootCardinal_weightedSum_pos hw
      (ne_of_gt hab) (ne_of_lt hbc) hP_b horth i0 hcard_b
  have hsum_c : 0 < ∑ i : Fin 5,
      w i * (cubicRootCardinal c a b).eval (lam i) :=
    cubicRootCardinal_weightedSum_pos hw
      (ne_of_gt hac) (ne_of_gt hbc) hP_c horth i0 hcard_c
  have hres_a := fiveNode_cardinal_residue_identity hlam
    (ne_of_lt hab) (ne_of_lt hac) hanodes hP hfactor hrec
  have hres_b := fiveNode_cardinal_residue_identity hlam
    (ne_of_gt hab) (ne_of_lt hbc) hbnodes hP_b hfactor hrec
  have hres_c := fiveNode_cardinal_residue_identity hlam
    (ne_of_gt hac) (ne_of_gt hbc) hcnodes hP_c hfactor hrec
  have hder_a : 0 < P.derivative.eval a := by
    rw [derivative_eval_root_of_three_factors hP]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hab) (sub_neg.mpr hac)
  have hder_b : P.derivative.eval b < 0 := by
    rw [derivative_eval_root_of_three_factors hP_b]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hab) (sub_neg.mpr hbc)
  have hder_c : 0 < P.derivative.eval c := by
    rw [derivative_eval_root_of_three_factors hP_c]
    exact mul_pos (sub_pos.mpr hac) (sub_pos.mpr hbc)
  refine ⟨?_, ?_, ?_⟩
  · rw [← hres_a]
    exact mul_pos hder_a hsum_a
  · rw [← hres_b]
    exact mul_neg_of_neg_of_pos hder_b hsum_b
  · rw [← hres_c]
    exact mul_pos hder_c hsum_c

/-- Strict second-kind placement in the lower central branch. -/
theorem fiveNode_lowerSecondKindInterlacing_of_positive_completed_recovery
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {theta alpha H : ℝ} {P Q : ℝ[X]}
    (hord : FiveNodeStrictOrder lam) (hw : ∀ i, 0 < w i)
    (htheta : theta ∈ Ioo (lam 1) (lam 2))
    (hgap : FiveNodeCubicLowerGapPattern lam P)
    (hfactor : P * Q - C H =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hrec : ∀ i : Fin 5,
      w i = fiveNodeNodalWeight lam i * (lam i - theta) * Q.eval (lam i)) :
    FiveNodeCubicLowerSecondKindInterlacing lam alpha P := by
  rcases hord with ⟨h01, h12, h23, h34⟩
  rcases hgap with ⟨a, b, c, hP, ha, hb, hc⟩
  have hab : a < b := lt_trans ha.2 (lt_trans h12 hb.1)
  have hbc : b < c := lt_trans hb.2 hc.1
  have hanodes : ∀ i : Fin 5, a ≠ lam i := by
    intro i
    fin_cases i
    · exact ne_of_gt ha.1
    · exact ne_of_lt ha.2
    · exact ne_of_lt (lt_trans ha.2 h12)
    · exact ne_of_lt (lt_trans (lt_trans ha.2 h12) h23)
    · exact ne_of_lt (lt_trans (lt_trans (lt_trans ha.2 h12) h23) h34)
  have hbnodes : ∀ i : Fin 5, b ≠ lam i := by
    intro i
    fin_cases i
    · exact ne_of_gt (lt_trans (lt_trans h01 h12) hb.1)
    · exact ne_of_gt (lt_trans h12 hb.1)
    · exact ne_of_gt hb.1
    · exact ne_of_lt hb.2
    · exact ne_of_lt (lt_trans hb.2 h34)
  have hcnodes : ∀ i : Fin 5, c ≠ lam i := by
    intro i
    fin_cases i
    · exact ne_of_gt
        (lt_trans (lt_trans (lt_trans h01 h12) h23) hc.1)
    · exact ne_of_gt (lt_trans (lt_trans h12 h23) hc.1)
    · exact ne_of_gt (lt_trans h23 hc.1)
    · exact ne_of_gt hc.1
    · exact ne_of_lt hc.2
  have hsign := fiveNode_commonQuadratic_signs_at_three_cubic_roots
    hlam hw hab hbc (0 : Fin 5) ha.1 hanodes hbnodes hcnodes
    hP hfactor hrec
  have hbtheta : 0 < b - theta :=
    sub_pos.mpr (lt_trans htheta.2 hb.1)
  have hctheta : 0 < c - theta :=
    sub_pos.mpr (lt_trans (lt_trans htheta.2 h23) hc.1)
  have hbalpha : b - alpha < 0 := by
    rcases (mul_neg_iff.mp hsign.2.1) with h | h
    · exact h.2
    · exact False.elim ((not_lt_of_ge hbtheta.le) h.1)
  have hcalpha : 0 < c - alpha := by
    rcases (mul_pos_iff.mp hsign.2.2) with h | h
    · exact h.2
    · exact False.elim ((not_lt_of_ge hctheta.le) h.1)
  exact ⟨a, b, c, hP, ha, hb, hc, sub_neg.mp hbalpha, sub_pos.mp hcalpha⟩

/-- Strict second-kind placement in the upper central branch. -/
theorem fiveNode_upperSecondKindInterlacing_of_positive_completed_recovery
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {theta alpha H : ℝ} {P Q : ℝ[X]}
    (hord : FiveNodeStrictOrder lam) (hw : ∀ i, 0 < w i)
    (htheta : theta ∈ Ioo (lam 2) (lam 3))
    (hgap : FiveNodeCubicUpperGapPattern lam P)
    (hfactor : P * Q - C H =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hrec : ∀ i : Fin 5,
      w i = fiveNodeNodalWeight lam i * (lam i - theta) * Q.eval (lam i)) :
    FiveNodeCubicUpperSecondKindInterlacing lam alpha P := by
  rcases hord with ⟨h01, h12, h23, h34⟩
  rcases hgap with ⟨a, b, c, hP, ha, hb, hc⟩
  have hab : a < b := lt_trans ha.2 hb.1
  have hbc : b < c := lt_trans hb.2 (lt_trans h23 hc.1)
  have hanodes : ∀ i : Fin 5, a ≠ lam i := by
    intro i
    fin_cases i
    · exact ne_of_gt ha.1
    · exact ne_of_lt ha.2
    · exact ne_of_lt (lt_trans ha.2 h12)
    · exact ne_of_lt (lt_trans (lt_trans ha.2 h12) h23)
    · exact ne_of_lt (lt_trans (lt_trans (lt_trans ha.2 h12) h23) h34)
  have hbnodes : ∀ i : Fin 5, b ≠ lam i := by
    intro i
    fin_cases i
    · exact ne_of_gt (lt_trans h01 hb.1)
    · exact ne_of_gt hb.1
    · exact ne_of_lt hb.2
    · exact ne_of_lt (lt_trans hb.2 h23)
    · exact ne_of_lt (lt_trans (lt_trans hb.2 h23) h34)
  have hcnodes : ∀ i : Fin 5, c ≠ lam i := by
    intro i
    fin_cases i
    · exact ne_of_gt
        (lt_trans (lt_trans (lt_trans h01 h12) h23) hc.1)
    · exact ne_of_gt (lt_trans (lt_trans h12 h23) hc.1)
    · exact ne_of_gt (lt_trans h23 hc.1)
    · exact ne_of_gt hc.1
    · exact ne_of_lt hc.2
  have hsign := fiveNode_commonQuadratic_signs_at_three_cubic_roots
    hlam hw hab hbc (0 : Fin 5) ha.1 hanodes hbnodes hcnodes
    hP hfactor hrec
  have hatheta : a - theta < 0 :=
    sub_neg.mpr (lt_trans ha.2 (lt_trans h12 htheta.1))
  have hbtheta : b - theta < 0 :=
    sub_neg.mpr (lt_trans hb.2 htheta.1)
  have haalpha : a - alpha < 0 := by
    rcases (mul_pos_iff.mp hsign.1) with h | h
    · exact False.elim ((not_lt_of_ge hatheta.le) h.1)
    · exact h.2
  have hbalpha : 0 < b - alpha := by
    rcases (mul_neg_iff.mp hsign.2.1) with h | h
    · exact False.elim ((not_lt_of_ge hbtheta.le) h.1)
    · exact h.2
  exact ⟨a, b, c, hP, ha, hb, hc, sub_neg.mp haalpha, sub_pos.mp hbalpha⟩

/-- The lower positive fixed-pair hypotheses imply the complete common
strict-interlacing predicate. -/
theorem positiveFixedPair_lower_commonSecondKindInterlacing
    {lam wP wQ : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {theta alpha H : ℝ} {P Q : ℝ[X]}
    (hord : FiveNodeStrictOrder lam)
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hH : 0 < H) (hwP : ∀ i, 0 < wP i) (hwQ : ∀ i, 0 < wQ i)
    (htheta : theta ∈ Ioo (lam 1) (lam 2))
    (hfactor : P * Q - C H =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hrecP : ∀ i : Fin 5,
      wP i = fiveNodeNodalWeight lam i * (lam i - theta) * Q.eval (lam i))
    (hrecQ : ∀ i : Fin 5,
      wQ i = fiveNodeNodalWeight lam i * (lam i - theta) * P.eval (lam i)) :
    FiveNodeCommonSecondKindInterlacing lam theta alpha P Q := by
  have hbase := positiveFixedPair_lower_commonSecondKind_and_gapPatterns
    hlam hord hP hQ hH hwP hwQ htheta hfactor hrecP hrecQ
  have hPI := fiveNode_lowerSecondKindInterlacing_of_positive_completed_recovery
    hlam hord hwP htheta hbase.2.1 hfactor hrecP
  have hfactor' : Q * P - C H =
      Lagrange.nodal Finset.univ lam * (X - C alpha) := by
    calc
      Q * P - C H = P * Q - C H := by ring
      _ = _ := hfactor
  have hQI := fiveNode_lowerSecondKindInterlacing_of_positive_completed_recovery
    hlam hord hwQ htheta hbase.2.2 hfactor' hrecQ
  exact FiveNodeCommonSecondKindInterlacing.lower
    htheta.1 htheta.2 hPI hQI

/-- The upper positive fixed-pair hypotheses imply the complete common
strict-interlacing predicate. -/
theorem positiveFixedPair_upper_commonSecondKindInterlacing
    {lam wP wQ : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {theta alpha H : ℝ} {P Q : ℝ[X]}
    (hord : FiveNodeStrictOrder lam)
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hH : 0 < H) (hwP : ∀ i, 0 < wP i) (hwQ : ∀ i, 0 < wQ i)
    (htheta : theta ∈ Ioo (lam 2) (lam 3))
    (hfactor : P * Q - C H =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hrecP : ∀ i : Fin 5,
      wP i = fiveNodeNodalWeight lam i * (lam i - theta) * Q.eval (lam i))
    (hrecQ : ∀ i : Fin 5,
      wQ i = fiveNodeNodalWeight lam i * (lam i - theta) * P.eval (lam i)) :
    FiveNodeCommonSecondKindInterlacing lam theta alpha P Q := by
  have hbase := positiveFixedPair_upper_commonSecondKind_and_gapPatterns
    hlam hord hP hQ hH hwP hwQ htheta hfactor hrecP hrecQ
  have hPI := fiveNode_upperSecondKindInterlacing_of_positive_completed_recovery
    hlam hord hwP htheta hbase.2.1 hfactor hrecP
  have hfactor' : Q * P - C H =
      Lagrange.nodal Finset.univ lam * (X - C alpha) := by
    calc
      Q * P - C H = P * Q - C H := by ring
      _ = _ := hfactor
  have hQI := fiveNode_upperSecondKindInterlacing_of_positive_completed_recovery
    hlam hord hwQ htheta hbase.2.2 hfactor' hrecQ
  exact FiveNodeCommonSecondKindInterlacing.upper
    htheta.1 htheta.2 hPI hQI

end

end ProofProject
