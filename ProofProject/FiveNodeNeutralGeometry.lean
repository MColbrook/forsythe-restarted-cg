module

public import ProofProject.FiveNodeCanonicalInterlacing
public import ProofProject.FiveNodeNeutralCocycle

@[expose] public section


/-!
# Orbit neutral geometry on a positive five-node block

This module gives the algebraic location and endpoint-sign information
used at the start of the five-node boundary argument. It contains no Taylor
or summability estimates.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators
open Set Polynomial

set_option maxHeartbeats 1000000

theorem fiveNode_nodal_eval_neg_on_lowerPivot
    {lam : Fin 5 → ℝ} (hord : FiveNodeStrictOrder lam)
    {theta : ℝ} (htheta : theta ∈ Ioo (lam 1) (lam 2)) :
    (Lagrange.nodal Finset.univ lam).eval theta < 0 := by
  rcases hord with ⟨h01, h12, h23, h34⟩
  have heval : (Lagrange.nodal Finset.univ lam).eval theta =
      (theta - lam 0) * (theta - lam 1) * (theta - lam 2) *
        (theta - lam 3) * (theta - lam 4) := by
    rw [Lagrange.eval_nodal]
    simp [Fin.prod_univ_succ]
    ring
  rw [heval]
  have h0 : 0 < theta - lam 0 :=
    sub_pos.mpr (lt_trans h01 htheta.1)
  have h1 : 0 < theta - lam 1 := sub_pos.mpr htheta.1
  have h2 : theta - lam 2 < 0 := sub_neg.mpr htheta.2
  have h3 : theta - lam 3 < 0 :=
    sub_neg.mpr (lt_trans htheta.2 h23)
  have h4 : theta - lam 4 < 0 :=
    sub_neg.mpr (lt_trans (lt_trans htheta.2 h23) h34)
  exact mul_neg_of_pos_of_neg
    (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos h0 h1) h2) h3) h4

theorem fiveNode_nodal_eval_pos_on_upperPivot
    {lam : Fin 5 → ℝ} (hord : FiveNodeStrictOrder lam)
    {theta : ℝ} (htheta : theta ∈ Ioo (lam 2) (lam 3)) :
    0 < (Lagrange.nodal Finset.univ lam).eval theta := by
  rcases hord with ⟨h01, h12, h23, h34⟩
  have heval : (Lagrange.nodal Finset.univ lam).eval theta =
      (theta - lam 0) * (theta - lam 1) * (theta - lam 2) *
        (theta - lam 3) * (theta - lam 4) := by
    rw [Lagrange.eval_nodal]
    simp [Fin.prod_univ_succ]
    ring
  rw [heval]
  have h0 : 0 < theta - lam 0 :=
    sub_pos.mpr (lt_trans (lt_trans h01 h12) htheta.1)
  have h1 : 0 < theta - lam 1 :=
    sub_pos.mpr (lt_trans h12 htheta.1)
  have h2 : 0 < theta - lam 2 := sub_pos.mpr htheta.1
  have h3 : theta - lam 3 < 0 := sub_neg.mpr htheta.2
  have h4 : theta - lam 4 < 0 :=
    sub_neg.mpr (lt_trans htheta.2 h34)
  exact mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg (mul_pos (mul_pos h0 h1) h2) h3) h4

/-- Boundary-ready algebraic information for one neutral external node.
This is a one-constructor proposition because the pivot endpoints and gap are
existential witnesses, not computational output. -/
inductive FiveNodeNeutralBoundaryGeometry
    (lam : Fin 5 → ℝ) (theta alpha C0 h : ℝ)
    (P Q : ℝ[X]) : Prop where
  | intro
  (ell r gap : ℝ)
  (pivot_mem : theta ∈ Ioo ell r)
  (alpha_mem_extremes : alpha ∈ Ioo (lam 0) (lam 4))
  (alpha_not_mem_pivotClosure : alpha ∉ Icc ell r)
  (gap_pos : 0 < gap)
  (uniform_separation : ∀ x ∈ Icc ell r, gap ≤ |alpha - x|)
  (completed_derivative_left_pos :
    0 < (fiveNodeCompletedNodalPolynomial lam alpha).derivative.eval ell
  )
  (completed_derivative_right_neg :
    (fiveNodeCompletedNodalPolynomial lam alpha).derivative.eval r < 0)
  (cubic_ratios_neg :
    P.eval theta / P.eval alpha < 0 ∧ Q.eval theta / Q.eval alpha < 0)
  (neutral_side : h < ell ∨ r < h)
  (endpoint_exponent_signs :
    (h < ell →
      0 < fiveNodeEndpointExponent C0
        ((fiveNodeCompletedNodalPolynomial lam alpha).derivative.eval ell) ell h ∧
      fiveNodeEndpointExponent C0
        ((fiveNodeCompletedNodalPolynomial lam alpha).derivative.eval r) r h < 0) ∧
    (r < h →
      fiveNodeEndpointExponent C0
        ((fiveNodeCompletedNodalPolynomial lam alpha).derivative.eval ell) ell h < 0 ∧
      0 < fiveNodeEndpointExponent C0
        ((fiveNodeCompletedNodalPolynomial lam alpha).derivative.eval r) r h))
  (positional_alternative :
    (r < alpha ∧
      ((h < ell) ∨ (r < h ∧ h < alpha) ∨ alpha < h) ∧
      (Lagrange.nodal Finset.univ lam).eval theta < 0) ∨
    (alpha < ell ∧
      ((h < alpha) ∨ (alpha < h ∧ h < ell) ∨ r < h) ∧
      0 < (Lagrange.nodal Finset.univ lam).eval theta)) :
    FiveNodeNeutralBoundaryGeometry lam theta alpha C0 h P Q

/-- Strict common second-kind interlacing, a positive completion constant,
and the exact neutral equation determine all order and endpoint-sign data
needed before the analytic boundary estimates begin. -/
theorem FiveNodeCommonSecondKindInterlacing.neutralBoundaryGeometry
    {lam : Fin 5 → ℝ} {theta alpha C0 h : ℝ} {P Q : ℝ[X]}
    (hord : FiveNodeStrictOrder lam)
    (hgeom : FiveNodeCommonSecondKindInterlacing lam theta alpha P Q)
    (hC0 : 0 < C0)
    (hfactor : P * Q - C C0 =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hneutral : P.eval h * Q.eval h = -C0) :
    FiveNodeNeutralBoundaryGeometry lam theta alpha C0 h P Q := by
  have hprodNodes : ∀ i : Fin 5, P.eval (lam i) * Q.eval (lam i) = C0 :=
    fiveNode_product_at_nodes_of_completedFactor hfactor
  have hneNodes (i : Fin 5) : h ≠ lam i := by
    intro heq
    have hn := hneutral
    rw [heq, hprodNodes i] at hn
    linarith
  have halphaProduct : P.eval alpha * Q.eval alpha = C0 := by
    have heval := congrArg (fun R : ℝ[X] ↦ R.eval alpha) hfactor
    rw [eval_sub, eval_mul, eval_C, eval_mul, eval_sub, eval_X, eval_C,
      sub_self, mul_zero] at heval
    linarith
  have hneAlpha : h ≠ alpha := by
    intro heq
    have hn := hneutral
    rw [heq, halphaProduct] at hn
    linarith
  have hratios := hgeom.cubic_ratios_neg hord
  have halphaExtremes :=
    FiveNodeSecondKindOrder.alpha_mem_extreme_interval hord
      hgeom.toSecondKindOrder
  cases hgeom with
  | lower hthetaLeft hthetaRight hP hQ =>
      have hP' := hP
      rcases hP' with ⟨a, b, c, hPfactor, ha, hb, hc, hbAlpha, hAlphaC⟩
      have hAlpha : lam 2 < alpha := hb.1.trans hbAlpha
      have hleftDerivative :
          0 < (fiveNodeCompletedNodalPolynomial lam alpha).derivative.eval
            (lam 1) :=
        fiveNodeCompletedNodal_lower_left_derivative_pos hord hAlpha
      have hrightDerivative :
          (fiveNodeCompletedNodalPolynomial lam alpha).derivative.eval
            (lam 2) < 0 :=
        fiveNodeCompletedNodal_lower_right_derivative_neg hord hAlpha
      have hnotPivot : h ∉ Ioo (lam 1) (lam 2) :=
        neutral_external_not_mem_lower_pivot
          (lowerSecondKindInterlacing.toGapPattern hP)
          (lowerSecondKindInterlacing.toGapPattern hQ) hC0 hneutral
      have hside : h < lam 1 ∨ lam 2 < h := by
        by_cases hh : h ≤ lam 1
        · exact Or.inl (lt_of_le_of_ne hh (hneNodes 1))
        · have hlh : lam 1 < h := lt_of_not_ge hh
          have hnlt : ¬ h < lam 2 := fun hhr ↦ hnotPivot ⟨hlh, hhr⟩
          exact Or.inr
            (lt_of_le_of_ne (le_of_not_gt hnlt) (Ne.symm (hneNodes 2)))
      have hseparation :
          ∀ x ∈ Icc (lam 1) (lam 2), alpha - lam 2 ≤ |alpha - x| := by
        intro x hx
        rcases hx with ⟨hxLeft, hxRight⟩
        rw [abs_of_pos (sub_pos.mpr (hxRight.trans_lt hAlpha))]
        linarith
      have hexponentSigns :
          (h < lam 1 →
            0 < fiveNodeEndpointExponent C0
              ((fiveNodeCompletedNodalPolynomial lam alpha).derivative.eval
                (lam 1)) (lam 1) h ∧
            fiveNodeEndpointExponent C0
              ((fiveNodeCompletedNodalPolynomial lam alpha).derivative.eval
                (lam 2)) (lam 2) h < 0) ∧
          (lam 2 < h →
            fiveNodeEndpointExponent C0
              ((fiveNodeCompletedNodalPolynomial lam alpha).derivative.eval
                (lam 1)) (lam 1) h < 0 ∧
            0 < fiveNodeEndpointExponent C0
              ((fiveNodeCompletedNodalPolynomial lam alpha).derivative.eval
                (lam 2)) (lam 2) h) := by
        rcases hord with ⟨h01, h12, h23, h34⟩
        constructor
        · intro hh
          exact ⟨
            fiveNodeEndpointExponent_pos_of_derivative_pos_of_h_lt
              hC0 hleftDerivative hh,
            fiveNodeEndpointExponent_neg_of_derivative_neg_of_h_lt
              hC0 hrightDerivative (hh.trans h12)⟩
        · intro hh
          exact ⟨
            fiveNodeEndpointExponent_neg_of_derivative_pos_of_lt_h
              hC0 hleftDerivative (h12.trans hh),
            fiveNodeEndpointExponent_pos_of_derivative_neg_of_lt_h
              hC0 hrightDerivative hh⟩
      have hposition :
          (h < lam 1) ∨ (lam 2 < h ∧ h < alpha) ∨ alpha < h := by
        rcases hside with hh | hh
        · exact Or.inl hh
        · rcases lt_or_gt_of_ne hneAlpha with hha | hah
          · exact Or.inr (Or.inl ⟨hh, hha⟩)
          · exact Or.inr (Or.inr hah)
      exact FiveNodeNeutralBoundaryGeometry.intro
        (lam 1) (lam 2) (alpha - lam 2)
        ⟨hthetaLeft, hthetaRight⟩ halphaExtremes
        (fun hx ↦ (not_le_of_gt hAlpha) hx.2) (sub_pos.mpr hAlpha)
        hseparation hleftDerivative hrightDerivative hratios hside
        hexponentSigns
        (Or.inl ⟨hAlpha, hposition,
          fiveNode_nodal_eval_neg_on_lowerPivot hord
            ⟨hthetaLeft, hthetaRight⟩⟩)
  | upper hthetaLeft hthetaRight hP hQ =>
      have hP' := hP
      rcases hP' with ⟨a, b, c, hPfactor, ha, hb, hc, haAlpha, hAlphaB⟩
      have hAlpha : alpha < lam 2 := hAlphaB.trans hb.2
      have hleftDerivative :
          0 < (fiveNodeCompletedNodalPolynomial lam alpha).derivative.eval
            (lam 2) :=
        fiveNodeCompletedNodal_upper_left_derivative_pos hord hAlpha
      have hrightDerivative :
          (fiveNodeCompletedNodalPolynomial lam alpha).derivative.eval
            (lam 3) < 0 :=
        fiveNodeCompletedNodal_upper_right_derivative_neg hord hAlpha
      have hnotPivot : h ∉ Ioo (lam 2) (lam 3) :=
        neutral_external_not_mem_upper_pivot
          (upperSecondKindInterlacing.toGapPattern hP)
          (upperSecondKindInterlacing.toGapPattern hQ) hC0 hneutral
      have hside : h < lam 2 ∨ lam 3 < h := by
        by_cases hh : h ≤ lam 2
        · exact Or.inl (lt_of_le_of_ne hh (hneNodes 2))
        · have hlh : lam 2 < h := lt_of_not_ge hh
          have hnlt : ¬ h < lam 3 := fun hhr ↦ hnotPivot ⟨hlh, hhr⟩
          exact Or.inr
            (lt_of_le_of_ne (le_of_not_gt hnlt) (Ne.symm (hneNodes 3)))
      have hseparation :
          ∀ x ∈ Icc (lam 2) (lam 3), lam 2 - alpha ≤ |alpha - x| := by
        intro x hx
        rcases hx with ⟨hxLeft, hxRight⟩
        rw [abs_of_neg (sub_neg.mpr (hAlpha.trans_le hxLeft))]
        linarith
      have hexponentSigns :
          (h < lam 2 →
            0 < fiveNodeEndpointExponent C0
              ((fiveNodeCompletedNodalPolynomial lam alpha).derivative.eval
                (lam 2)) (lam 2) h ∧
            fiveNodeEndpointExponent C0
              ((fiveNodeCompletedNodalPolynomial lam alpha).derivative.eval
                (lam 3)) (lam 3) h < 0) ∧
          (lam 3 < h →
            fiveNodeEndpointExponent C0
              ((fiveNodeCompletedNodalPolynomial lam alpha).derivative.eval
                (lam 2)) (lam 2) h < 0 ∧
            0 < fiveNodeEndpointExponent C0
              ((fiveNodeCompletedNodalPolynomial lam alpha).derivative.eval
                (lam 3)) (lam 3) h) := by
        rcases hord with ⟨h01, h12, h23, h34⟩
        constructor
        · intro hh
          exact ⟨
            fiveNodeEndpointExponent_pos_of_derivative_pos_of_h_lt
              hC0 hleftDerivative hh,
            fiveNodeEndpointExponent_neg_of_derivative_neg_of_h_lt
              hC0 hrightDerivative (hh.trans h23)⟩
        · intro hh
          exact ⟨
            fiveNodeEndpointExponent_neg_of_derivative_pos_of_lt_h
              hC0 hleftDerivative (h23.trans hh),
            fiveNodeEndpointExponent_pos_of_derivative_neg_of_lt_h
              hC0 hrightDerivative hh⟩
      have hposition :
          (h < alpha) ∨ (alpha < h ∧ h < lam 2) ∨ lam 3 < h := by
        rcases hside with hh | hh
        · rcases lt_or_gt_of_ne hneAlpha with hha | hah
          · exact Or.inl hha
          · exact Or.inr (Or.inl ⟨hah, hh⟩)
        · exact Or.inr (Or.inr hh)
      exact FiveNodeNeutralBoundaryGeometry.intro
        (lam 2) (lam 3) (lam 2 - alpha)
        ⟨hthetaLeft, hthetaRight⟩ halphaExtremes
        (fun hx ↦ (not_le_of_gt hAlpha) hx.1) (sub_pos.mpr hAlpha)
        hseparation hleftDerivative hrightDerivative hratios hside
        hexponentSigns
        (Or.inr ⟨hAlpha, hposition,
          fiveNode_nodal_eval_pos_on_upperPivot hord
            ⟨hthetaLeft, hthetaRight⟩⟩)

/-- Orbit form: an exact positive five-node three-step block and its
degree-six completion automatically supply the neutral-node boundary
geometry, with no separate sign or interlacing assumption. -/
theorem positiveFiveNodeBlock_neutralBoundaryGeometry
    {lam y z : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hord : FiveNodeStrictOrder lam)
    (hyz : IsThreeStepSpectralBlock lam y z)
    (hy : ∀ i, y i ≠ 0) (hz : ∀ i, z i ≠ 0)
    {alpha h : ℝ} {Q : ℝ[X]}
    (hQ : Q.IsMonicOfDegree 3)
    (hfactor :
      threeStepLimitPolynomial (threeStepCoefficients lam y) * Q -
          C (threeStepEnergy lam y) =
        Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hneutral :
      (threeStepLimitPolynomial (threeStepCoefficients lam y)).eval h *
          Q.eval h = -threeStepEnergy lam y) :
    FiveNodeNeutralBoundaryGeometry lam
      (fiveNodePivot lam (spectralWeight y)) alpha
      (threeStepEnergy lam y) h
      (threeStepLimitPolynomial (threeStepCoefficients lam y)) Q := by
  have hgeom := positiveFiveNodeBlock_commonSecondKindInterlacing
    hlam hord hyz hy hz hQ hfactor
  exact hgeom.neutralBoundaryGeometry hord
    (isThreeStepSpectralBlock_energy_pos hyz) hfactor hneutral

end

end ProofProject
