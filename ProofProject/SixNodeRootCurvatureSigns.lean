module

public import ProofProject.SixNodeCurvature
public import ProofProject.SixNodeFixedCycleSigns

@[expose] public section


/-!
# Curvature signs throughout the two separated six-node root gaps

The fixed-sheet product is strictly positive on the two gaps where the
nodal sextic is positive.  Consequently neither cubic factor can vanish
there, and its node sign propagates through the entire gap.  This packages
the sign hypotheses needed by the two root-curvature formulas.
-/

namespace ProofProject

noncomputable section

open Set Polynomial

private theorem cubic_pos_on_first_sixNode_rootGap
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {P Q : Polynomial ℝ} {C x : ℝ}
    (hC : 0 < C)
    (hfixed : P * Q = sixNodeNodalPolynomial lam + Polynomial.C C)
    (hPnode : 0 < P.eval (lam 1))
    (hx : x ∈ Ioo (lam 1) (lam 2)) :
    0 < P.eval x := by
  have hnonzero : ∀ t ∈ Ioo (lam 1) (lam 2), P.eval t ≠ 0 := by
    intro t ht hzero
    have heval := sixNode_fixedSheet_eval (t := t) hfixed
    rw [hzero, zero_mul] at heval
    linarith [sixNodeNodalPolynomial_pos_on_one_two hord ht]
  rcases lt_or_gt_of_ne (hnonzero x hx) with hneg | hpos
  · obtain ⟨t, ht, htzero⟩ :=
      polynomial_exists_root_Ioo_of_eval_pos_neg hx.1 hPnode hneg
    exact False.elim ((hnonzero t ⟨ht.1, lt_trans ht.2 hx.2⟩) htzero)
  · exact hpos

private theorem cubic_neg_on_second_sixNode_rootGap
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {P Q : Polynomial ℝ} {C x : ℝ}
    (hC : 0 < C)
    (hfixed : P * Q = sixNodeNodalPolynomial lam + Polynomial.C C)
    (hPnode : P.eval (lam 3) < 0)
    (hx : x ∈ Ioo (lam 3) (lam 4)) :
    P.eval x < 0 := by
  have hnonzero : ∀ t ∈ Ioo (lam 3) (lam 4), P.eval t ≠ 0 := by
    intro t ht hzero
    have heval := sixNode_fixedSheet_eval (t := t) hfixed
    rw [hzero, zero_mul] at heval
    linarith [sixNodeNodalPolynomial_pos_on_three_four hord ht]
  rcases lt_or_gt_of_ne (hnonzero x hx) with hneg | hpos
  · exact hneg
  · obtain ⟨t, ht, htzero⟩ :=
      polynomial_exists_root_Ioo_of_eval_neg_pos hx.1 hPnode hpos
    exact False.elim ((hnonzero t ⟨ht.1, lt_trans ht.2 hx.2⟩) htzero)

/-- Both fixed-sheet cubic factors have the required signs at every pair of
points in the two positive nodal gaps. -/
theorem sixNode_fixedSheetCubicSigns_at_rootGaps
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {P Q : Polynomial ℝ} {C rho sigma : ℝ}
    (hC : 0 < C)
    (hfixed : P * Q = sixNodeNodalPolynomial lam + Polynomial.C C)
    (hP : SixNodeFixedSheetCubicSigns lam P)
    (hQ : SixNodeFixedSheetCubicSigns lam Q)
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4)) :
    0 < P.eval rho ∧ 0 < Q.eval rho ∧
      P.eval sigma < 0 ∧ Q.eval sigma < 0 := by
  have hfixedComm : Q * P =
      sixNodeNodalPolynomial lam + Polynomial.C C := by
    simpa [mul_comm] using hfixed
  refine ⟨
    cubic_pos_on_first_sixNode_rootGap hord hC hfixed hP.2.1 hrho,
    cubic_pos_on_first_sixNode_rootGap hord hC hfixedComm hQ.2.1 hrho,
    cubic_neg_on_second_sixNode_rootGap hord hC hfixed hP.2.2.2.1 hsigma,
    cubic_neg_on_second_sixNode_rootGap hord hC hfixedComm
      hQ.2.2.2.1 hsigma⟩

/-- Fixed-sheet node signs and separated root rectangles imply simultaneous
strict positivity of the two exact curvature coefficients. -/
theorem sixNode_rootCurvatures_pos_of_fixedSheetCubicSigns
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {P Q : Polynomial ℝ} {C rho sigma : ℝ}
    (hC : 0 < C)
    (hfixed : P * Q =
      sixNodeNodalPolynomial lam + Polynomial.C C)
    (hP : SixNodeFixedSheetCubicSigns lam P)
    (hQ : SixNodeFixedSheetCubicSigns lam Q)
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4)) :
    0 < sixNodeFirstRootCurvature
        P Q (sixNodeNodalPolynomial lam) C rho sigma ∧
      0 < sixNodeSecondRootCurvature
        P Q (sixNodeNodalPolynomial lam) C rho sigma := by
  obtain ⟨hPrho, hQrho, hPsigma, hQsigma⟩ :=
    sixNode_fixedSheetCubicSigns_at_rootGaps
      hord hC hfixed hP hQ hrho hsigma
  exact sixNode_rootCurvatures_pos hC
    (sixNodeNodalPolynomial_pos_on_one_two hord hrho)
    (sixNodeNodalPolynomial_pos_on_three_four hord hsigma)
    hPrho hQrho hPsigma hQsigma

/-- A positive canonical fixed sheet supplies the nodal sign pattern for
both of its consecutive canonical cubics. -/
theorem sixNodeCanonicalFixedSheet_cubicSigns
    {lam w : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    SixNodeFixedSheetCubicSigns lam (sixNodeCanonicalCubic lam w) ∧
      SixNodeFixedSheetCubicSigns lam
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)) := by
  let w₁ := threeStepWeightMap lam w
  have hC : 0 < threeStepWeightEnergy lam w :=
    sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hw
  have heval : ∀ i,
      threeStepWeightEval lam w (lam i) ≠ 0 := by
    intro i hzero
    have hi := sixNode_product_at_nodes_of_fixedSheet hfixed i
    have hzero' : (sixNodeCanonicalCubic lam w).eval (lam i) = 0 := by
      simpa [sixNodeCanonicalCubic_eval] using hzero
    rw [hzero', zero_mul] at hi
    exact hC.ne' hi.symm
  have hw₁ : ∀ i, 0 < w₁ i := by
    intro i
    exact threeStepWeightMap_pos (hw i) (heval i) hC
  obtain ⟨phaseP, hphaseP⟩ :=
    exists_sixNodeCanonicalFactorPhase hord.injective hw
  obtain ⟨phaseQ, hphaseQ⟩ :=
    exists_sixNodeCanonicalFactorPhase hord.injective hw₁
  have hfixedPhase : phaseP.cubic * phaseQ.cubic =
      sixNodeNodalPolynomial lam + Polynomial.C (threeStepWeightEnergy lam w) := by
    simpa [hphaseP.cubic_eq, hphaseQ.cubic_eq, w₁] using hfixed
  have hsigns := positiveCanonicalSixNodeFixedPair_cubicSigns
    hord hw hw₁ hphaseP hphaseQ hC hfixedPhase
  simpa [hphaseP.cubic_eq, hphaseQ.cubic_eq, w₁] using hsigns

/-- The exact curvature constants at a positive canonical fixed sheet are
strictly positive for every separated pair of second-kind roots. -/
theorem sixNodeCanonicalFixedSheet_rootCurvatures_pos
    {lam w : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    {rho sigma : ℝ}
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4)) :
    0 < sixNodeFirstRootCurvature
        (sixNodeCanonicalCubic lam w)
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))
        (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam w)
        rho sigma ∧
      0 < sixNodeSecondRootCurvature
        (sixNodeCanonicalCubic lam w)
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))
        (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam w)
        rho sigma := by
  obtain ⟨hP, hQ⟩ :=
    sixNodeCanonicalFixedSheet_cubicSigns hord hw hfixed
  exact sixNode_rootCurvatures_pos_of_fixedSheetCubicSigns
    hord (sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hw)
    hfixed hP hQ hrho hsigma

end

end ProofProject
