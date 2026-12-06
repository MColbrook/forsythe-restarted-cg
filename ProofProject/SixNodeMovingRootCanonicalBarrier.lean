module

public import ProofProject.SixNodeMovingRootTaylor
public import ProofProject.SixNodeMovingRootShear
public import ProofProject.SixNodeActualCurvatureEvaluation
public import ProofProject.SixNodeRootCurvatureSigns

@[expose] public section


/-!
# Canonical clean-sheet moving-root barrier

This module discharges the curvature and nonvanishing hypotheses in the
abstract moving-root Taylor barriers from the canonical positive fixed-sheet
geometry.  the hypotheses are the two transverse returned-root
first-jet identities; these are supplied by the exact triangular shear.
-/

namespace ProofProject

noncomputable section

open Set Polynomial

/-- Simultaneous local preservation of the two root-normal half-spaces at a
positive separated coprime six-node fixed sheet, conditional only on the two
transverse returned-root first jets. -/
theorem exists_sixNodeActualMovingRootNormalReturn_joint_nonneg_barrier_of_rootJets
    {lam w : Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4))
    (hrootLower : HasDerivAt
      (fun s : ℝ ↦ sixNodeActualReturnedLowerRoot
        hord.injective hw hsum hfixed hcoprime rho sigma
          (s • (![0, 1] : Fin 2 → ℝ))) 0 0)
    (hrootUpper : HasDerivAt
      (fun s : ℝ ↦ sixNodeActualReturnedUpperRoot
        hord.injective hw hsum hfixed hcoprime rho sigma
          (s • (![1, 0] : Fin 2 → ℝ))) 0 0) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ x y : ℝ,
      |x| < delta → |y| < delta →
        (0 ≤ x → 0 ≤ sixNodeActualMovingLowerRootNormalReturn
          hord.injective hw hsum hfixed hcoprime rho sigma ![x, y]) ∧
        (0 ≤ y → 0 ≤ sixNodeActualMovingUpperRootNormalReturn
          hord.injective hw hsum hfixed hcoprime rho sigma ![x, y]) := by
  have hrs : rho < sigma :=
    lt_trans hrho.2 (lt_trans hord.2.2.1 hsigma.1)
  let P := sixNodeCanonicalCubic lam w
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam w)
  let D := sixNodeNodalPolynomial lam
  let C := threeStepWeightEnergy lam w
  obtain ⟨hPsign, hQsign⟩ :=
    sixNodeCanonicalFixedSheet_cubicSigns hord hw hfixed
  have hC : 0 < C := by
    exact sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hw
  obtain ⟨hPrho, hQrho, hPsigma, hQsigma⟩ :=
    sixNode_fixedSheetCubicSigns_at_rootGaps
      hord hC hfixed hPsign hQsign hrho hsigma
  have hDrho : D.eval rho ≠ 0 :=
    (sixNodeNodalPolynomial_pos_on_one_two hord hrho).ne'
  have hDsigma : D.eval sigma ≠ 0 :=
    (sixNodeNodalPolynomial_pos_on_three_four hord hsigma).ne'
  have hcurv : HasSixNodeActualRootCurvatureEvaluations
      (sixNodeActualRootCurvatureB
        hord.injective hw hsum hfixed hcoprime)
      P Q D C rho sigma := by
    exact hasSixNodeActualRootCurvatureEvaluations_actual
      hord.injective hw hsum hfixed hcoprime hK
        hPrho.ne' hQrho.ne' hPsigma.ne hQsigma.ne hDrho hDsigma
  obtain ⟨hGammaLower, hGammaUpper⟩ :=
    sixNodeCanonicalFixedSheet_rootCurvatures_pos
      hord hw hfixed hrho hsigma
  have hfirst := sixNodeActualFactorNormalIncrement_fderiv_eq_zero
    hord.injective hw hsum hfixed hcoprime
  obtain ⟨deltaLower, hdeltaLower, hlower⟩ :=
    exists_sixNodeActualMovingLowerRootNormalReturn_nonneg_barrier
      hord.injective hw hsum hfixed hcoprime hK hrs hfirst hrootLower
        hcurv hGammaLower
  obtain ⟨deltaUpper, hdeltaUpper, hupper⟩ :=
    exists_sixNodeActualMovingUpperRootNormalReturn_nonneg_barrier
      hord.injective hw hsum hfixed hcoprime hK hrs hfirst hrootUpper
        hcurv hGammaUpper
  refine ⟨min deltaLower deltaUpper, lt_min hdeltaLower hdeltaUpper, ?_⟩
  intro x y hx hy
  have hxLower : |x| < deltaLower := hx.trans_le (min_le_left _ _)
  have hyLower : |y| < deltaLower := hy.trans_le (min_le_left _ _)
  have hxUpper : |x| < deltaUpper := hx.trans_le (min_le_right _ _)
  have hyUpper : |y| < deltaUpper := hy.trans_le (min_le_right _ _)
  constructor
  · intro hx0
    exact hlower x y hx0 hxLower hyLower
  · intro hy0
    exact hupper y x hy0 hyUpper hxUpper

/-- The exact triangular quadratic shear supplies the two transverse root
jets, so the canonical joint barrier has no additional differential
hypotheses. -/
theorem exists_sixNodeActualMovingRootNormalReturn_joint_nonneg_barrier
    {lam w : Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4)) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ x y : ℝ,
      |x| < delta → |y| < delta →
        (0 ≤ x → 0 ≤ sixNodeActualMovingLowerRootNormalReturn
          hord.injective hw hsum hfixed hcoprime rho sigma ![x, y]) ∧
        (0 ≤ y → 0 ≤ sixNodeActualMovingUpperRootNormalReturn
          hord.injective hw hsum hfixed hcoprime rho sigma ![x, y]) := by
  have hrs : rho < sigma :=
    lt_trans hrho.2 (lt_trans hord.2.2.1 hsigma.1)
  exact exists_sixNodeActualMovingRootNormalReturn_joint_nonneg_barrier_of_rootJets
    hord hw hsum hfixed hcoprime hK hrho hsigma
      (hasDerivAt_sixNodeActualReturnedLowerRoot_pureUpper
        hord.injective hw hsum hfixed hcoprime hK hrs)
      (hasDerivAt_sixNodeActualReturnedUpperRoot_pureLower
        hord.injective hw hsum hfixed hcoprime hK hrs)

end

end ProofProject
