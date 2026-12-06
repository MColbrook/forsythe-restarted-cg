module

public import ProofProject.SixNodeOrbitCombinedRootNormalForm
public import ProofProject.SixNodeRootCurvatureSigns
public import ProofProject.SixNodeBoundaryFactorCoordinates
public import ProofProject.SixNodeNonnegativeFixedCycleSigns

@[expose] public section


/-!
# Endpoint-regular returned-normal transverse coefficients

The coefficient in transverse product identities is written there as

`GammaRho / ((sigma-rho)^2 * dSigma)`.

At a horizontal endpoint both `GammaRho` and `dSigma` vanish. Cancelling
the nodal factor first gives the expression below, which is defined and
strictly positive on the closed root rectangle. The reflected coefficient
is treated at the same time.

This file proves the scalar sign calculation only. Identifying these
scalars with the base values of the continuous coefficients obtained from
the collision-ideal promotion remains a separate local-germ statement.
-/

namespace ProofProject

noncomputable section

open Set Polynomial

/-- Endpoint-regular form of the lower returned-normal transverse
coefficient `q_rho` in the transverse product identities. -/
def sixNodeLowerReturnedNormalRegularizedTransverseCoefficient
    (lam : Fin 6 → ℝ) (P Q : ℝ[X]) (C rho sigma : ℝ) : ℝ :=
  (-(sixNodeUpperNodalGapQuotient lam sigma) / C *
      (P.eval sigma / P.eval rho + Q.eval sigma / Q.eval rho)) /
    (sigma - rho) ^ 2

/-- Reflected endpoint-regular coefficient `q_sigma`. -/
def sixNodeUpperReturnedNormalRegularizedTransverseCoefficient
    (lam : Fin 6 → ℝ) (P Q : ℝ[X]) (C rho sigma : ℝ) : ℝ :=
  (-(sixNodeLowerNodalGapQuotient lam rho) / C *
      (P.eval rho / P.eval sigma + Q.eval rho / Q.eval sigma)) /
    (sigma - rho) ^ 2

/-- Away from the upper endpoints, the regularized lower coefficient is
`GammaRho / ((sigma-rho)^2*dSigma)`. -/
theorem sixNodeLowerReturnedNormalRegularizedTransverseCoefficient_eq_curvature_div
    {lam : Fin 6 → ℝ} {P Q : ℝ[X]} {C rho sigma : ℝ}
    (hC : C ≠ 0)
    (hd : sixNodeUpperRootGapWeight lam sigma ≠ 0) :
    sixNodeLowerReturnedNormalRegularizedTransverseCoefficient
        lam P Q C rho sigma =
      sixNodeFirstRootCurvature P Q (sixNodeNodalPolynomial lam)
          C rho sigma /
        ((sigma - rho) ^ 2 * sixNodeUpperRootGapWeight lam sigma) := by
  unfold sixNodeLowerReturnedNormalRegularizedTransverseCoefficient
    sixNodeFirstRootCurvature
  rw [sixNodeNodalPolynomial_eval_eq_upperGap_mul_quotient]
  field_simp

/-- Reflected interior identification. -/
theorem sixNodeUpperReturnedNormalRegularizedTransverseCoefficient_eq_curvature_div
    {lam : Fin 6 → ℝ} {P Q : ℝ[X]} {C rho sigma : ℝ}
    (hC : C ≠ 0)
    (hd : sixNodeLowerRootGapWeight lam rho ≠ 0) :
    sixNodeUpperReturnedNormalRegularizedTransverseCoefficient
        lam P Q C rho sigma =
      sixNodeSecondRootCurvature P Q (sixNodeNodalPolynomial lam)
          C rho sigma /
        ((sigma - rho) ^ 2 * sixNodeLowerRootGapWeight lam rho) := by
  unfold sixNodeUpperReturnedNormalRegularizedTransverseCoefficient
    sixNodeSecondRootCurvature
  rw [sixNodeNodalPolynomial_eval_eq_lowerGap_mul_quotient]
  field_simp

/-- The displayed lower coefficient is positive after endpoint
regularization. This statement already allows either horizontal endpoint. -/
theorem sixNodeLowerReturnedNormalRegularizedTransverseCoefficient_pos
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {P Q : ℝ[X]} {C rho sigma : ℝ}
    (hC : 0 < C) (hsigma : sigma ∈ Icc (lam 3) (lam 4))
    (hrs : rho < sigma)
    (hPrho : 0 < P.eval rho) (hQrho : 0 < Q.eval rho)
    (hPsigma : P.eval sigma < 0) (hQsigma : Q.eval sigma < 0) :
    0 < sixNodeLowerReturnedNormalRegularizedTransverseCoefficient
      lam P Q C rho sigma := by
  have hquotient : 0 < sixNodeUpperNodalGapQuotient lam sigma :=
    sixNodeUpperNodalGapQuotient_pos hord hsigma
  have hprefactor : -(sixNodeUpperNodalGapQuotient lam sigma) / C < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos hquotient) hC
  have hbracket :
      P.eval sigma / P.eval rho + Q.eval sigma / Q.eval rho < 0 :=
    sixNode_firstRatioBracket_neg hPrho hQrho hPsigma hQsigma
  have hgap : 0 < (sigma - rho) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr hrs)
  unfold sixNodeLowerReturnedNormalRegularizedTransverseCoefficient
  exact div_pos (mul_pos_of_neg_of_neg hprefactor hbracket) hgap

/-- Reflected endpoint-regular positivity. -/
theorem sixNodeUpperReturnedNormalRegularizedTransverseCoefficient_pos
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {P Q : ℝ[X]} {C rho sigma : ℝ}
    (hC : 0 < C) (hrho : rho ∈ Icc (lam 1) (lam 2))
    (hrs : rho < sigma)
    (hPrho : 0 < P.eval rho) (hQrho : 0 < Q.eval rho)
    (hPsigma : P.eval sigma < 0) (hQsigma : Q.eval sigma < 0) :
    0 < sixNodeUpperReturnedNormalRegularizedTransverseCoefficient
      lam P Q C rho sigma := by
  have hquotient : 0 < sixNodeLowerNodalGapQuotient lam rho :=
    sixNodeLowerNodalGapQuotient_pos hord hrho
  have hprefactor : -(sixNodeLowerNodalGapQuotient lam rho) / C < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos hquotient) hC
  have hbracket :
      P.eval rho / P.eval sigma + Q.eval rho / Q.eval sigma < 0 :=
    sixNode_secondRatioBracket_neg hPrho hQrho hPsigma hQsigma
  have hgap : 0 < (sigma - rho) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr hrs)
  unfold sixNodeUpperReturnedNormalRegularizedTransverseCoefficient
  exact div_pos (mul_pos_of_neg_of_neg hprefactor hbracket) hgap

theorem fixedSheetCubic_eval_pos_on_closedLowerRootGap
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {P Q : ℝ[X]} {C rho : ℝ}
    (hC : 0 < C)
    (hfixed : P * Q = sixNodeNodalPolynomial lam + Polynomial.C C)
    (hP : SixNodeFixedSheetCubicSigns lam P)
    (hQ : SixNodeFixedSheetCubicSigns lam Q)
    (hrho : rho ∈ Icc (lam 1) (lam 2)) :
    0 < P.eval rho ∧ 0 < Q.eval rho := by
  by_cases hleft : rho = lam 1
  · subst rho
    exact ⟨hP.2.1, hQ.2.1⟩
  by_cases hright : rho = lam 2
  · subst rho
    exact ⟨hP.2.2.1, hQ.2.2.1⟩
  have hrhoInterior : rho ∈ Ioo (lam 1) (lam 2) :=
    ⟨lt_of_le_of_ne hrho.1 (Ne.symm hleft),
      lt_of_le_of_ne hrho.2 hright⟩
  let sigmaMid : ℝ := (lam 3 + lam 4) / 2
  have hsigmaMid : sigmaMid ∈ Ioo (lam 3) (lam 4) := by
    dsimp only [sigmaMid]
    constructor <;> linarith [hord.2.2.2.1]
  obtain ⟨hPrho, hQrho, _hPsigma, _hQsigma⟩ :=
    sixNode_fixedSheetCubicSigns_at_rootGaps
      hord hC hfixed hP hQ hrhoInterior hsigmaMid
  exact ⟨hPrho, hQrho⟩

theorem fixedSheetCubic_eval_neg_on_closedUpperRootGap
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {P Q : ℝ[X]} {C sigma : ℝ}
    (hC : 0 < C)
    (hfixed : P * Q = sixNodeNodalPolynomial lam + Polynomial.C C)
    (hP : SixNodeFixedSheetCubicSigns lam P)
    (hQ : SixNodeFixedSheetCubicSigns lam Q)
    (hsigma : sigma ∈ Icc (lam 3) (lam 4)) :
    P.eval sigma < 0 ∧ Q.eval sigma < 0 := by
  by_cases hleft : sigma = lam 3
  · subst sigma
    exact ⟨hP.2.2.2.1, hQ.2.2.2.1⟩
  by_cases hright : sigma = lam 4
  · subst sigma
    exact ⟨hP.2.2.2.2.1, hQ.2.2.2.2.1⟩
  have hsigmaInterior : sigma ∈ Ioo (lam 3) (lam 4) :=
    ⟨lt_of_le_of_ne hsigma.1 (Ne.symm hleft),
      lt_of_le_of_ne hsigma.2 hright⟩
  let rhoMid : ℝ := (lam 1 + lam 2) / 2
  have hrhoMid : rhoMid ∈ Ioo (lam 1) (lam 2) := by
    dsimp only [rhoMid]
    constructor <;> linarith [hord.2.1]
  obtain ⟨_hPrho, _hQrho, hPsigma, hQsigma⟩ :=
    sixNode_fixedSheetCubicSigns_at_rootGaps
      hord hC hfixed hP hQ hrhoMid hsigmaInterior
  exact ⟨hPsigma, hQsigma⟩

/-- Transverse product identities and its reflection are simultaneously positive on the closed
root rectangle. The proof uses only fixed-sheet cubic signs and the
endpoint-regular nodal quotients, so a proper common factor of `P,Q` is
allowed. -/
theorem
    sixNode_returnedNormalRegularizedTransverseCoefficients_pos_of_fixedSheetCubicSigns
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {P Q : ℝ[X]} {C rho sigma : ℝ}
    (hC : 0 < C)
    (hfixed : P * Q = sixNodeNodalPolynomial lam + Polynomial.C C)
    (hP : SixNodeFixedSheetCubicSigns lam P)
    (hQ : SixNodeFixedSheetCubicSigns lam Q)
    (hrho : rho ∈ Icc (lam 1) (lam 2))
    (hsigma : sigma ∈ Icc (lam 3) (lam 4)) :
    0 < sixNodeLowerReturnedNormalRegularizedTransverseCoefficient
          lam P Q C rho sigma ∧
      0 < sixNodeUpperReturnedNormalRegularizedTransverseCoefficient
          lam P Q C rho sigma := by
  obtain ⟨hPrho, hQrho⟩ :=
    fixedSheetCubic_eval_pos_on_closedLowerRootGap
      hord hC hfixed hP hQ hrho
  obtain ⟨hPsigma, hQsigma⟩ :=
    fixedSheetCubic_eval_neg_on_closedUpperRootGap
      hord hC hfixed hP hQ hsigma
  have hrs : rho < sigma :=
    hrho.2.trans_lt (hord.2.2.1.trans_le hsigma.1)
  exact
    ⟨sixNodeLowerReturnedNormalRegularizedTransverseCoefficient_pos
        hord hC hsigma hrs hPrho hQrho hPsigma hQsigma,
      sixNodeUpperReturnedNormalRegularizedTransverseCoefficient_pos
        hord hC hrho hrs hPrho hQrho hPsigma hQsigma⟩

/-- Actual canonical boundary-fixed-sheet specialization of the transverse product identities.

The caller supplies only regularity and nonnegativity of the current
canonical phase. The next phase is automatically nonnegative, and the
boundary fixed-sheet sign theorem supplies both strict cubic sign patterns.
Thus no sign hypothesis, factor resultant, or choice of a common factor is
left in the scalar transverse-coefficient interface. -/
theorem
    sixNodeCanonicalBoundaryFixedSheet_returnedNormalRegularizedTransverseCoefficients_pos
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    (hbase : ∀ i, 0 ≤ base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : 0 < threeStepWeightEnergy lam base)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      0 < threeStepWeightEnergy lam (threeStepWeightMap lam base))
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    {rho sigma : ℝ}
    (hrho : rho ∈ Icc (lam 1) (lam 2))
    (hsigma : sigma ∈ Icc (lam 3) (lam 4)) :
    0 < sixNodeLowerReturnedNormalRegularizedTransverseCoefficient
          lam (sixNodeCanonicalCubic lam base)
            (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
            (threeStepWeightEnergy lam base) rho sigma ∧
      0 < sixNodeUpperReturnedNormalRegularizedTransverseCoefficient
          lam (sixNodeCanonicalCubic lam base)
            (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
            (threeStepWeightEnergy lam base) rho sigma := by
  obtain ⟨phaseP, hphaseP⟩ :=
    exists_sixNodeCanonicalFactorPhase_of_regular
      hord.injective hdet henergy.ne'
  obtain ⟨phaseQ, hphaseQ⟩ :=
    exists_sixNodeCanonicalFactorPhase_of_regular
      hord.injective hdetNext henergyNext.ne'
  have hnext : ∀ i, 0 ≤ threeStepWeightMap lam base i :=
    fun i ↦ threeStepWeightMap_nonneg hbase i
  have hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base) := by
    have hsign := phaseP.cubicSigns_of_nonnegative_fixedSheet
      hord (by simpa only [hphaseP.weight_eq] using hbase)
        (by simpa only [hphaseP.energy_eq] using henergy)
        henergy (by simpa only [hphaseP.cubic_eq] using hfixed)
    simpa only [hphaseP.cubic_eq] using hsign
  have hQ : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) := by
    have hfixedSwap :
        sixNodeCanonicalCubic lam (threeStepWeightMap lam base) *
            sixNodeCanonicalCubic lam base =
          sixNodeNodalPolynomial lam +
            Polynomial.C (threeStepWeightEnergy lam base) := by
      rw [mul_comm]
      exact hfixed
    have hsign := phaseQ.cubicSigns_of_nonnegative_fixedSheet
      hord (by simpa only [hphaseQ.weight_eq] using hnext)
        (by simpa only [hphaseQ.energy_eq] using henergyNext)
        henergy (by simpa only [hphaseQ.cubic_eq] using hfixedSwap)
    simpa only [hphaseQ.cubic_eq] using hsign
  exact
    sixNode_returnedNormalRegularizedTransverseCoefficients_pos_of_fixedSheetCubicSigns
      hord henergy hfixed hP hQ hrho hsigma

end

end ProofProject
