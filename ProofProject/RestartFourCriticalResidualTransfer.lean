module

public import ProofProject.RestartFourCriticalResidualBridge

@[expose] public section


namespace ProofProject

noncomputable section

open Set

theorem restartFourDirectNumeratorValue_eq_fromDeltaArithmetic
    (q a : ℝ) (g : Fin 2) (z : ℝ) :
    restartFourDirectNumeratorValue q a g z =
      restartFourNumeratorFromDeltaArithmetic q a
        (restartFourExternalScalar q g) z
        (restartFourDeltaScalar q a)
        (restartFourDeltaScalar q (restartFourExternalScalar q g))
        (restartFourDeltaScalar q z) := by
  simp only [restartFourDirectNumeratorValue,
    restartFourNumeratorFromDeltaArithmetic,
    restartFourPScalar_eq_arithmetic,
    restartFourQScalar_eq_arithmetic,
    restartFourDirectVC_eq_arithmetic,
    restartFourDirectNormal_eq_arithmetic]

theorem restartFourDirectNumeratorValue_eq_plusArithmetic_of_delta
    {q a z : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (g : Fin 2)
    (hdz : restartFourDeltaScalar q z =
      restartFourDeltaQuotientArithmetic q
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5) z) :
    restartFourDirectNumeratorValue q a g z =
      restartFourNumeratorPlusArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g) z := by
  rw [restartFourDirectNumeratorValue_eq_fromDeltaArithmetic,
    restartFourDeltaScalar_alpha_eq_quotientArithmetic hq ha,
    restartFourDeltaScalar_external_eq_plusArithmetic hq g, hdz]
  exact restartFourNumeratorFromDelta_eq_plusArithmetic
    (restartFourExternal_product_arithmetic hq g)
    (restartFourPArithmetic_alpha_ne_zero ha)
    (restartFourQArithmetic_alpha_ne_zero hq ha)
    (restartFourPArithmetic_external_ne_zero hq g)
    (restartFourExternalScalar_ne_alpha hq ha g)

theorem restartFourDirectNumeratorValue_zero_eq_plusArithmetic
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (g : Fin 2) :
    restartFourDirectNumeratorValue q a g 0 =
      restartFourNumeratorPlusArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g) 0 := by
  exact restartFourDirectNumeratorValue_eq_plusArithmetic_of_delta hq ha g
    (restartFourDeltaScalar_zero_eq_quotientArithmetic hq)

theorem restartFourDirectNumeratorValue_one_eq_plusArithmetic
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (g : Fin 2) :
    restartFourDirectNumeratorValue q a g 1 =
      restartFourNumeratorPlusArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g) 1 := by
  exact restartFourDirectNumeratorValue_eq_plusArithmetic_of_delta hq ha g
    (restartFourDeltaScalar_one_eq_quotientArithmetic hq)

theorem restartFourDirectTangentRate_eq_plusArithmetic
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (h g : Fin 2) :
    restartFourDirectTangentRate q a h g =
      restartFourTangentRatePlusArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g)
        (restartFourExternalScalar q h)
        (restartFourDeltaPlusArithmetic
          (restartFourMinusRootBranch q 2)
          (restartFourMinusRootBranch q 5)
          (restartFourExternalScalar q h)) := by
  simp [restartFourDirectTangentRate,
    restartFourDirectTangentVector,
    restartFourTangentRatePlusArithmetic,
    restartFourDirectNumeratorValue_zero_eq_plusArithmetic hq ha,
    restartFourDirectNumeratorValue_one_eq_plusArithmetic hq ha,
    restartFourDeltaScalar_zero_eq_quotientArithmetic hq,
    restartFourDeltaScalar_one_eq_quotientArithmetic hq,
    restartFourDeltaScalar_external_eq_plusArithmetic hq,
    restartFourDirectVC_eq_arithmetic]

theorem restartFourCriticalDirectionalRate_eq_plusArithmetic
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (h : Fin 2) :
    restartFourCriticalDirectionalRate q a h =
      restartFourDirectionalRatePlusArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q 0)
        (restartFourExternalScalar q 1)
        (restartFourExternalScalar q h)
        (restartFourDeltaPlusArithmetic
          (restartFourMinusRootBranch q 2)
          (restartFourMinusRootBranch q 5)
          (restartFourExternalScalar q h)) := by
  simp [restartFourCriticalDirectionalRate,
    restartFourCriticalDirection,
    restartFourDirectionalRatePlusArithmetic,
    restartFourDirectTangentRate_eq_plusArithmetic hq ha,
    restartFourDirectNormal_eq_plusArithmetic hq ha,
    Fin.sum_univ_two]
  ring

theorem restartFourCriticalResidual_eq_plusArithmetic
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) :
    restartFourCriticalResidual q a =
      restartFourResidualPlusArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q 0)
        (restartFourExternalScalar q 1) := by
  simp [restartFourCriticalResidual,
    restartFourResidualPlusArithmetic,
    restartFourCriticalDirectionalRate_eq_plusArithmetic hq ha]

theorem restartFourCritical_residualLower_certified
    (q : ℝ) (hq : q ∈ restartFourQInterval) :
    0 < restartFourCriticalResidual q restartFourAlphaLowerEndpoint := by
  have ha : restartFourAlphaLowerEndpoint ∈ restartFourAlphaInterval := by
    norm_num [restartFourAlphaLowerEndpoint, restartFourAlphaInterval]
  rw [restartFourCriticalResidual_eq_plusArithmetic hq ha]
  have hq' : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ) := by
    simpa [restartFourQInterval] using hq
  have h := restartFourCritical_residualLower_plus_certified hq'
    (restartFourCritical_removedZero_mem hq)
    (restartFourCritical_removedOne_mem hq)
    (restartFourCritical_externalZero_mem hq)
    (restartFourCritical_externalOne_mem hq)
  norm_num [restartFourAlphaLowerEndpoint] at h ⊢
  linarith

theorem restartFourCritical_residualUpper_certified
    (q : ℝ) (hq : q ∈ restartFourQInterval) :
    restartFourCriticalResidual q restartFourAlphaUpperEndpoint < 0 := by
  have ha : restartFourAlphaUpperEndpoint ∈ restartFourAlphaInterval := by
    norm_num [restartFourAlphaUpperEndpoint, restartFourAlphaInterval]
  rw [restartFourCriticalResidual_eq_plusArithmetic hq ha]
  have hq' : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ) := by
    simpa [restartFourQInterval] using hq
  have h := restartFourCritical_residualUpper_plus_certified hq'
    (restartFourCritical_removedZero_mem hq)
    (restartFourCritical_removedOne_mem hq)
    (restartFourCritical_externalZero_mem hq)
    (restartFourCritical_externalOne_mem hq)
  norm_num [restartFourAlphaUpperEndpoint] at h ⊢
  linarith

end

end ProofProject
