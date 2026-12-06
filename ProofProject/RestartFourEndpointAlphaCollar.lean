module

public import ProofProject.RestartFourCriticalNumericalPackage
public import ProofProject.RestartFourEndpointRootCollars

@[expose] public section


/-!
# Tight critical-alpha collar at the left Hopf endpoint

The critical residual is evaluated only at the exact left parameter endpoint
and at two rational alpha faces.  Four endpoint numerators are checked once
per face and then composed through the reduced residual formula.  This avoids
both duplicated expansion and any broad two-dimensional interval evaluation.
-/

namespace ProofProject

noncomputable section

open Set

def restartFourLeftCriticalAlphaLower : ℝ :=
  2952194200028029 / 10000000000000000

def restartFourLeftCriticalAlphaUpper : ℝ :=
  2952194200028030 / 10000000000000000

macro "restart_four_left_numerator_certificate" : tactic =>
  `(tactic| simp only [restartFourNumeratorPlusArithmetic,
      restartFourPScaledKernelArithmetic,
      restartFourQScaledKernelPlusArithmetic,
      restartFourDirectNormalPlusArithmetic,
      restartFourDeltaQuotientArithmetic,
      restartFourDeltaPlusArithmetic,
      restartFourVCArithmetic,
      restartFourPArithmeticValue,
      restartFourQArithmeticValue,
      restartFourReducedBase,
      restartFourC,
      restartFourQLowerEndpoint,
      restartFourLeftCriticalAlphaLower,
      restartFourLeftCriticalAlphaUpper,
      restartFourLeftRemovedZeroLower,
      restartFourLeftRemovedZeroUpper,
      restartFourLeftRemovedOneLower,
      restartFourLeftRemovedOneUpper,
      restartFourLeftExternalZeroLower,
      restartFourLeftExternalZeroUpper,
      restartFourLeftExternalOneLower,
      restartFourLeftExternalOneUpper] <;>
    (set_option leancert.trust "kernel" in checked_multivariate_mem))

private theorem restartFourLeft_alphaLower_numerator00_raw :
    ∀ h0 ∈ Icc restartFourLeftRemovedZeroLower restartFourLeftRemovedZeroUpper,
    ∀ h1 ∈ Icc restartFourLeftRemovedOneLower restartFourLeftRemovedOneUpper,
    ∀ x0 ∈ Icc restartFourLeftExternalZeroLower restartFourLeftExternalZeroUpper,
    restartFourNumeratorPlusArithmetic restartFourQLowerEndpoint
        restartFourLeftCriticalAlphaLower h0 h1 x0 0 ∈ Icc
      (-2294520.236316148297039966 : ℝ)
      (-2294520.236316148297039965 : ℝ) := by
  restart_four_left_numerator_certificate

private theorem restartFourLeft_alphaLower_numerator01_raw :
    ∀ h0 ∈ Icc restartFourLeftRemovedZeroLower restartFourLeftRemovedZeroUpper,
    ∀ h1 ∈ Icc restartFourLeftRemovedOneLower restartFourLeftRemovedOneUpper,
    ∀ x0 ∈ Icc restartFourLeftExternalZeroLower restartFourLeftExternalZeroUpper,
    restartFourNumeratorPlusArithmetic restartFourQLowerEndpoint
        restartFourLeftCriticalAlphaLower h0 h1 x0 1 ∈ Icc
      (5152333.775797472080601732 : ℝ)
      (5152333.775797472080601733 : ℝ) := by
  restart_four_left_numerator_certificate

private theorem restartFourLeft_alphaLower_numerator10_raw :
    ∀ h0 ∈ Icc restartFourLeftRemovedZeroLower restartFourLeftRemovedZeroUpper,
    ∀ h1 ∈ Icc restartFourLeftRemovedOneLower restartFourLeftRemovedOneUpper,
    ∀ x1 ∈ Icc restartFourLeftExternalOneLower restartFourLeftExternalOneUpper,
    restartFourNumeratorPlusArithmetic restartFourQLowerEndpoint
        restartFourLeftCriticalAlphaLower h0 h1 x1 0 ∈ Icc
      (-158.244159172465726652 : ℝ)
      (-158.244159172465726651 : ℝ) := by
  restart_four_left_numerator_certificate

private theorem restartFourLeft_alphaLower_numerator11_raw :
    ∀ h0 ∈ Icc restartFourLeftRemovedZeroLower restartFourLeftRemovedZeroUpper,
    ∀ h1 ∈ Icc restartFourLeftRemovedOneLower restartFourLeftRemovedOneUpper,
    ∀ x1 ∈ Icc restartFourLeftExternalOneLower restartFourLeftExternalOneUpper,
    restartFourNumeratorPlusArithmetic restartFourQLowerEndpoint
        restartFourLeftCriticalAlphaLower h0 h1 x1 1 ∈ Icc
      (75.137897413355456721 : ℝ)
      (75.137897413355456722 : ℝ) := by
  restart_four_left_numerator_certificate

private theorem restartFourLeft_alphaUpper_numerator00_raw :
    ∀ h0 ∈ Icc restartFourLeftRemovedZeroLower restartFourLeftRemovedZeroUpper,
    ∀ h1 ∈ Icc restartFourLeftRemovedOneLower restartFourLeftRemovedOneUpper,
    ∀ x0 ∈ Icc restartFourLeftExternalZeroLower restartFourLeftExternalZeroUpper,
    restartFourNumeratorPlusArithmetic restartFourQLowerEndpoint
        restartFourLeftCriticalAlphaUpper h0 h1 x0 0 ∈ Icc
      (-2294520.236316148486921786 : ℝ)
      (-2294520.236316148486921785 : ℝ) := by
  restart_four_left_numerator_certificate

private theorem restartFourLeft_alphaUpper_numerator01_raw :
    ∀ h0 ∈ Icc restartFourLeftRemovedZeroLower restartFourLeftRemovedZeroUpper,
    ∀ h1 ∈ Icc restartFourLeftRemovedOneLower restartFourLeftRemovedOneUpper,
    ∀ x0 ∈ Icc restartFourLeftExternalZeroLower restartFourLeftExternalZeroUpper,
    restartFourNumeratorPlusArithmetic restartFourQLowerEndpoint
        restartFourLeftCriticalAlphaUpper h0 h1 x0 1 ∈ Icc
      (5152333.775797472505187685 : ℝ)
      (5152333.775797472505187686 : ℝ) := by
  restart_four_left_numerator_certificate

private theorem restartFourLeft_alphaUpper_numerator10_raw :
    ∀ h0 ∈ Icc restartFourLeftRemovedZeroLower restartFourLeftRemovedZeroUpper,
    ∀ h1 ∈ Icc restartFourLeftRemovedOneLower restartFourLeftRemovedOneUpper,
    ∀ x1 ∈ Icc restartFourLeftExternalOneLower restartFourLeftExternalOneUpper,
    restartFourNumeratorPlusArithmetic restartFourQLowerEndpoint
        restartFourLeftCriticalAlphaUpper h0 h1 x1 0 ∈ Icc
      (-158.244159172465719019 : ℝ)
      (-158.244159172465719018 : ℝ) := by
  restart_four_left_numerator_certificate

private theorem restartFourLeft_alphaUpper_numerator11_raw :
    ∀ h0 ∈ Icc restartFourLeftRemovedZeroLower restartFourLeftRemovedZeroUpper,
    ∀ h1 ∈ Icc restartFourLeftRemovedOneLower restartFourLeftRemovedOneUpper,
    ∀ x1 ∈ Icc restartFourLeftExternalOneLower restartFourLeftExternalOneUpper,
    restartFourNumeratorPlusArithmetic restartFourQLowerEndpoint
        restartFourLeftCriticalAlphaUpper h0 h1 x1 1 ∈ Icc
      (75.137897413355452487 : ℝ)
      (75.137897413355452488 : ℝ) := by
  restart_four_left_numerator_certificate

private theorem restartFourLeft_alphaLower_residual_fromCells_raw :
    ∀ h0 ∈ Icc restartFourLeftRemovedZeroLower restartFourLeftRemovedZeroUpper,
    ∀ h1 ∈ Icc restartFourLeftRemovedOneLower restartFourLeftRemovedOneUpper,
    ∀ x0 ∈ Icc restartFourLeftExternalZeroLower restartFourLeftExternalZeroUpper,
    ∀ x1 ∈ Icc restartFourLeftExternalOneLower restartFourLeftExternalOneUpper,
    ∀ n00 ∈ Icc
      (-2294520.236316148297039966 : ℝ)
      (-2294520.236316148297039965 : ℝ),
    ∀ n01 ∈ Icc
      (5152333.775797472080601732 : ℝ)
      (5152333.775797472080601733 : ℝ),
    ∀ n10 ∈ Icc
      (-158.244159172465726652 : ℝ)
      (-158.244159172465726651 : ℝ),
    ∀ n11 ∈ Icc
      (75.137897413355456721 : ℝ)
      (75.137897413355456722 : ℝ),
    (1 / 1000000000000 : ℚ) ≤
      restartFourResidualFromCellsArithmetic restartFourQLowerEndpoint
        restartFourLeftCriticalAlphaLower h0 h1 x0 x1 n00 n01 n10 n11 := by
  simp only [restartFourResidualFromCellsArithmetic,
    restartFourEndpointLinearArithmetic,
    restartFourDeltaQuotientArithmetic,
    restartFourDeltaPlusArithmetic,
    restartFourDirectNormalPlusArithmetic,
    restartFourPArithmeticValue,
    restartFourQArithmeticValue,
    restartFourC,
    restartFourQLowerEndpoint,
    restartFourLeftCriticalAlphaLower,
    restartFourLeftRemovedZeroLower,
    restartFourLeftRemovedZeroUpper,
    restartFourLeftRemovedOneLower,
    restartFourLeftRemovedOneUpper,
    restartFourLeftExternalZeroLower,
    restartFourLeftExternalZeroUpper,
    restartFourLeftExternalOneLower,
    restartFourLeftExternalOneUpper]
  checked_multivariate_bound (trust := kernel)

private theorem restartFourLeft_alphaUpper_residual_fromCells_raw :
    ∀ h0 ∈ Icc restartFourLeftRemovedZeroLower restartFourLeftRemovedZeroUpper,
    ∀ h1 ∈ Icc restartFourLeftRemovedOneLower restartFourLeftRemovedOneUpper,
    ∀ x0 ∈ Icc restartFourLeftExternalZeroLower restartFourLeftExternalZeroUpper,
    ∀ x1 ∈ Icc restartFourLeftExternalOneLower restartFourLeftExternalOneUpper,
    ∀ n00 ∈ Icc
      (-2294520.236316148486921786 : ℝ)
      (-2294520.236316148486921785 : ℝ),
    ∀ n01 ∈ Icc
      (5152333.775797472505187685 : ℝ)
      (5152333.775797472505187686 : ℝ),
    ∀ n10 ∈ Icc
      (-158.244159172465719019 : ℝ)
      (-158.244159172465719018 : ℝ),
    ∀ n11 ∈ Icc
      (75.137897413355452487 : ℝ)
      (75.137897413355452488 : ℝ),
    restartFourResidualFromCellsArithmetic restartFourQLowerEndpoint
        restartFourLeftCriticalAlphaUpper h0 h1 x0 x1 n00 n01 n10 n11 ≤
      (-1 / 100000000000 : ℚ) := by
  simp only [restartFourResidualFromCellsArithmetic,
    restartFourEndpointLinearArithmetic,
    restartFourDeltaQuotientArithmetic,
    restartFourDeltaPlusArithmetic,
    restartFourDirectNormalPlusArithmetic,
    restartFourPArithmeticValue,
    restartFourQArithmeticValue,
    restartFourC,
    restartFourQLowerEndpoint,
    restartFourLeftCriticalAlphaUpper,
    restartFourLeftRemovedZeroLower,
    restartFourLeftRemovedZeroUpper,
    restartFourLeftRemovedOneLower,
    restartFourLeftRemovedOneUpper,
    restartFourLeftExternalZeroLower,
    restartFourLeftExternalZeroUpper,
    restartFourLeftExternalOneLower,
    restartFourLeftExternalOneUpper]
  checked_multivariate_bound (trust := kernel)

private theorem restartFourLeft_residualLower_plus_certified :
    0 < restartFourResidualPlusArithmetic restartFourQLowerEndpoint
      restartFourLeftCriticalAlphaLower
      (restartFourMinusRootBranch restartFourQLowerEndpoint 2)
      (restartFourMinusRootBranch restartFourQLowerEndpoint 5)
      (restartFourExternalScalar restartFourQLowerEndpoint 0)
      (restartFourExternalScalar restartFourQLowerEndpoint 1) := by
  rw [restartFourResidualPlus_eq_reducedArithmetic,
    restartFourResidualReduced_eq_fromCellsArithmetic]
  have h := restartFourLeft_alphaLower_residual_fromCells_raw
    _ restartFourLeft_removedZero_mem_tight
    _ restartFourLeft_removedOne_mem_tight
    _ restartFourLeft_externalZero_mem_tight
    _ restartFourLeft_externalOne_mem_tight
    _ (restartFourLeft_alphaLower_numerator00_raw
      _ restartFourLeft_removedZero_mem_tight
      _ restartFourLeft_removedOne_mem_tight
      _ restartFourLeft_externalZero_mem_tight)
    _ (restartFourLeft_alphaLower_numerator01_raw
      _ restartFourLeft_removedZero_mem_tight
      _ restartFourLeft_removedOne_mem_tight
      _ restartFourLeft_externalZero_mem_tight)
    _ (restartFourLeft_alphaLower_numerator10_raw
      _ restartFourLeft_removedZero_mem_tight
      _ restartFourLeft_removedOne_mem_tight
      _ restartFourLeft_externalOne_mem_tight)
    _ (restartFourLeft_alphaLower_numerator11_raw
      _ restartFourLeft_removedZero_mem_tight
      _ restartFourLeft_removedOne_mem_tight
      _ restartFourLeft_externalOne_mem_tight)
  norm_num at h ⊢
  linarith

private theorem restartFourLeft_residualUpper_plus_certified :
    restartFourResidualPlusArithmetic restartFourQLowerEndpoint
      restartFourLeftCriticalAlphaUpper
      (restartFourMinusRootBranch restartFourQLowerEndpoint 2)
      (restartFourMinusRootBranch restartFourQLowerEndpoint 5)
      (restartFourExternalScalar restartFourQLowerEndpoint 0)
      (restartFourExternalScalar restartFourQLowerEndpoint 1) < 0 := by
  rw [restartFourResidualPlus_eq_reducedArithmetic,
    restartFourResidualReduced_eq_fromCellsArithmetic]
  have h := restartFourLeft_alphaUpper_residual_fromCells_raw
    _ restartFourLeft_removedZero_mem_tight
    _ restartFourLeft_removedOne_mem_tight
    _ restartFourLeft_externalZero_mem_tight
    _ restartFourLeft_externalOne_mem_tight
    _ (restartFourLeft_alphaUpper_numerator00_raw
      _ restartFourLeft_removedZero_mem_tight
      _ restartFourLeft_removedOne_mem_tight
      _ restartFourLeft_externalZero_mem_tight)
    _ (restartFourLeft_alphaUpper_numerator01_raw
      _ restartFourLeft_removedZero_mem_tight
      _ restartFourLeft_removedOne_mem_tight
      _ restartFourLeft_externalZero_mem_tight)
    _ (restartFourLeft_alphaUpper_numerator10_raw
      _ restartFourLeft_removedZero_mem_tight
      _ restartFourLeft_removedOne_mem_tight
      _ restartFourLeft_externalOne_mem_tight)
    _ (restartFourLeft_alphaUpper_numerator11_raw
      _ restartFourLeft_removedZero_mem_tight
      _ restartFourLeft_removedOne_mem_tight
      _ restartFourLeft_externalOne_mem_tight)
  norm_num at h ⊢
  linarith

theorem restartFourCriticalAlpha_left_mem_tight
    (hb : RestartFourCriticalAlphaBounds) :
    restartFourCriticalAlpha hb restartFourQLowerEndpoint ∈
      Icc restartFourLeftCriticalAlphaLower restartFourLeftCriticalAlphaUpper := by
  have hAlphaLower : restartFourLeftCriticalAlphaLower ∈
      restartFourAlphaInterval := by
    norm_num [restartFourLeftCriticalAlphaLower, restartFourAlphaInterval]
  have hAlphaUpper : restartFourLeftCriticalAlphaUpper ∈
      restartFourAlphaInterval := by
    norm_num [restartFourLeftCriticalAlphaUpper, restartFourAlphaInterval]
  have hspec := restartFourCriticalAlpha_spec hb restartFourQLowerEndpoint_mem
  have hLower : 0 < restartFourCriticalResidual restartFourQLowerEndpoint
      restartFourLeftCriticalAlphaLower := by
    rw [restartFourCriticalResidual_eq_plusArithmetic
      restartFourQLowerEndpoint_mem hAlphaLower]
    exact restartFourLeft_residualLower_plus_certified
  have hUpper : restartFourCriticalResidual restartFourQLowerEndpoint
      restartFourLeftCriticalAlphaUpper < 0 := by
    rw [restartFourCriticalResidual_eq_plusArithmetic
      restartFourQLowerEndpoint_mem hAlphaUpper]
    exact restartFourLeft_residualUpper_plus_certified
  have hanti := restartFourCriticalResidual_strictAntiOn hb
    restartFourQLowerEndpoint_mem
  constructor
  · apply le_of_not_gt
    intro hrootLower
    have hlt := hanti hspec.1 hAlphaLower hrootLower
    change restartFourCriticalResidual restartFourQLowerEndpoint
        restartFourLeftCriticalAlphaLower <
      restartFourCriticalResidual restartFourQLowerEndpoint
        (restartFourCriticalAlpha hb restartFourQLowerEndpoint) at hlt
    rw [hspec.2] at hlt
    linarith
  · apply le_of_not_gt
    intro hUpperRoot
    have hlt := hanti hAlphaUpper hspec.1 hUpperRoot
    change restartFourCriticalResidual restartFourQLowerEndpoint
        (restartFourCriticalAlpha hb restartFourQLowerEndpoint) <
      restartFourCriticalResidual restartFourQLowerEndpoint
        restartFourLeftCriticalAlphaUpper at hlt
    rw [hspec.2] at hlt
    linarith

end

end ProofProject
