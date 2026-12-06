module

public import ProofProject.RestartFourEndpointValueKernelPOff
public import ProofProject.RestartFourEndpointValueKernelQOff

@[expose] public section


namespace ProofProject

noncomputable section

open Set

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
private theorem restartFourLeft_tangentRate01_fromValueCells_raw :
    ∀ a ∈ Icc restartFourLeftCriticalAlphaLower restartFourLeftCriticalAlphaUpper,
    ∀ h0 ∈ Icc restartFourLeftRemovedZeroLower restartFourLeftRemovedZeroUpper,
    ∀ h1 ∈ Icc restartFourLeftRemovedOneLower restartFourLeftRemovedOneUpper,
    ∀ x0 ∈ Icc restartFourLeftExternalZeroLower restartFourLeftExternalZeroUpper,
    ∀ x1 ∈ Icc restartFourLeftExternalOneLower restartFourLeftExternalOneUpper,
    ∀ kp ∈ Icc (4.6046973626114047 : ℝ) (4.6046973626114053 : ℝ),
    ∀ kq ∈ Icc (6.05433052835705825 : ℝ) (6.05433052835705905 : ℝ),
    (-2 / restartFourC) *
        restartFourTangentBracketOffDiagonalFromCellsArithmetic
          restartFourQLowerEndpoint a h0 h1 x1 x0 kp kq ∈ Icc
      (30.252230487522805 : ℝ)
      (30.252230487522824 : ℝ) := by
  restart_four_left_tangent_value_from_cells_certificate

theorem restartFourLeft_tangentRate01_raw :
    ∀ a ∈ Icc restartFourLeftCriticalAlphaLower restartFourLeftCriticalAlphaUpper,
    ∀ h0 ∈ Icc restartFourLeftRemovedZeroLower restartFourLeftRemovedZeroUpper,
    ∀ h1 ∈ Icc restartFourLeftRemovedOneLower restartFourLeftRemovedOneUpper,
    ∀ x0 ∈ Icc restartFourLeftExternalZeroLower restartFourLeftExternalZeroUpper,
    ∀ x1 ∈ Icc restartFourLeftExternalOneLower restartFourLeftExternalOneUpper,
    (-2 / restartFourC) *
        restartFourTangentBracketOffDiagonalSyntheticArithmetic
          restartFourQLowerEndpoint a h0 h1 x1 x0 ∈ Icc
      (30.252230487522805 : ℝ)
      (30.252230487522824 : ℝ) := by
  intro a ha h0 hh0 h1 hh1 x0 hx0 x1 hx1
  have hkpRaw := restartFourLeft_pOffDiagonalValue_raw
    a ha h0 hh0 h1 hh1 x0 hx0 x1 hx1
  have hkqRaw := restartFourLeft_qOffDiagonalValue_raw
    a ha h0 hh0 h1 hh1 x0 hx0 x1 hx1
  have hxne : x1 ≠ x0 := by
    norm_num [restartFourLeftExternalZeroLower,
      restartFourLeftExternalZeroUpper,
      restartFourLeftExternalOneLower,
      restartFourLeftExternalOneUpper] at hx0 hx1 ⊢
    linarith
  have hkp :
      restartFourPReducedKernelOffDiagonalSyntheticArithmetic
          restartFourQLowerEndpoint a h0 h1 x1 x0 ∈
        Icc (4.6046973626114047 : ℝ) (4.6046973626114053 : ℝ) := by
    rw [restartFourPReducedKernelOffDiagonalSynthetic_swap hxne]
    exact hkpRaw
  have hkq :
      restartFourQReducedKernelOffDiagonalSyntheticArithmetic
          restartFourQLowerEndpoint a h0 h1 x1 x0 ∈
        Icc (6.05433052835705825 : ℝ) (6.05433052835705905 : ℝ) := by
    rw [restartFourQReducedKernelOffDiagonalSynthetic_swap hxne]
    exact hkqRaw
  have hcell := restartFourLeft_tangentRate01_fromValueCells_raw
    a ha h0 hh0 h1 hh1 x0 hx0 x1 hx1 _ hkp _ hkq
  rw [← restartFourTangentBracketOffDiagonalSynthetic_eq_fromCells] at hcell
  exact hcell

end

end ProofProject
