module

public import ProofProject.RestartFourEndpointValueKernelPOff
public import ProofProject.RestartFourEndpointValueKernelQOff

@[expose] public section


namespace ProofProject

noncomputable section

open Set

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
private theorem restartFourLeft_tangentRate10_fromValueCells_raw :
    ∀ a ∈ Icc restartFourLeftCriticalAlphaLower restartFourLeftCriticalAlphaUpper,
    ∀ h0 ∈ Icc restartFourLeftRemovedZeroLower restartFourLeftRemovedZeroUpper,
    ∀ h1 ∈ Icc restartFourLeftRemovedOneLower restartFourLeftRemovedOneUpper,
    ∀ x0 ∈ Icc restartFourLeftExternalZeroLower restartFourLeftExternalZeroUpper,
    ∀ x1 ∈ Icc restartFourLeftExternalOneLower restartFourLeftExternalOneUpper,
    ∀ kp ∈ Icc (4.6046973626114047 : ℝ) (4.6046973626114053 : ℝ),
    ∀ kq ∈ Icc (6.05433052835705825 : ℝ) (6.05433052835705905 : ℝ),
    (-2 / restartFourC) *
        restartFourTangentBracketOffDiagonalFromCellsArithmetic
          restartFourQLowerEndpoint a h0 h1 x0 x1 kp kq ∈ Icc
      (245367.2076813542 : ℝ)
      (245367.2076813546 : ℝ) := by
  restart_four_left_tangent_value_from_cells_certificate

theorem restartFourLeft_tangentRate10_raw :
    ∀ a ∈ Icc restartFourLeftCriticalAlphaLower restartFourLeftCriticalAlphaUpper,
    ∀ h0 ∈ Icc restartFourLeftRemovedZeroLower restartFourLeftRemovedZeroUpper,
    ∀ h1 ∈ Icc restartFourLeftRemovedOneLower restartFourLeftRemovedOneUpper,
    ∀ x0 ∈ Icc restartFourLeftExternalZeroLower restartFourLeftExternalZeroUpper,
    ∀ x1 ∈ Icc restartFourLeftExternalOneLower restartFourLeftExternalOneUpper,
    (-2 / restartFourC) *
        restartFourTangentBracketOffDiagonalSyntheticArithmetic
          restartFourQLowerEndpoint a h0 h1 x0 x1 ∈ Icc
      (245367.2076813542 : ℝ)
      (245367.2076813546 : ℝ) := by
  intro a ha h0 hh0 h1 hh1 x0 hx0 x1 hx1
  have hkp := restartFourLeft_pOffDiagonalValue_raw
    a ha h0 hh0 h1 hh1 x0 hx0 x1 hx1
  have hkq := restartFourLeft_qOffDiagonalValue_raw
    a ha h0 hh0 h1 hh1 x0 hx0 x1 hx1
  have hcell := restartFourLeft_tangentRate10_fromValueCells_raw
    a ha h0 hh0 h1 hh1 x0 hx0 x1 hx1 _ hkp _ hkq
  rw [← restartFourTangentBracketOffDiagonalSynthetic_eq_fromCells] at hcell
  exact hcell

end

end ProofProject
