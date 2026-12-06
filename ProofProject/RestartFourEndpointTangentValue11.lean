module

public import ProofProject.RestartFourEndpointValueKernelP1
public import ProofProject.RestartFourEndpointValueKernelQ1

@[expose] public section


namespace ProofProject

noncomputable section

open Set

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
private theorem restartFourLeft_tangentRate11_fromValueCells_raw :
    ∀ a ∈ Icc restartFourLeftCriticalAlphaLower restartFourLeftCriticalAlphaUpper,
    ∀ h0 ∈ Icc restartFourLeftRemovedZeroLower restartFourLeftRemovedZeroUpper,
    ∀ h1 ∈ Icc restartFourLeftRemovedOneLower restartFourLeftRemovedOneUpper,
    ∀ x1 ∈ Icc restartFourLeftExternalOneLower restartFourLeftExternalOneUpper,
    ∀ kp ∈ Icc (1.9925960974970688 : ℝ) (1.9925960974970705 : ℝ),
    ∀ kq ∈ Icc (3876.97556870845 : ℝ) (3876.97556870847 : ℝ),
    (-2 / restartFourC) *
        restartFourTangentBracketDiagonalFromCellsArithmetic
          restartFourQLowerEndpoint a h0 h1 x1 kp kq ∈ Icc
      (-21.6853346162471 : ℝ)
      (-21.6853346162467 : ℝ) := by
  restart_four_left_tangent_value_from_cells_certificate

theorem restartFourLeft_tangentRate11_raw :
    ∀ a ∈ Icc restartFourLeftCriticalAlphaLower restartFourLeftCriticalAlphaUpper,
    ∀ h0 ∈ Icc restartFourLeftRemovedZeroLower restartFourLeftRemovedZeroUpper,
    ∀ h1 ∈ Icc restartFourLeftRemovedOneLower restartFourLeftRemovedOneUpper,
    ∀ x1 ∈ Icc restartFourLeftExternalOneLower restartFourLeftExternalOneUpper,
    (-2 / restartFourC) *
        restartFourTangentBracketDiagonalSyntheticArithmetic
          restartFourQLowerEndpoint a h0 h1 x1 ∈ Icc
      (-21.6853346162471 : ℝ)
      (-21.6853346162467 : ℝ) := by
  intro a ha h0 hh0 h1 hh1 x1 hx1
  have hkp := restartFourLeft_pDiagonalValue1_raw
    a ha h0 hh0 h1 hh1 x1 hx1
  have hkq := restartFourLeft_qDiagonalValue1_raw
    a ha h0 hh0 h1 hh1 x1 hx1
  have hcell := restartFourLeft_tangentRate11_fromValueCells_raw
    a ha h0 hh0 h1 hh1 x1 hx1 _ hkp _ hkq
  rw [← restartFourTangentBracketDiagonalSynthetic_eq_fromCells] at hcell
  exact hcell

end

end ProofProject
