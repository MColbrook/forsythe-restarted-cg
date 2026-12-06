module

public import ProofProject.RestartFourCriticalAlphaTightRateCellTactic

@[expose] public section


namespace ProofProject
noncomputable section
open Set

private theorem restartFourCriticalAlphaTightRate01_fromScalarCells_raw :
    ∀ px ∈ Icc (0.0052992849 : ℝ) (0.0052992850 : ℝ),
    ∀ py ∈ Icc (-51.139708 : ℝ) (-51.139707 : ℝ),
    ∀ rq ∈ Icc (-7.352885 : ℝ) (-7.352883 : ℝ),
    ∀ drq ∈ Icc (12.034217 : ℝ) (12.034219 : ℝ),
    ∀ normal ∈ Icc (770325 / 10000000 : ℝ) (770326 / 10000000 : ℝ),
    ∀ dnormal ∈ Icc (1982059 / 10000000 : ℝ) (1982060 / 10000000 : ℝ),
    ∀ dkp ∈ Icc (3.1550252 : ℝ) (3.1550257 : ℝ),
    ∀ dkq ∈ Icc (-2.5772894 : ℝ) (-2.5772889 : ℝ),
    restartFourTangentRateOffDiagonalAlphaScalarCellsArithmetic
        px py rq drq normal dnormal dkp dkq ∈
      Icc (-21.20067 : ℝ) (-21.20063 : ℝ) := by
  restart_four_alpha_rate_scalar_certificate

theorem restartFourCriticalAlphaTightRate01_raw
    {q a h0 h1 x0 x1 : ℝ}
    (hq : q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ))
    (ha : a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper)
    (hh0 : h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ))
    (hh1 : h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ))
    (hx0 : x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ))
    (hx1 : x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ)) :
    restartFourTangentRateOffDiagonalAlphaFromKernelCellsArithmetic q a h0 h1 x1 x0
        (restartFourPReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic
          q a h0 h1 x1 x0)
        (restartFourQReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic
          q a h0 h1 x1 x0) ∈
      Icc (-21.20067 : ℝ) (-21.20063 : ℝ) := by
  have hp := restartFourCriticalAlphaTightPOffDiagonalAlpha_raw
    q hq a ha h0 hh0 h1 hh1 x0 hx0 x1 hx1
  have hqk := restartFourCriticalAlphaTightQOffDiagonalAlpha_raw
    q hq a ha h0 hh0 h1 hh1 x0 hx0 x1 hx1
  rw [restartFourPReducedKernelOffDiagonalSyntheticAlphaDeriv_swap
    q a h0 h1 x0 x1] at hp
  rw [restartFourQReducedKernelOffDiagonalSyntheticAlphaDeriv_swap
    q a h0 h1 x0 x1] at hqk
  rw [restartFourTangentRateOffDiagonalAlphaFromKernelCells_eq_scalarCells]
  exact restartFourCriticalAlphaTightRate01_fromScalarCells_raw
    _ (restartFourCriticalAlphaTightRatePValue1_raw x1 hx1)
    _ (restartFourCriticalAlphaTightRatePValue0_raw x0 hx0)
    _ (restartFourCriticalAlphaTightRateRatio0_raw
      q hq a ha h0 hh0 h1 hh1 x0 hx0)
    _ (restartFourCriticalAlphaTightRateRatioAlpha0_raw
      q hq a ha h0 hh0 h1 hh1 x0 hx0)
    _ (restartFourCriticalAlphaQTightNormalValue1_raw q hq a ha x1 hx1)
    _ (restartFourCriticalAlphaTightNormalAlphaPartial1_raw q hq a ha x1 hx1)
    _ hp _ hqk

end
end ProofProject
