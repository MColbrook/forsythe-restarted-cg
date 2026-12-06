module

public import ProofProject.RestartFourCriticalAlphaTightRateCellTactic

@[expose] public section


namespace ProofProject
noncomputable section
open Set

private theorem restartFourCriticalAlphaTightRate10_fromScalarCells_raw :
    ∀ px ∈ Icc (-51.139708 : ℝ) (-51.139707 : ℝ),
    ∀ py ∈ Icc (0.0052992849 : ℝ) (0.0052992850 : ℝ),
    ∀ rq ∈ Icc (10.245174 : ℝ) (10.245177 : ℝ),
    ∀ drq ∈ Icc (-7.387356 : ℝ) (-7.387353 : ℝ),
    ∀ normal ∈ Icc (-66465721 / 100000 : ℝ) (-66465720 / 100000 : ℝ),
    ∀ dnormal ∈ Icc (55993575 / 100000 : ℝ) (55993576 / 100000 : ℝ),
    ∀ dkp ∈ Icc (3.1550252 : ℝ) (3.1550257 : ℝ),
    ∀ dkq ∈ Icc (-2.5772894 : ℝ) (-2.5772889 : ℝ),
    restartFourTangentRateOffDiagonalAlphaScalarCellsArithmetic
        px py rq drq normal dnormal dkp dkq ∈
      Icc (311467.5 : ℝ) (311467.9 : ℝ) := by
  restart_four_alpha_rate_scalar_certificate

theorem restartFourCriticalAlphaTightRate10_raw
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
    restartFourTangentRateOffDiagonalAlphaFromKernelCellsArithmetic q a h0 h1 x0 x1
        (restartFourPReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic
          q a h0 h1 x0 x1)
        (restartFourQReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic
          q a h0 h1 x0 x1) ∈
      Icc (311467.5 : ℝ) (311467.9 : ℝ) := by
  rw [restartFourTangentRateOffDiagonalAlphaFromKernelCells_eq_scalarCells]
  exact restartFourCriticalAlphaTightRate10_fromScalarCells_raw
    _ (restartFourCriticalAlphaTightRatePValue0_raw x0 hx0)
    _ (restartFourCriticalAlphaTightRatePValue1_raw x1 hx1)
    _ (restartFourCriticalAlphaTightRateRatio1_raw
      q hq a ha h0 hh0 h1 hh1 x1 hx1)
    _ (restartFourCriticalAlphaTightRateRatioAlpha1_raw
      q hq a ha h0 hh0 h1 hh1 x1 hx1)
    _ (restartFourCriticalAlphaQTightNormalValue0_raw q hq a ha x0 hx0)
    _ (restartFourCriticalAlphaTightNormalAlphaPartial0_raw q hq a ha x0 hx0)
    _ (restartFourCriticalAlphaTightPOffDiagonalAlpha_raw
      q hq a ha h0 hh0 h1 hh1 x0 hx0 x1 hx1)
    _ (restartFourCriticalAlphaTightQOffDiagonalAlpha_raw
      q hq a ha h0 hh0 h1 hh1 x0 hx0 x1 hx1)

end
end ProofProject
