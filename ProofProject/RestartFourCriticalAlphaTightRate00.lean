module

public import ProofProject.RestartFourCriticalAlphaTightRateCellTactic

@[expose] public section


namespace ProofProject
noncomputable section
open Set

private theorem restartFourCriticalAlphaTightRate00_fromScalarCells_raw :
    ∀ px ∈ Icc (-51.139708 : ℝ) (-51.139707 : ℝ),
    ∀ rq ∈ Icc (-7.352885 : ℝ) (-7.352883 : ℝ),
    ∀ drq ∈ Icc (12.034217 : ℝ) (12.034219 : ℝ),
    ∀ normal ∈ Icc (-66465721 / 100000 : ℝ) (-66465720 / 100000 : ℝ),
    ∀ dnormal ∈ Icc (55993575 / 100000 : ℝ) (55993576 / 100000 : ℝ),
    ∀ dkp ∈ Icc (3447.3889 : ℝ) (3447.3891 : ℝ),
    ∀ dkq ∈ Icc (-0.761007 : ℝ) (-0.7610064 : ℝ),
    restartFourTangentRateDiagonalAlphaScalarCellsArithmetic
        px rq drq normal dnormal dkp dkq ∈
      Icc (-54080.8 : ℝ) (-54080.4 : ℝ) := by
  restart_four_alpha_rate_scalar_certificate

theorem restartFourCriticalAlphaTightRate00_raw
    {q a h0 h1 x0 : ℝ}
    (hq : q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ))
    (ha : a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper)
    (hh0 : h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ))
    (hh1 : h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ))
    (hx0 : x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ)) :
    restartFourTangentRateDiagonalAlphaFromKernelCellsArithmetic q a h0 h1 x0
        (restartFourPReducedKernelDiagonalSyntheticAlphaDerivArithmetic
          q a h0 h1 x0)
        (restartFourQReducedKernelDiagonalSyntheticAlphaDerivArithmetic
          q a h0 h1 x0) ∈
      Icc (-54080.8 : ℝ) (-54080.4 : ℝ) := by
  rw [restartFourTangentRateDiagonalAlphaFromKernelCells_eq_scalarCells]
  exact restartFourCriticalAlphaTightRate00_fromScalarCells_raw
    _ (restartFourCriticalAlphaTightRatePValue0_raw x0 hx0)
    _ (restartFourCriticalAlphaTightRateRatio0_raw
      q hq a ha h0 hh0 h1 hh1 x0 hx0)
    _ (restartFourCriticalAlphaTightRateRatioAlpha0_raw
      q hq a ha h0 hh0 h1 hh1 x0 hx0)
    _ (restartFourCriticalAlphaQTightNormalValue0_raw q hq a ha x0 hx0)
    _ (restartFourCriticalAlphaTightNormalAlphaPartial0_raw q hq a ha x0 hx0)
    _ (restartFourCriticalAlphaTightPDiagonalAlpha0_raw
      q hq a ha h0 hh0 h1 hh1 x0 hx0)
    _ (restartFourCriticalAlphaTightQDiagonalAlpha0_raw
      q hq a ha h0 hh0 h1 hh1 x0 hx0)

end
end ProofProject
