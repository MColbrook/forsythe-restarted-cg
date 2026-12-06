module

public import ProofProject.RestartFourCriticalAlphaTightRateCellTactic

@[expose] public section


namespace ProofProject
noncomputable section
open Set

private theorem restartFourCriticalAlphaTightRate11_fromScalarCells_raw :
    ∀ px ∈ Icc (0.0052992849 : ℝ) (0.0052992850 : ℝ),
    ∀ rq ∈ Icc (10.245174 : ℝ) (10.245177 : ℝ),
    ∀ drq ∈ Icc (-7.387356 : ℝ) (-7.387353 : ℝ),
    ∀ normal ∈ Icc (770325 / 10000000 : ℝ) (770326 / 10000000 : ℝ),
    ∀ dnormal ∈ Icc (1982059 / 10000000 : ℝ) (1982060 / 10000000 : ℝ),
    ∀ dkp ∈ Icc (1.0515973 : ℝ) (1.0515979 : ℝ),
    ∀ dkq ∈ Icc (-1591.0061 : ℝ) (-1591.0058 : ℝ),
    restartFourTangentRateDiagonalAlphaScalarCellsArithmetic
        px rq drq normal dnormal dkp dkq ∈
      Icc (2.04988 : ℝ) (2.04992 : ℝ) := by
  restart_four_alpha_rate_scalar_certificate

theorem restartFourCriticalAlphaTightRate11_raw
    {q a h0 h1 x1 : ℝ}
    (hq : q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ))
    (ha : a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper)
    (hh0 : h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ))
    (hh1 : h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ))
    (hx1 : x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ)) :
    restartFourTangentRateDiagonalAlphaFromKernelCellsArithmetic q a h0 h1 x1
        (restartFourPReducedKernelDiagonalSyntheticAlphaDerivArithmetic
          q a h0 h1 x1)
        (restartFourQReducedKernelDiagonalSyntheticAlphaDerivArithmetic
          q a h0 h1 x1) ∈
      Icc (2.04988 : ℝ) (2.04992 : ℝ) := by
  rw [restartFourTangentRateDiagonalAlphaFromKernelCells_eq_scalarCells]
  exact restartFourCriticalAlphaTightRate11_fromScalarCells_raw
    _ (restartFourCriticalAlphaTightRatePValue1_raw x1 hx1)
    _ (restartFourCriticalAlphaTightRateRatio1_raw
      q hq a ha h0 hh0 h1 hh1 x1 hx1)
    _ (restartFourCriticalAlphaTightRateRatioAlpha1_raw
      q hq a ha h0 hh0 h1 hh1 x1 hx1)
    _ (restartFourCriticalAlphaQTightNormalValue1_raw q hq a ha x1 hx1)
    _ (restartFourCriticalAlphaTightNormalAlphaPartial1_raw q hq a ha x1 hx1)
    _ (restartFourCriticalAlphaTightPDiagonalAlpha1_raw
      q hq a ha h0 hh0 h1 hh1 x1 hx1)
    _ (restartFourCriticalAlphaTightQDiagonalAlpha1_raw
      q hq a ha h0 hh0 h1 hh1 x1 hx1)

end
end ProofProject
