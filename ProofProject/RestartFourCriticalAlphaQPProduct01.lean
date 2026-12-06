module

public import ProofProject.RestartFourCriticalAlphaQPProductScalar01

@[expose] public section


namespace ProofProject

noncomputable section

open Set

theorem restartFourCriticalAlphaQPProduct01_raw :
    ∀ q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ),
    ∀ h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x0 ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    restartFourNumeratorPProductFixedAlphaQDerivArithmetic
        q a h0 h1 x0 1 ∈ Icc (-1797563 : ℝ) (-1797528 : ℝ) := by
  intro q hq a ha h0 hh0 h1 hh1 x0 hx0
  rw [restartFourNumeratorPProductFixedAlphaQDeriv_eq_scalarCells]
  apply restartFourCriticalAlphaQPProductScalar01_raw q hq x0 hx0
  · exact restartFourCriticalAlphaQPBaseZValue01_raw q hq a ha h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQPBaseZSlope01_raw q hq a ha h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQPBaseXValue01_raw q hq a ha h0 hh0 h1 hh1 x0 hx0
  · exact restartFourCriticalAlphaQPBaseXSlope01_raw q hq a ha h0 hh0 h1 hh1 x0 hx0

end

end ProofProject
