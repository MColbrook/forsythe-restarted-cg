module

public import ProofProject.RestartFourCriticalAlphaQQProductScalar01

@[expose] public section


namespace ProofProject

noncomputable section

open Set

theorem restartFourCriticalAlphaQQProduct01_raw :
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
    restartFourNumeratorQProductFixedAlphaQDerivArithmetic
        q a h0 h1 x0 1 ∈ Icc (2568 : ℝ) (2569 : ℝ) := by
  intro q hq a ha h0 hh0 h1 hh1 x0 hx0
  rw [restartFourNumeratorQProductFixedAlphaQDeriv_eq_scalarCells]
  apply restartFourCriticalAlphaQQProductScalar01_raw q hq x0 hx0
  · exact restartFourCriticalAlphaQQBaseZValue01_raw q hq a ha h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQQBaseZSlope01_raw q hq a ha h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQQPxBxValue01_raw q hq a ha h0 hh0 h1 hh1 x0 hx0
  · exact restartFourCriticalAlphaQQPxBxSlope01_raw q hq a ha h0 hh0 h1 hh1 x0 hx0

end

end ProofProject
