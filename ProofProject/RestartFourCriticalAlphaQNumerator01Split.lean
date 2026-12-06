module

public import ProofProject.RestartFourCriticalAlphaQNormalRatioProduct01

@[expose] public section


namespace ProofProject

noncomputable section

open Set

private theorem restartFourCriticalAlphaQNumeratorAdditiveCells01_raw :
    ∀ pTerm ∈ Icc (-1797563 : ℝ) (-1797528 : ℝ),
    ∀ qTerm ∈ Icc (2568 : ℝ) (2569 : ℝ),
    ∀ vcTerm ∈ Icc (-8622 / 1000 : ℝ) (-8621 / 1000 : ℝ),
    ∀ normalRatioTerm ∈ Icc (162 / 10 : ℝ) (165 / 10 : ℝ),
    restartFourNumeratorQAdditiveCellsArithmetic
        pTerm qTerm vcTerm normalRatioTerm ∈
      Icc (-1795004 : ℝ) (-1794965 : ℝ) := by
  simp only [restartFourNumeratorQAdditiveCellsArithmetic]
  set_option leancert.trust "kernel" in checked_multivariate_mem

theorem restartFourCriticalAlphaQNumerator01_split_raw :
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
    restartFourNumeratorPlusFixedAlphaQDerivArithmetic
        q a h0 h1 x0 1 ∈ Icc (-1795004 : ℝ) (-1794965 : ℝ) := by
  intro q hq a ha h0 hh0 h1 hh1 x0 hx0
  rw [restartFourNumeratorPlusFixedAlphaQDeriv_eq_additiveCells]
  apply restartFourCriticalAlphaQNumeratorAdditiveCells01_raw
  · exact restartFourCriticalAlphaQPProduct01_raw q hq a ha h0 hh0 h1 hh1 x0 hx0
  · exact restartFourCriticalAlphaQQProduct01_raw q hq a ha h0 hh0 h1 hh1 x0 hx0
  · exact restartFourCriticalAlphaQVC01_raw x0 hx0
  · exact restartFourCriticalAlphaQNormalRatioProduct01_raw
      q hq a ha h0 hh0 h1 hh1 x0 hx0

end

end ProofProject
