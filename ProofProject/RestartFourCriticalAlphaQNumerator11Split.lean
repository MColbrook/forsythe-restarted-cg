module

public import ProofProject.RestartFourCriticalAlphaQNormalRatioProduct11

@[expose] public section


namespace ProofProject

noncomputable section

open Set

private theorem restartFourCriticalAlphaQNumeratorAdditiveCells11_raw :
    ∀ pTerm ∈ Icc (-1 : ℝ) (1 : ℝ),
    ∀ qTerm ∈ Icc (26 : ℝ) (27 : ℝ),
    ∀ vcTerm ∈ Icc (5 / 100000 : ℝ) (6 / 100000 : ℝ),
    ∀ normalRatioTerm ∈ Icc (241 / 100 : ℝ) (243 / 100 : ℝ),
    restartFourNumeratorQAdditiveCellsArithmetic
        pTerm qTerm vcTerm normalRatioTerm ∈
      Icc (225 / 10 : ℝ) (257 / 10 : ℝ) := by
  simp only [restartFourNumeratorQAdditiveCellsArithmetic]
  set_option leancert.trust "kernel" in checked_multivariate_mem

theorem restartFourCriticalAlphaQNumerator11_split_raw :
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
    ∀ x1 ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    restartFourNumeratorPlusFixedAlphaQDerivArithmetic
        q a h0 h1 x1 1 ∈ Icc (225 / 10 : ℝ) (257 / 10 : ℝ) := by
  intro q hq a ha h0 hh0 h1 hh1 x1 hx1
  rw [restartFourNumeratorPlusFixedAlphaQDeriv_eq_additiveCells]
  apply restartFourCriticalAlphaQNumeratorAdditiveCells11_raw
  · exact restartFourCriticalAlphaQPProduct11_raw q hq a ha h0 hh0 h1 hh1 x1 hx1
  · exact restartFourCriticalAlphaQQProduct11_raw q hq a ha h0 hh0 h1 hh1 x1 hx1
  · exact restartFourCriticalAlphaQVC11_raw x1 hx1
  · exact restartFourCriticalAlphaQNormalRatioProduct11_raw
      q hq a ha h0 hh0 h1 hh1 x1 hx1

end

end ProofProject
