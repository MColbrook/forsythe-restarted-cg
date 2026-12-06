module

public import ProofProject.RestartFourCriticalAlphaQTightPProductScalar11
public import ProofProject.RestartFourCriticalAlphaQTightQProductScalar11
public import ProofProject.RestartFourCriticalAlphaQTightNormalRatioProducts

@[expose] public section


namespace ProofProject
noncomputable section
open Set

private lemma restartFourCriticalAlphaTransport_mem_broad
    {a : ℝ}
    (ha : a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper) :
    a ∈ Icc (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ) := by
  rcases ha with ⟨ha0, ha1⟩
  constructor
  · dsimp [restartFourCriticalAlphaTransportLower] at ha0
    norm_num at ha0 ⊢
    linarith
  · dsimp [restartFourCriticalAlphaTransportUpper] at ha1
    norm_num at ha1 ⊢
    linarith

theorem restartFourCriticalAlphaQTightPProduct01_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper,
    ∀ h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    restartFourNumeratorPProductFixedAlphaQDerivArithmetic
      q a h0 h1 x0 1 ∈ Icc (-17975492 / 10 : ℝ) (-17975489 / 10 : ℝ) := by
  intro q hq a ha h0 hh0 h1 hh1 x0 hx0
  rw [restartFourNumeratorPProductFixedAlphaQDeriv_eq_scalarCells]
  apply restartFourCriticalAlphaQTightPProductScalar01_raw q hq x0 hx0
  · exact restartFourCriticalAlphaQTightPBaseZValue1_raw q hq a ha h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQTightPBaseZSlope1_raw q hq a ha h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQTightPBaseXValue0_raw q hq a ha h0 hh0 h1 hh1 x0 hx0
  · exact restartFourCriticalAlphaQTightPBaseXSlope0_raw q hq a ha h0 hh0 h1 hh1 x0 hx0

theorem restartFourCriticalAlphaQTightPProduct11_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper,
    ∀ h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    restartFourNumeratorPProductFixedAlphaQDerivArithmetic
      q a h0 h1 x1 1 ∈ Icc (-642 / 10000 : ℝ) (-640 / 10000 : ℝ) := by
  intro q hq a ha h0 hh0 h1 hh1 x1 hx1
  rw [restartFourNumeratorPProductFixedAlphaQDeriv_eq_scalarCells]
  apply restartFourCriticalAlphaQTightPProductScalar11_raw q hq x1 hx1
  · exact restartFourCriticalAlphaQTightPBaseZValue1_raw q hq a ha h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQTightPBaseZSlope1_raw q hq a ha h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQTightPBaseXValue1_raw q hq a ha h0 hh0 h1 hh1 x1 hx1
  · exact restartFourCriticalAlphaQTightPBaseXSlope1_raw q hq a ha h0 hh0 h1 hh1 x1 hx1

theorem restartFourCriticalAlphaQTightQProduct01_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper,
    ∀ h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    restartFourNumeratorQProductFixedAlphaQDerivArithmetic
      q a h0 h1 x0 1 ∈ Icc (2568294 / 1000 : ℝ) (2568296 / 1000 : ℝ) := by
  intro q hq a ha h0 hh0 h1 hh1 x0 hx0
  rw [restartFourNumeratorQProductFixedAlphaQDeriv_eq_scalarCells]
  apply restartFourCriticalAlphaQTightQProductScalar01_raw q hq x0 hx0
  · exact restartFourCriticalAlphaQTightQBaseZValue1_raw q hq a ha h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQTightQBaseZSlope1_raw q hq a ha h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQTightQPxBxValue0_raw q hq a ha h0 hh0 h1 hh1 x0 hx0
  · exact restartFourCriticalAlphaQTightQPxBxSlope0_raw q hq a ha h0 hh0 h1 hh1 x0 hx0

theorem restartFourCriticalAlphaQTightQProduct11_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper,
    ∀ h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    restartFourNumeratorQProductFixedAlphaQDerivArithmetic
      q a h0 h1 x1 1 ∈ Icc (26464 / 1000 : ℝ) (26466 / 1000 : ℝ) := by
  intro q hq a ha h0 hh0 h1 hh1 x1 hx1
  rw [restartFourNumeratorQProductFixedAlphaQDeriv_eq_scalarCells]
  apply restartFourCriticalAlphaQTightQProductScalar11_raw q hq x1 hx1
  · exact restartFourCriticalAlphaQTightQBaseZValue1_raw q hq a ha h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQTightQBaseZSlope1_raw q hq a ha h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQTightQPxBxValue1_raw q hq a ha h0 hh0 h1 hh1 x1 hx1
  · exact restartFourCriticalAlphaQTightQPxBxSlope1_raw q hq a ha h0 hh0 h1 hh1 x1 hx1

private theorem restartFourCriticalAlphaQTightNumeratorAdditive01_raw :
    ∀ pTerm ∈ Icc (-17975492 / 10 : ℝ) (-17975489 / 10 : ℝ),
    ∀ qTerm ∈ Icc (2568294 / 1000 : ℝ) (2568296 / 1000 : ℝ),
    ∀ vcTerm ∈ Icc (-8622 / 1000 : ℝ) (-8621 / 1000 : ℝ),
    ∀ normalRatioTerm ∈ Icc (1634 / 100 : ℝ) (1636 / 100 : ℝ),
    restartFourNumeratorQAdditiveCellsArithmetic pTerm qTerm vcTerm normalRatioTerm ∈
      Icc (-17949887 / 10 : ℝ) (-17949883 / 10 : ℝ) := by
  simp only [restartFourNumeratorQAdditiveCellsArithmetic]
  set_option leancert.trust "kernel" in checked_multivariate_mem

private theorem restartFourCriticalAlphaQTightNumeratorAdditive11_raw :
    ∀ pTerm ∈ Icc (-642 / 10000 : ℝ) (-640 / 10000 : ℝ),
    ∀ qTerm ∈ Icc (26464 / 1000 : ℝ) (26466 / 1000 : ℝ),
    ∀ vcTerm ∈ Icc (5 / 100000 : ℝ) (6 / 100000 : ℝ),
    ∀ normalRatioTerm ∈ Icc (2419 / 1000 : ℝ) (2421 / 1000 : ℝ),
    restartFourNumeratorQAdditiveCellsArithmetic pTerm qTerm vcTerm normalRatioTerm ∈
      Icc (23978 / 1000 : ℝ) (23984 / 1000 : ℝ) := by
  simp only [restartFourNumeratorQAdditiveCellsArithmetic]
  set_option leancert.trust "kernel" in checked_multivariate_mem

theorem restartFourCriticalAlphaQTightNumerator01_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper,
    ∀ h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    restartFourNumeratorPlusFixedAlphaQDerivArithmetic q a h0 h1 x0 1 ∈
      Icc (-17949887 / 10 : ℝ) (-17949883 / 10 : ℝ) := by
  intro q hq a ha h0 hh0 h1 hh1 x0 hx0
  rw [restartFourNumeratorPlusFixedAlphaQDeriv_eq_additiveCells]
  apply restartFourCriticalAlphaQTightNumeratorAdditive01_raw
  · exact restartFourCriticalAlphaQTightPProduct01_raw q hq a ha h0 hh0 h1 hh1 x0 hx0
  · exact restartFourCriticalAlphaQTightQProduct01_raw q hq a ha h0 hh0 h1 hh1 x0 hx0
  · exact restartFourCriticalAlphaQVC01_raw x0 hx0
  · exact restartFourCriticalAlphaQTightNormalRatioProduct01_raw
      q hq a ha h0 hh0 h1 hh1 x0 hx0

theorem restartFourCriticalAlphaQTightNumerator11_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper,
    ∀ h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    restartFourNumeratorPlusFixedAlphaQDerivArithmetic q a h0 h1 x1 1 ∈
      Icc (23978 / 1000 : ℝ) (23984 / 1000 : ℝ) := by
  intro q hq a ha h0 hh0 h1 hh1 x1 hx1
  rw [restartFourNumeratorPlusFixedAlphaQDeriv_eq_additiveCells]
  apply restartFourCriticalAlphaQTightNumeratorAdditive11_raw
  · exact restartFourCriticalAlphaQTightPProduct11_raw q hq a ha h0 hh0 h1 hh1 x1 hx1
  · exact restartFourCriticalAlphaQTightQProduct11_raw q hq a ha h0 hh0 h1 hh1 x1 hx1
  · exact restartFourCriticalAlphaQVC11_raw x1 hx1
  · exact restartFourCriticalAlphaQTightNormalRatioProduct11_raw
      q hq a ha h0 hh0 h1 hh1 x1 hx1

end
end ProofProject
