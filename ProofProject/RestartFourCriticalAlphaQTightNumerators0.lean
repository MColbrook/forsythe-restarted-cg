module

public import ProofProject.RestartFourCriticalAlphaQTightPProductScalar10
public import ProofProject.RestartFourCriticalAlphaQTightQProductScalar10
public import ProofProject.RestartFourCriticalAlphaQTightNormalRatioProducts
public import ProofProject.RestartFourCriticalAlphaQVC11

@[expose] public section


namespace ProofProject
noncomputable section
open Set

theorem restartFourCriticalAlphaQTightPProduct00_raw
    q (hq : q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ))
    a (ha : a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper)
    h0 (hh0 : h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ))
    h1 (hh1 : h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ))
    x0 (hx0 : x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ)) :
    restartFourNumeratorPProductFixedAlphaQDerivArithmetic q a h0 h1 x0 0 ∈
      Icc (1252526 : ℝ) (1252527 : ℝ) := by
  rw [restartFourNumeratorPProductFixedAlphaQDeriv_eq_scalarCells]
  apply restartFourCriticalAlphaQTightPProductScalar00_raw q hq x0 hx0
  · exact restartFourCriticalAlphaQTightPBaseZValue0_raw q hq a ha h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQTightPBaseZSlope0_raw q hq a ha h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQTightPBaseXValue0_raw q hq a ha h0 hh0 h1 hh1 x0 hx0
  · exact restartFourCriticalAlphaQTightPBaseXSlope0_raw q hq a ha h0 hh0 h1 hh1 x0 hx0

theorem restartFourCriticalAlphaQTightPProduct10_raw
    q (hq : q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ))
    a (ha : a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper)
    h0 (hh0 : h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ))
    h1 (hh1 : h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ))
    x1 (hx1 : x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ)) :
    restartFourNumeratorPProductFixedAlphaQDerivArithmetic q a h0 h1 x1 0 ∈
      Icc (-1083 / 100000 : ℝ) (-1081 / 100000 : ℝ) := by
  rw [restartFourNumeratorPProductFixedAlphaQDeriv_eq_scalarCells]
  apply restartFourCriticalAlphaQTightPProductScalar10_raw q hq x1 hx1
  · exact restartFourCriticalAlphaQTightPBaseZValue0_raw q hq a ha h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQTightPBaseZSlope0_raw q hq a ha h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQTightPBaseXValue1_raw q hq a ha h0 hh0 h1 hh1 x1 hx1
  · exact restartFourCriticalAlphaQTightPBaseXSlope1_raw q hq a ha h0 hh0 h1 hh1 x1 hx1

theorem restartFourCriticalAlphaQTightQProduct00_raw
    q (hq : q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ))
    a (ha : a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper)
    h0 (hh0 : h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ))
    h1 (hh1 : h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ))
    x0 (hx0 : x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ)) :
    restartFourNumeratorQProductFixedAlphaQDerivArithmetic q a h0 h1 x0 0 ∈
      Icc (-531992 / 100 : ℝ) (-531990 / 100 : ℝ) := by
  rw [restartFourNumeratorQProductFixedAlphaQDeriv_eq_scalarCells]
  apply restartFourCriticalAlphaQTightQProductScalar00_raw q hq x0 hx0
  · exact restartFourCriticalAlphaQTightQBaseZValue0_raw q hq a ha h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQTightQBaseZSlope0_raw q hq a ha h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQTightQPxBxValue0_raw q hq a ha h0 hh0 h1 hh1 x0 hx0
  · exact restartFourCriticalAlphaQTightQPxBxSlope0_raw q hq a ha h0 hh0 h1 hh1 x0 hx0

theorem restartFourCriticalAlphaQTightQProduct10_raw
    q (hq : q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ))
    a (ha : a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper)
    h0 (hh0 : h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ))
    h1 (hh1 : h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ))
    x1 (hx1 : x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ)) :
    restartFourNumeratorQProductFixedAlphaQDerivArithmetic q a h0 h1 x1 0 ∈
      Icc (-49880 / 1000 : ℝ) (-49877 / 1000 : ℝ) := by
  rw [restartFourNumeratorQProductFixedAlphaQDeriv_eq_scalarCells]
  apply restartFourCriticalAlphaQTightQProductScalar10_raw q hq x1 hx1
  · exact restartFourCriticalAlphaQTightQBaseZValue0_raw q hq a ha h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQTightQBaseZSlope0_raw q hq a ha h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQTightQPxBxValue1_raw q hq a ha h0 hh0 h1 hh1 x1 hx1
  · exact restartFourCriticalAlphaQTightQPxBxSlope1_raw q hq a ha h0 hh0 h1 hh1 x1 hx1

private theorem restartFourCriticalAlphaQTightNumeratorAdditive00_raw :
    ∀ pTerm ∈ Icc (1252526 : ℝ) (1252527 : ℝ),
    ∀ qTerm ∈ Icc (-531992 / 100 : ℝ) (-531990 / 100 : ℝ),
    ∀ vcTerm ∈ Icc (-8622 / 1000 : ℝ) (-8621 / 1000 : ℝ),
    ∀ normalRatioTerm ∈ Icc (704 / 100 : ℝ) (706 / 100 : ℝ),
    restartFourNumeratorQAdditiveCellsArithmetic pTerm qTerm vcTerm normalRatioTerm ∈
      Icc (1247207 : ℝ) (1247209 : ℝ) := by
  simp only [restartFourNumeratorQAdditiveCellsArithmetic]
  set_option leancert.trust "kernel" in checked_multivariate_mem

private theorem restartFourCriticalAlphaQTightNumeratorAdditive10_raw :
    ∀ pTerm ∈ Icc (-1083 / 100000 : ℝ) (-1081 / 100000 : ℝ),
    ∀ qTerm ∈ Icc (-49880 / 1000 : ℝ) (-49877 / 1000 : ℝ),
    ∀ vcTerm ∈ Icc (5 / 100000 : ℝ) (6 / 100000 : ℝ),
    ∀ normalRatioTerm ∈ Icc (-596 / 10000 : ℝ) (-595 / 10000 : ℝ),
    restartFourNumeratorQAdditiveCellsArithmetic pTerm qTerm vcTerm normalRatioTerm ∈
      Icc (-49832 / 1000 : ℝ) (-49828 / 1000 : ℝ) := by
  simp only [restartFourNumeratorQAdditiveCellsArithmetic]
  set_option leancert.trust "kernel" in checked_multivariate_mem

theorem restartFourCriticalAlphaQTightNumerator00_raw
    q (hq : q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ))
    a (ha : a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper)
    h0 (hh0 : h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ))
    h1 (hh1 : h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ))
    x0 (hx0 : x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ)) :
    restartFourNumeratorPlusFixedAlphaQDerivArithmetic q a h0 h1 x0 0 ∈
      Icc (1247207 : ℝ) (1247209 : ℝ) := by
  rw [restartFourNumeratorPlusFixedAlphaQDeriv_eq_additiveCells]
  exact restartFourCriticalAlphaQTightNumeratorAdditive00_raw _
    (restartFourCriticalAlphaQTightPProduct00_raw q hq a ha h0 hh0 h1 hh1 x0 hx0) _
    (restartFourCriticalAlphaQTightQProduct00_raw q hq a ha h0 hh0 h1 hh1 x0 hx0) _
    (restartFourCriticalAlphaQVC01_raw x0 hx0) _
    (restartFourCriticalAlphaQTightNormalRatioProduct00_raw q hq a ha h0 hh0 h1 hh1 x0 hx0)

theorem restartFourCriticalAlphaQTightNumerator10_raw
    q (hq : q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ))
    a (ha : a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper)
    h0 (hh0 : h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ))
    h1 (hh1 : h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ))
    x1 (hx1 : x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ)) :
    restartFourNumeratorPlusFixedAlphaQDerivArithmetic q a h0 h1 x1 0 ∈
      Icc (-49832 / 1000 : ℝ) (-49828 / 1000 : ℝ) := by
  rw [restartFourNumeratorPlusFixedAlphaQDeriv_eq_additiveCells]
  exact restartFourCriticalAlphaQTightNumeratorAdditive10_raw _
    (restartFourCriticalAlphaQTightPProduct10_raw q hq a ha h0 hh0 h1 hh1 x1 hx1) _
    (restartFourCriticalAlphaQTightQProduct10_raw q hq a ha h0 hh0 h1 hh1 x1 hx1) _
    (restartFourCriticalAlphaQVC11_raw x1 hx1) _
    (restartFourCriticalAlphaQTightNormalRatioProduct10_raw q hq a ha h0 hh0 h1 hh1 x1 hx1)

end
end ProofProject
