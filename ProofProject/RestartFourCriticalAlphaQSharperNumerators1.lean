module

public import ProofProject.RestartFourCriticalAlphaQSharperQBaseZ0
public import ProofProject.RestartFourCriticalAlphaQSharperQBaseZ1
public import ProofProject.RestartFourCriticalAlphaQSharperQBaseX1
public import ProofProject.RestartFourCriticalAlphaQSharperPBaseZ1
public import ProofProject.RestartFourCriticalAlphaQSharperPBaseX1
public import ProofProject.RestartFourCriticalAlphaQTightNumerators0
public import ProofProject.RestartFourCriticalAlphaQTightNormalRatioProducts
public import ProofProject.RestartFourCriticalAlphaQQProductScalar01
public import ProofProject.RestartFourCriticalAlphaQPProductScalar01

@[expose] public section


namespace ProofProject
noncomputable section
open Set

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
private theorem restartFourCriticalAlphaQSharperQProductScalar10_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    ∀ bz ∈ Icc (103.522478 : ℝ) (103.522479 : ℝ),
    ∀ bzq ∈ Icc (-23.326216 : ℝ) (-23.326214 : ℝ),
    ∀ pxBx ∈ Icc (1.2088974 : ℝ) (1.2088976 : ℝ),
    ∀ pxBxq ∈ Icc (0.5593335 : ℝ) (0.5593338 : ℝ),
    restartFourQProductQScalarCellsArithmetic
        (restartFourPArithmeticValue 0)
        x1 (restartFourPlusRootQDerivArithmetic x1) 0
        (restartFourQArithmeticValue q 0)
        (restartFourQEndpointFixedAlphaQDerivArithmetic q 0)
        bz bzq pxBx pxBxq ∈ Icc (-49.87842 : ℝ) (-49.87835 : ℝ) := by
  restart_four_qpartial_q_product_scalar_certificate

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
private theorem restartFourCriticalAlphaQSharperQProductScalar11_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    ∀ bz ∈ Icc (-19.484580 : ℝ) (-19.484579 : ℝ),
    ∀ bzq ∈ Icc (11.709618 : ℝ) (11.709620 : ℝ),
    ∀ pxBx ∈ Icc (1.2088974 : ℝ) (1.2088976 : ℝ),
    ∀ pxBxq ∈ Icc (0.5593335 : ℝ) (0.5593338 : ℝ),
    restartFourQProductQScalarCellsArithmetic
        (restartFourPArithmeticValue 1)
        x1 (restartFourPlusRootQDerivArithmetic x1) 1
        (restartFourQArithmeticValue q 1)
        (restartFourQEndpointFixedAlphaQDerivArithmetic q 1)
        bz bzq pxBx pxBxq ∈ Icc (26.46496 : ℝ) (26.46505 : ℝ) := by
  restart_four_qpartial_q_product_scalar_certificate

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
private theorem restartFourCriticalAlphaQSharperPProductScalar11_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    ∀ bz ∈ Icc (-183.8717957 : ℝ) (-183.8717954 : ℝ),
    ∀ bzq ∈ Icc (-0.0767356 : ℝ) (-0.0767353 : ℝ),
    ∀ bx ∈ Icc (0.35191440 : ℝ) (0.35191443 : ℝ),
    ∀ bxq ∈ Icc (0.08733885 : ℝ) (0.08733893 : ℝ),
    restartFourPProductQScalarCellsArithmetic
        x1 (restartFourPlusRootQDerivArithmetic x1)
        (restartFourPArithmeticValue x1)
        (restartFourPValueFixedAlphaQDerivArithmetic x1)
        (restartFourPArithmeticValue 1)
        (restartFourQArithmeticValue q 1)
        (restartFourQEndpointFixedAlphaQDerivArithmetic q 1)
        bz bzq bx bxq 1 ∈ Icc (-0.0641047 : ℝ) (-0.0641045 : ℝ) := by
  restart_four_qpartial_p_product_scalar_certificate

theorem restartFourCriticalAlphaQSharperQProduct10_raw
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
      Icc (-49.87842 : ℝ) (-49.87835 : ℝ) := by
  rw [restartFourNumeratorQProductFixedAlphaQDeriv_eq_scalarCells]
  exact restartFourCriticalAlphaQSharperQProductScalar10_raw q hq x1 hx1
    _ (restartFourCriticalAlphaQSharperQBaseZValue0_raw q hq a ha h0 hh0 h1 hh1)
    _ (restartFourCriticalAlphaQSharperQBaseZSlope0_raw q hq a ha h0 hh0 h1 hh1)
    _ (restartFourCriticalAlphaQSharperQPxBxValue1_raw q hq a ha h0 hh0 h1 hh1 x1 hx1)
    _ (restartFourCriticalAlphaQSharperQPxBxSlope1_raw q hq a ha h0 hh0 h1 hh1 x1 hx1)

theorem restartFourCriticalAlphaQSharperQProduct11_raw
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
    restartFourNumeratorQProductFixedAlphaQDerivArithmetic q a h0 h1 x1 1 ∈
      Icc (26.46496 : ℝ) (26.46505 : ℝ) := by
  rw [restartFourNumeratorQProductFixedAlphaQDeriv_eq_scalarCells]
  exact restartFourCriticalAlphaQSharperQProductScalar11_raw q hq x1 hx1
    _ (restartFourCriticalAlphaQSharperQBaseZValue1_raw q hq a ha h0 hh0 h1 hh1)
    _ (restartFourCriticalAlphaQSharperQBaseZSlope1_raw q hq a ha h0 hh0 h1 hh1)
    _ (restartFourCriticalAlphaQSharperQPxBxValue1_raw q hq a ha h0 hh0 h1 hh1 x1 hx1)
    _ (restartFourCriticalAlphaQSharperQPxBxSlope1_raw q hq a ha h0 hh0 h1 hh1 x1 hx1)

theorem restartFourCriticalAlphaQSharperPProduct11_raw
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
    restartFourNumeratorPProductFixedAlphaQDerivArithmetic q a h0 h1 x1 1 ∈
      Icc (-0.0641047 : ℝ) (-0.0641045 : ℝ) := by
  rw [restartFourNumeratorPProductFixedAlphaQDeriv_eq_scalarCells]
  exact restartFourCriticalAlphaQSharperPProductScalar11_raw q hq x1 hx1
    _ (restartFourCriticalAlphaQSharperPBaseZValue1_raw q hq a ha h0 hh0 h1 hh1)
    _ (restartFourCriticalAlphaQSharperPBaseZSlope1_raw q hq a ha h0 hh0 h1 hh1)
    _ (restartFourCriticalAlphaQSharperPBaseXValue1_raw q hq a ha h0 hh0 h1 hh1 x1 hx1)
    _ (restartFourCriticalAlphaQSharperPBaseXSlope1_raw q hq a ha h0 hh0 h1 hh1 x1 hx1)

private theorem restartFourCriticalAlphaQSharperNormalRatioScalar10_raw :
    ∀ normal ∈ Icc (770325 / 10000000 : ℝ) (770326 / 10000000 : ℝ),
    ∀ normalq ∈ Icc (358725 / 10000000 : ℝ) (358726 / 10000000 : ℝ),
    ∀ ratio ∈ Icc (-163624 / 100000 : ℝ) (-163623 / 100000 : ℝ),
    ∀ ratioq ∈ Icc (-11058 / 1000000 : ℝ) (-11056 / 1000000 : ℝ),
    restartFourNormalRatioProductQScalarCellsArithmetic normal normalq ratio ratioq ∈
      Icc (-0.059549 : ℝ) (-0.059547 : ℝ) := by
  simp only [restartFourNormalRatioProductQScalarCellsArithmetic,
    RestartFourScalarJet.mul]
  set_option leancert.trust "kernel" in checked_multivariate_mem

private theorem restartFourCriticalAlphaQSharperNormalRatioScalar11_raw :
    ∀ normal ∈ Icc (770325 / 10000000 : ℝ) (770326 / 10000000 : ℝ),
    ∀ normalq ∈ Icc (358725 / 10000000 : ℝ) (358726 / 10000000 : ℝ),
    ∀ ratio ∈ Icc (6746865 / 100000 : ℝ) (6746866 / 100000 : ℝ),
    ∀ ratioq ∈ Icc (-5876 / 1000000 : ℝ) (-5875 / 1000000 : ℝ),
    restartFourNormalRatioProductQScalarCellsArithmetic normal normalq ratio ratioq ∈
      Icc (2.41980 : ℝ) (2.41984 : ℝ) := by
  simp only [restartFourNormalRatioProductQScalarCellsArithmetic,
    RestartFourScalarJet.mul]
  set_option leancert.trust "kernel" in checked_multivariate_mem

theorem restartFourCriticalAlphaQSharperNormalRatioProduct10_raw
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
    restartFourNumeratorNormalRatioProductFixedAlphaQDerivArithmetic
      q a h0 h1 x1 0 ∈ Icc (-0.059549 : ℝ) (-0.059547 : ℝ) := by
  rw [restartFourNumeratorNormalRatioProductFixedAlphaQDeriv_eq_scalarCells]
  exact restartFourCriticalAlphaQSharperNormalRatioScalar10_raw _
    (restartFourCriticalAlphaQTightNormalValue1_raw q hq a ha x1 hx1) _
    (restartFourCriticalAlphaQTightNormalQSlope1_raw q hq a ha x1 hx1) _
    (restartFourCriticalAlphaQTightRatioValue0_raw q hq a ha h0 hh0 h1 hh1) _
    (restartFourCriticalAlphaQTightRatioSlope0_raw q hq a ha h0 hh0 h1 hh1)

theorem restartFourCriticalAlphaQSharperNormalRatioProduct11_raw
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
    restartFourNumeratorNormalRatioProductFixedAlphaQDerivArithmetic
      q a h0 h1 x1 1 ∈ Icc (2.41980 : ℝ) (2.41984 : ℝ) := by
  rw [restartFourNumeratorNormalRatioProductFixedAlphaQDeriv_eq_scalarCells]
  exact restartFourCriticalAlphaQSharperNormalRatioScalar11_raw _
    (restartFourCriticalAlphaQTightNormalValue1_raw q hq a ha x1 hx1) _
    (restartFourCriticalAlphaQTightNormalQSlope1_raw q hq a ha x1 hx1) _
    (restartFourCriticalAlphaQTightRatioValue1_raw q hq a ha h0 hh0 h1 hh1) _
    (restartFourCriticalAlphaQTightRatioSlope1_raw q hq a ha h0 hh0 h1 hh1)

private theorem restartFourCriticalAlphaQSharperNumeratorAdditive10_raw :
    ∀ pTerm ∈ Icc (-1083 / 100000 : ℝ) (-1081 / 100000 : ℝ),
    ∀ qTerm ∈ Icc (-49.87842 : ℝ) (-49.87835 : ℝ),
    ∀ vcTerm ∈ Icc (5 / 100000 : ℝ) (6 / 100000 : ℝ),
    ∀ normalRatioTerm ∈ Icc (-0.059549 : ℝ) (-0.059547 : ℝ),
    restartFourNumeratorQAdditiveCellsArithmetic pTerm qTerm vcTerm normalRatioTerm ∈
      Icc (-49.82977 : ℝ) (-49.82965 : ℝ) := by
  simp only [restartFourNumeratorQAdditiveCellsArithmetic]
  set_option leancert.trust "kernel" in checked_multivariate_mem

private theorem restartFourCriticalAlphaQSharperNumeratorAdditive11_raw :
    ∀ pTerm ∈ Icc (-0.0641047 : ℝ) (-0.0641045 : ℝ),
    ∀ qTerm ∈ Icc (26.46496 : ℝ) (26.46505 : ℝ),
    ∀ vcTerm ∈ Icc (5 / 100000 : ℝ) (6 / 100000 : ℝ),
    ∀ normalRatioTerm ∈ Icc (2.41980 : ℝ) (2.41984 : ℝ),
    restartFourNumeratorQAdditiveCellsArithmetic pTerm qTerm vcTerm normalRatioTerm ∈
      Icc (23.98095 : ℝ) (23.98110 : ℝ) := by
  simp only [restartFourNumeratorQAdditiveCellsArithmetic]
  set_option leancert.trust "kernel" in checked_multivariate_mem

theorem restartFourCriticalAlphaQSharperNumerator10_raw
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
      Icc (-49.82977 : ℝ) (-49.82965 : ℝ) := by
  rw [restartFourNumeratorPlusFixedAlphaQDeriv_eq_additiveCells]
  exact restartFourCriticalAlphaQSharperNumeratorAdditive10_raw _
    (restartFourCriticalAlphaQTightPProduct10_raw q hq a ha h0 hh0 h1 hh1 x1 hx1) _
    (restartFourCriticalAlphaQSharperQProduct10_raw q hq a ha h0 hh0 h1 hh1 x1 hx1) _
    (restartFourCriticalAlphaQVC11_raw x1 hx1) _
    (restartFourCriticalAlphaQSharperNormalRatioProduct10_raw
      q hq a ha h0 hh0 h1 hh1 x1 hx1)

theorem restartFourCriticalAlphaQSharperNumerator11_raw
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
    restartFourNumeratorPlusFixedAlphaQDerivArithmetic q a h0 h1 x1 1 ∈
      Icc (23.98095 : ℝ) (23.98110 : ℝ) := by
  rw [restartFourNumeratorPlusFixedAlphaQDeriv_eq_additiveCells]
  exact restartFourCriticalAlphaQSharperNumeratorAdditive11_raw _
    (restartFourCriticalAlphaQSharperPProduct11_raw q hq a ha h0 hh0 h1 hh1 x1 hx1) _
    (restartFourCriticalAlphaQSharperQProduct11_raw q hq a ha h0 hh0 h1 hh1 x1 hx1) _
    (restartFourCriticalAlphaQVC11_raw x1 hx1) _
    (restartFourCriticalAlphaQSharperNormalRatioProduct11_raw
      q hq a ha h0 hh0 h1 hh1 x1 hx1)

end
end ProofProject
