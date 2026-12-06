module

public import ProofProject.RestartFourCriticalAlphaQTightNormalQSlopes
public import ProofProject.RestartFourCriticalAlphaQTightRatioSlopes
public import ProofProject.RestartFourCriticalAlphaQNormalRatioProduct11

@[expose] public section


namespace ProofProject
noncomputable section
open Set

private theorem restartFourCriticalAlphaQTightNormalRatioScalar01_raw :
    ∀ normal ∈ Icc (-66465721 / 100000 : ℝ) (-66465720 / 100000 : ℝ),
    ∀ normalq ∈ Icc (1844382 / 10000000 : ℝ) (1844384 / 10000000 : ℝ),
    ∀ ratio ∈ Icc (6746865 / 100000 : ℝ) (6746866 / 100000 : ℝ),
    ∀ ratioq ∈ Icc (-5876 / 1000000 : ℝ) (-5875 / 1000000 : ℝ),
    restartFourNormalRatioProductQScalarCellsArithmetic normal normalq ratio ratioq ∈
      Icc (1634 / 100 : ℝ) (1636 / 100 : ℝ) := by
  simp only [restartFourNormalRatioProductQScalarCellsArithmetic,
    RestartFourScalarJet.mul]
  set_option leancert.trust "kernel" in checked_multivariate_mem

private theorem restartFourCriticalAlphaQTightNormalRatioScalar11_raw :
    ∀ normal ∈ Icc (770325 / 10000000 : ℝ) (770326 / 10000000 : ℝ),
    ∀ normalq ∈ Icc (358725 / 10000000 : ℝ) (358726 / 10000000 : ℝ),
    ∀ ratio ∈ Icc (6746865 / 100000 : ℝ) (6746866 / 100000 : ℝ),
    ∀ ratioq ∈ Icc (-5876 / 1000000 : ℝ) (-5875 / 1000000 : ℝ),
    restartFourNormalRatioProductQScalarCellsArithmetic normal normalq ratio ratioq ∈
      Icc (2419 / 1000 : ℝ) (2421 / 1000 : ℝ) := by
  simp only [restartFourNormalRatioProductQScalarCellsArithmetic,
    RestartFourScalarJet.mul]
  set_option leancert.trust "kernel" in checked_multivariate_mem

private theorem restartFourCriticalAlphaQTightNormalRatioScalar00_raw :
    ∀ normal ∈ Icc (-66465721 / 100000 : ℝ) (-66465720 / 100000 : ℝ),
    ∀ normalq ∈ Icc (1844382 / 10000000 : ℝ) (1844384 / 10000000 : ℝ),
    ∀ ratio ∈ Icc (-163624 / 100000 : ℝ) (-163623 / 100000 : ℝ),
    ∀ ratioq ∈ Icc (-11058 / 1000000 : ℝ) (-11056 / 1000000 : ℝ),
    restartFourNormalRatioProductQScalarCellsArithmetic normal normalq ratio ratioq ∈
      Icc (704 / 100 : ℝ) (706 / 100 : ℝ) := by
  simp only [restartFourNormalRatioProductQScalarCellsArithmetic,
    RestartFourScalarJet.mul]
  set_option leancert.trust "kernel" in checked_multivariate_mem

private theorem restartFourCriticalAlphaQTightNormalRatioScalar10_raw :
    ∀ normal ∈ Icc (770325 / 10000000 : ℝ) (770326 / 10000000 : ℝ),
    ∀ normalq ∈ Icc (358725 / 10000000 : ℝ) (358726 / 10000000 : ℝ),
    ∀ ratio ∈ Icc (-163624 / 100000 : ℝ) (-163623 / 100000 : ℝ),
    ∀ ratioq ∈ Icc (-11058 / 1000000 : ℝ) (-11056 / 1000000 : ℝ),
    restartFourNormalRatioProductQScalarCellsArithmetic normal normalq ratio ratioq ∈
      Icc (-596 / 10000 : ℝ) (-595 / 10000 : ℝ) := by
  simp only [restartFourNormalRatioProductQScalarCellsArithmetic,
    RestartFourScalarJet.mul]
  set_option leancert.trust "kernel" in checked_multivariate_mem

theorem restartFourCriticalAlphaQTightNormalRatioProduct01_raw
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
    restartFourNumeratorNormalRatioProductFixedAlphaQDerivArithmetic
      q a h0 h1 x0 1 ∈ Icc (1634 / 100 : ℝ) (1636 / 100 : ℝ) := by
  rw [restartFourNumeratorNormalRatioProductFixedAlphaQDeriv_eq_scalarCells]
  exact restartFourCriticalAlphaQTightNormalRatioScalar01_raw _
    (restartFourCriticalAlphaQTightNormalValue0_raw q hq a ha x0 hx0) _
    (restartFourCriticalAlphaQTightNormalQSlope0_raw q hq a ha x0 hx0) _
    (restartFourCriticalAlphaQTightRatioValue1_raw q hq a ha h0 hh0 h1 hh1) _
    (restartFourCriticalAlphaQTightRatioSlope1_raw q hq a ha h0 hh0 h1 hh1)

theorem restartFourCriticalAlphaQTightNormalRatioProduct11_raw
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
      q a h0 h1 x1 1 ∈ Icc (2419 / 1000 : ℝ) (2421 / 1000 : ℝ) := by
  rw [restartFourNumeratorNormalRatioProductFixedAlphaQDeriv_eq_scalarCells]
  exact restartFourCriticalAlphaQTightNormalRatioScalar11_raw _
    (restartFourCriticalAlphaQTightNormalValue1_raw q hq a ha x1 hx1) _
    (restartFourCriticalAlphaQTightNormalQSlope1_raw q hq a ha x1 hx1) _
    (restartFourCriticalAlphaQTightRatioValue1_raw q hq a ha h0 hh0 h1 hh1) _
    (restartFourCriticalAlphaQTightRatioSlope1_raw q hq a ha h0 hh0 h1 hh1)

theorem restartFourCriticalAlphaQTightNormalRatioProduct00_raw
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
    restartFourNumeratorNormalRatioProductFixedAlphaQDerivArithmetic
      q a h0 h1 x0 0 ∈ Icc (704 / 100 : ℝ) (706 / 100 : ℝ) := by
  rw [restartFourNumeratorNormalRatioProductFixedAlphaQDeriv_eq_scalarCells]
  exact restartFourCriticalAlphaQTightNormalRatioScalar00_raw _
    (restartFourCriticalAlphaQTightNormalValue0_raw q hq a ha x0 hx0) _
    (restartFourCriticalAlphaQTightNormalQSlope0_raw q hq a ha x0 hx0) _
    (restartFourCriticalAlphaQTightRatioValue0_raw q hq a ha h0 hh0 h1 hh1) _
    (restartFourCriticalAlphaQTightRatioSlope0_raw q hq a ha h0 hh0 h1 hh1)

theorem restartFourCriticalAlphaQTightNormalRatioProduct10_raw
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
      q a h0 h1 x1 0 ∈ Icc (-596 / 10000 : ℝ) (-595 / 10000 : ℝ) := by
  rw [restartFourNumeratorNormalRatioProductFixedAlphaQDeriv_eq_scalarCells]
  exact restartFourCriticalAlphaQTightNormalRatioScalar10_raw _
    (restartFourCriticalAlphaQTightNormalValue1_raw q hq a ha x1 hx1) _
    (restartFourCriticalAlphaQTightNormalQSlope1_raw q hq a ha x1 hx1) _
    (restartFourCriticalAlphaQTightRatioValue0_raw q hq a ha h0 hh0 h1 hh1) _
    (restartFourCriticalAlphaQTightRatioSlope0_raw q hq a ha h0 hh0 h1 hh1)

end
end ProofProject
