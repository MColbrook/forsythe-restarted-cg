module

public import ProofProject.RestartFourCriticalAlphaQTangentDifferenceCellsArithmetic
public import ProofProject.RestartFourCriticalAlphaQTightNumeratorValues
public import ProofProject.RestartFourCriticalAlphaQTightNumerators0
public import ProofProject.RestartFourCriticalAlphaQTightNumerators1
public import ProofProject.RestartFourCriticalAlphaQTightBasicCells

@[expose] public section


namespace ProofProject
noncomputable section
open Set

macro "restart_four_qpartial_tight_tangent_difference_scalar" : tactic =>
  `(tactic| simp only [restartFourTangentRateDifferenceQScalarCellsArithmetic,
      restartFourTangentRateDifferenceFromCellsJet,
      restartFourEndpointLinearJet,
      restartFourPlusRootQDerivArithmetic,
      restartFourPlusParameterDerivativeArithmetic,
      restartFourRDerivativeArithmetic, restartFourRArithmetic,
      RestartFourScalarJet.const, RestartFourScalarJet.add,
      RestartFourScalarJet.sub, RestartFourScalarJet.mul,
      RestartFourScalarJet.div, restartFourC] <;>
    (set_option leancert.trust "kernel" in checked_multivariate_mem))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
private theorem restartFourCriticalAlphaQTightTangentDifferenceScalar0_raw :
    ∀ d0 ∈ Icc (-191694055 / 10000000 : ℝ) (-191694054 / 10000000 : ℝ),
    ∀ d0q ∈ Icc (6320527 / 100000000 : ℝ) (6320528 / 100000000 : ℝ),
    ∀ d1 ∈ Icc (278981399 / 10000000 : ℝ) (278981400 / 10000000 : ℝ),
    ∀ d1q ∈ Icc (5580015 / 100000000 : ℝ) (5580016 / 100000000 : ℝ),
    ∀ dy0 ∈ Icc (-3417331 / 10000000 : ℝ) (-3417330 / 10000000 : ℝ),
    ∀ dy0q ∈ Icc (7143347 / 10000000 : ℝ) (7143348 / 10000000 : ℝ),
    ∀ dy1 ∈ Icc (-2265996 / 10000000 : ℝ) (-2265995 / 10000000 : ℝ),
    ∀ dy1q ∈ Icc (-561826 / 10000000 : ℝ) (-561825 / 10000000 : ℝ),
    ∀ y0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    ∀ y1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    ∀ n0 ∈ Icc (-2294520237 / 1000 : ℝ) (-2294520236 / 1000 : ℝ),
    ∀ n0q ∈ Icc (1247207 : ℝ) (1247209 : ℝ),
    ∀ n1 ∈ Icc (5152333775 / 1000 : ℝ) (5152333776 / 1000 : ℝ),
    ∀ n1q ∈ Icc (-17949887 / 10 : ℝ) (-17949883 / 10 : ℝ),
    restartFourTangentRateDifferenceQScalarCellsArithmetic
        d0 d0q d1 d1q dy0 dy0q dy1 dy1q
        y0 (restartFourPlusRootQDerivArithmetic y0)
        y1 (restartFourPlusRootQDerivArithmetic y1)
        n0 n0q n1 n1q ∈ Icc (396006 / 100 : ℝ) (396174 / 100 : ℝ) := by
  restart_four_qpartial_tight_tangent_difference_scalar

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
private theorem restartFourCriticalAlphaQTightTangentDifferenceScalar1_raw :
    ∀ d0 ∈ Icc (-191694055 / 10000000 : ℝ) (-191694054 / 10000000 : ℝ),
    ∀ d0q ∈ Icc (6320527 / 100000000 : ℝ) (6320528 / 100000000 : ℝ),
    ∀ d1 ∈ Icc (278981399 / 10000000 : ℝ) (278981400 / 10000000 : ℝ),
    ∀ d1q ∈ Icc (5580015 / 100000000 : ℝ) (5580016 / 100000000 : ℝ),
    ∀ dy0 ∈ Icc (-3417331 / 10000000 : ℝ) (-3417330 / 10000000 : ℝ),
    ∀ dy0q ∈ Icc (7143347 / 10000000 : ℝ) (7143348 / 10000000 : ℝ),
    ∀ dy1 ∈ Icc (-2265996 / 10000000 : ℝ) (-2265995 / 10000000 : ℝ),
    ∀ dy1q ∈ Icc (-561826 / 10000000 : ℝ) (-561825 / 10000000 : ℝ),
    ∀ y0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    ∀ y1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    ∀ n0 ∈ Icc (-15824417 / 100000 : ℝ) (-15824415 / 100000 : ℝ),
    ∀ n0q ∈ Icc (-49832 / 1000 : ℝ) (-49828 / 1000 : ℝ),
    ∀ n1 ∈ Icc (7513789 / 100000 : ℝ) (7513791 / 100000 : ℝ),
    ∀ n1q ∈ Icc (23978 / 1000 : ℝ) (23984 / 1000 : ℝ),
    restartFourTangentRateDifferenceQScalarCellsArithmetic
        d0 d0q d1 d1q dy0 dy0q dy1 dy1q
        y0 (restartFourPlusRootQDerivArithmetic y0)
        y1 (restartFourPlusRootQDerivArithmetic y1)
        n0 n0q n1 n1q ∈ Icc (-78745 / 1000 : ℝ) (-78740 / 1000 : ℝ) := by
  restart_four_qpartial_tight_tangent_difference_scalar

theorem restartFourCriticalAlphaQTightTangentDifference0_raw
    q (hq : q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ))
    a (ha : a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper)
    h0 (hh0 : h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ))
    h1 (hh1 : h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ))
    x0 (hx0 : x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ))
    x1 (hx1 : x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ)) :
    restartFourTangentRatePlusFixedAlphaQDifferenceArithmetic
      q a h0 h1 x0 x0 x1 ∈ Icc (396006 / 100 : ℝ) (396174 / 100 : ℝ) := by
  rw [restartFourTangentRatePlusFixedAlphaQDifference_eq_scalarCells]
  apply restartFourCriticalAlphaQTightTangentDifferenceScalar0_raw
  · exact restartFourCriticalAlphaQTightD0Value_raw q hq h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQTightD0Slope_raw q hq h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQTightD1Value_raw q hq h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQTightD1Slope_raw q hq h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQTightDX0Value_raw h0 hh0 h1 hh1 x0 hx0
  · exact restartFourCriticalAlphaQTightDX0Slope_raw h0 hh0 h1 hh1 x0 hx0
  · exact restartFourCriticalAlphaQTightDX1Value_raw h0 hh0 h1 hh1 x1 hx1
  · exact restartFourCriticalAlphaQTightDX1Slope_raw h0 hh0 h1 hh1 x1 hx1
  · exact hx0
  · exact hx1
  · exact restartFourCriticalAlphaQTightNumeratorValue00_raw q hq a ha h0 hh0 h1 hh1 x0 hx0
  · exact restartFourCriticalAlphaQTightNumerator00_raw q hq a ha h0 hh0 h1 hh1 x0 hx0
  · exact restartFourCriticalAlphaQTightNumeratorValue01_raw q hq a ha h0 hh0 h1 hh1 x0 hx0
  · exact restartFourCriticalAlphaQTightNumerator01_raw q hq a ha h0 hh0 h1 hh1 x0 hx0

theorem restartFourCriticalAlphaQTightTangentDifference1_raw
    q (hq : q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ))
    a (ha : a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper)
    h0 (hh0 : h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ))
    h1 (hh1 : h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ))
    x0 (hx0 : x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ))
    x1 (hx1 : x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ)) :
    restartFourTangentRatePlusFixedAlphaQDifferenceArithmetic
      q a h0 h1 x1 x0 x1 ∈ Icc (-78745 / 1000 : ℝ) (-78740 / 1000 : ℝ) := by
  rw [restartFourTangentRatePlusFixedAlphaQDifference_eq_scalarCells]
  apply restartFourCriticalAlphaQTightTangentDifferenceScalar1_raw
  · exact restartFourCriticalAlphaQTightD0Value_raw q hq h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQTightD0Slope_raw q hq h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQTightD1Value_raw q hq h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQTightD1Slope_raw q hq h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQTightDX0Value_raw h0 hh0 h1 hh1 x0 hx0
  · exact restartFourCriticalAlphaQTightDX0Slope_raw h0 hh0 h1 hh1 x0 hx0
  · exact restartFourCriticalAlphaQTightDX1Value_raw h0 hh0 h1 hh1 x1 hx1
  · exact restartFourCriticalAlphaQTightDX1Slope_raw h0 hh0 h1 hh1 x1 hx1
  · exact hx0
  · exact hx1
  · exact restartFourCriticalAlphaQTightNumeratorValue10_raw q hq a ha h0 hh0 h1 hh1 x1 hx1
  · exact restartFourCriticalAlphaQTightNumerator10_raw q hq a ha h0 hh0 h1 hh1 x1 hx1
  · exact restartFourCriticalAlphaQTightNumeratorValue11_raw q hq a ha h0 hh0 h1 hh1 x1 hx1
  · exact restartFourCriticalAlphaQTightNumerator11_raw q hq a ha h0 hh0 h1 hh1 x1 hx1

end
end ProofProject
