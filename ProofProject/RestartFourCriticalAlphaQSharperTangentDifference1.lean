module

public import ProofProject.RestartFourCriticalAlphaQSharperNumerators1
public import ProofProject.RestartFourCriticalAlphaQTightTangentDifferences

@[expose] public section


namespace ProofProject
noncomputable section
open Set

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
private theorem restartFourCriticalAlphaQSharperTangentDifferenceScalar1_raw :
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
    ∀ n0q ∈ Icc (-49.82977 : ℝ) (-49.82965 : ℝ),
    ∀ n1 ∈ Icc (7513789 / 100000 : ℝ) (7513791 / 100000 : ℝ),
    ∀ n1q ∈ Icc (23.98095 : ℝ) (23.98110 : ℝ),
    restartFourTangentRateDifferenceQScalarCellsArithmetic
        d0 d0q d1 d1q dy0 dy0q dy1 dy1q
        y0 (restartFourPlusRootQDerivArithmetic y0)
        y1 (restartFourPlusRootQDerivArithmetic y1)
        n0 n0q n1 n1q ∈ Icc (-78.74262 : ℝ) (-78.74244 : ℝ) := by
  restart_four_qpartial_tight_tangent_difference_scalar

theorem restartFourCriticalAlphaQSharperTangentDifference1_raw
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
      q a h0 h1 x1 x0 x1 ∈ Icc (-78.74262 : ℝ) (-78.74244 : ℝ) := by
  rw [restartFourTangentRatePlusFixedAlphaQDifference_eq_scalarCells]
  apply restartFourCriticalAlphaQSharperTangentDifferenceScalar1_raw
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
  · exact restartFourCriticalAlphaQTightNumeratorValue10_raw
      q hq a ha h0 hh0 h1 hh1 x1 hx1
  · exact restartFourCriticalAlphaQSharperNumerator10_raw
      q hq a ha h0 hh0 h1 hh1 x1 hx1
  · exact restartFourCriticalAlphaQTightNumeratorValue11_raw
      q hq a ha h0 hh0 h1 hh1 x1 hx1
  · exact restartFourCriticalAlphaQSharperNumerator11_raw
      q hq a ha h0 hh0 h1 hh1 x1 hx1

end
end ProofProject
