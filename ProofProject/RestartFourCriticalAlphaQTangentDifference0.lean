module

public import ProofProject.RestartFourCriticalAlphaQTangentDifferenceCellsArithmetic
public import ProofProject.RestartFourCriticalAlphaDerivativeCertificate
public import ProofProject.RestartFourCriticalAlphaQNumerator00

@[expose] public section


namespace ProofProject

noncomputable section

open Set

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
private theorem restartFourCriticalAlphaQTangentDifferenceScalar0_raw :
    ∀ d0 ∈ Icc (-19169406 / 1000000 : ℝ) (-19169405 / 1000000 : ℝ),
    ∀ d0q ∈ Icc (6320 / 100000 : ℝ) (6321 / 100000 : ℝ),
    ∀ d1 ∈ Icc (27898139 / 1000000 : ℝ) (27898141 / 1000000 : ℝ),
    ∀ d1q ∈ Icc (5580 / 100000 : ℝ) (5581 / 100000 : ℝ),
    ∀ dy0 ∈ Icc (-341734 / 1000000 : ℝ) (-341732 / 1000000 : ℝ),
    ∀ dy0q ∈ Icc (7143 / 10000 : ℝ) (7144 / 10000 : ℝ),
    ∀ dy1 ∈ Icc (-226601 / 1000000 : ℝ) (-226599 / 1000000 : ℝ),
    ∀ dy1q ∈ Icc (-562 / 10000 : ℝ) (-561 / 10000 : ℝ),
    ∀ y0 ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    ∀ y1 ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    ∀ n0 ∈ Icc (-2294536 : ℝ) (-2294505 : ℝ),
    ∀ n0q ∈ Icc (1247191 : ℝ) (1247226 : ℝ),
    ∀ n1 ∈ Icc (5152329 : ℝ) (5152339 : ℝ),
    ∀ n1q ∈ Icc (-1795004 : ℝ) (-1794965 : ℝ),
    restartFourTangentRateDifferenceQScalarCellsArithmetic
        d0 d0q d1 d1q dy0 dy0q dy1 dy1q
        y0 (restartFourPlusRootQDerivArithmetic y0)
        y1 (restartFourPlusRootQDerivArithmetic y1)
        n0 n0q n1 n1q ∈ Icc (3880 : ℝ) (4150 : ℝ) := by
  simp only [restartFourTangentRateDifferenceQScalarCellsArithmetic,
    restartFourTangentRateDifferenceFromCellsJet,
    restartFourEndpointLinearJet,
    restartFourPlusRootQDerivArithmetic,
    restartFourPlusParameterDerivativeArithmetic,
    restartFourRDerivativeArithmetic, restartFourRArithmetic,
    RestartFourScalarJet.const, RestartFourScalarJet.add,
    RestartFourScalarJet.sub, RestartFourScalarJet.mul,
    RestartFourScalarJet.div, restartFourC]
  set_option leancert.trust "kernel" in checked_multivariate_mem

theorem restartFourCriticalAlphaQTangentDifference0_raw :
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
    ∀ x1 ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    restartFourTangentRatePlusFixedAlphaQDifferenceArithmetic
        q a h0 h1 x0 x0 x1 ∈ Icc (3880 : ℝ) (4150 : ℝ) := by
  intro q hq a ha h0 hh0 h1 hh1 x0 hx0 x1 hx1
  rw [restartFourTangentRatePlusFixedAlphaQDifference_eq_scalarCells]
  apply restartFourCriticalAlphaQTangentDifferenceScalar0_raw
  · exact restartFourCritical_alphaDeriv_d0_raw q hq h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQD0Slope_raw q hq h0 hh0 h1 hh1
  · exact restartFourCritical_alphaDeriv_d1_raw q hq h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQD1Slope_raw q hq h0 hh0 h1 hh1
  · exact restartFourCritical_alphaDeriv_dx0_raw h0 hh0 h1 hh1 x0 hx0
  · exact restartFourCriticalAlphaQDX0Slope_raw h0 hh0 h1 hh1 x0 hx0
  · exact restartFourCritical_alphaDeriv_dx1_raw h0 hh0 h1 hh1 x1 hx1
  · exact restartFourCriticalAlphaQDX1Slope_raw h0 hh0 h1 hh1 x1 hx1
  · exact hx0
  · exact hx1
  · exact restartFourCritical_rate_numerator00_raw q hq a ha h0 hh0 h1 hh1 x0 hx0
  · exact restartFourCriticalAlphaQNumerator00_raw q hq a ha h0 hh0 h1 hh1 x0 hx0
  · exact restartFourCritical_rate_numerator01_raw q hq a ha h0 hh0 h1 hh1 x0 hx0
  · exact restartFourCriticalAlphaQNumerator01_split_raw q hq a ha h0 hh0 h1 hh1 x0 hx0

end

end ProofProject
