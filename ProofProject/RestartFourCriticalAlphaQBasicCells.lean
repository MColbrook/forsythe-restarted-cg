module

public import ProofProject.RestartFourCriticalAlphaQNormalCells

@[expose] public section


/-!
# Small fixed-alpha q-jet cells for the restart-four spectral rates

These cells isolate the two moving external roots and the endpoint/plus-root
values of the reduced completion factor.  They are combined with the four
separately certified endpoint-numerator slopes in the next layer.
-/

namespace ProofProject

noncomputable section

open Set

def restartFourDeltaQuotientFixedAlphaQDerivArithmetic
    (q h0 h1 z : ℝ) : ℝ :=
  (restartFourDeltaQuotientJet
    ⟨q, 1⟩
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
    ⟨z, 0⟩).slope

def restartFourDeltaPlusFixedAlphaQDerivArithmetic
    (h0 h1 x : ℝ) : ℝ :=
  (restartFourDeltaPlusJet
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
    ⟨x, restartFourPlusRootQDerivArithmetic x⟩).slope

macro "restart_four_qpartial_delta_slope_certificate" : tactic =>
  `(tactic| simp only [
      restartFourDeltaQuotientFixedAlphaQDerivArithmetic,
      restartFourDeltaPlusFixedAlphaQDerivArithmetic,
      restartFourDeltaQuotientJet, restartFourDeltaPlusJet,
      restartFourPArithmeticJet, restartFourQArithmeticJet,
      restartFourMinusRootQDerivArithmetic,
      restartFourPlusRootQDerivArithmetic,
      restartFourMinusParameterDerivativeArithmetic,
      restartFourPlusParameterDerivativeArithmetic,
      restartFourRDerivativeArithmetic, restartFourRArithmetic,
      RestartFourScalarJet.const, RestartFourScalarJet.add,
      RestartFourScalarJet.neg, RestartFourScalarJet.sub,
      RestartFourScalarJet.mul, RestartFourScalarJet.div,
      restartFourC] <;>
    (set_option leancert.trust "kernel" in checked_multivariate_mem))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQD0Slope_raw :
    ∀ q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    restartFourDeltaQuotientFixedAlphaQDerivArithmetic q h0 h1 0 ∈
      Icc (6320 / 100000 : ℝ) (6321 / 100000 : ℝ) := by
  restart_four_qpartial_delta_slope_certificate

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQD1Slope_raw :
    ∀ q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    restartFourDeltaQuotientFixedAlphaQDerivArithmetic q h0 h1 1 ∈
      Icc (5580 / 100000 : ℝ) (5581 / 100000 : ℝ) := by
  restart_four_qpartial_delta_slope_certificate

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQDX0Slope_raw :
    ∀ h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x0 ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    restartFourDeltaPlusFixedAlphaQDerivArithmetic h0 h1 x0 ∈
      Icc (7143 / 10000 : ℝ) (7144 / 10000 : ℝ) := by
  restart_four_qpartial_delta_slope_certificate

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQDX1Slope_raw :
    ∀ h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x1 ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    restartFourDeltaPlusFixedAlphaQDerivArithmetic h0 h1 x1 ∈
      Icc (-562 / 10000 : ℝ) (-561 / 10000 : ℝ) := by
  restart_four_qpartial_delta_slope_certificate

end


end ProofProject
