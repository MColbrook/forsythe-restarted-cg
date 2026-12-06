module

public import ProofProject.RestartFourSpectralAlphaKernel

@[expose] public section


/-!
# Tight alpha-derivative cells for the restart-four tangent rates

The expensive reduced-kernel derivatives are certified once in
`RestartFourSpectralAlphaKernel`.  This module treats those six enclosures as
scalar cells and certifies the four tangent-rate alpha derivatives through the
diagonal and off-diagonal cell evaluators.
-/

namespace ProofProject

noncomputable section

open Set

def restartFourDeltaRatioSyntheticArithmetic
    (q a h0 h1 x : ℝ) : ℝ :=
  (restartFourDeltaPlusArithmetic h0 h1 x -
    restartFourDeltaSyntheticArithmetic q h0 h1 a) / (x - a)

def restartFourTangentRateDiagonalAlphaScalarCellsArithmetic
    (px rq drq normal dnormal dkp dkq : ℝ) : ℝ :=
  (-2 / restartFourC) *
    (4 * restartFourC * dkp + 4 * px ^ 2 * dkq -
      (dnormal * rq + normal * drq))

def restartFourTangentRateOffDiagonalAlphaScalarCellsArithmetic
    (px py rq drq normal dnormal dkp dkq : ℝ) : ℝ :=
  (-2 / restartFourC) *
    (4 * px * (restartFourC * dkp / py + py * dkq) -
      (dnormal * rq + normal * drq))

lemma restartFourTangentRateDiagonalAlphaFromKernelCells_eq_scalarCells
    (q a h0 h1 x dkp dkq : ℝ) :
    restartFourTangentRateDiagonalAlphaFromKernelCellsArithmetic
        q a h0 h1 x dkp dkq =
      restartFourTangentRateDiagonalAlphaScalarCellsArithmetic
        (restartFourPArithmeticValue x)
        (restartFourDeltaRatioSyntheticArithmetic q a h0 h1 x)
        (restartFourDeltaRatioSyntheticAlphaDerivArithmetic q a h0 h1 x)
        (restartFourDirectNormalPlusArithmetic q a x)
        (restartFourDirectNormalPlusAlphaDeriv q a x) dkp dkq := by
  rfl

lemma restartFourTangentRateOffDiagonalAlphaFromKernelCells_eq_scalarCells
    (q a h0 h1 x y dkp dkq : ℝ) :
    restartFourTangentRateOffDiagonalAlphaFromKernelCellsArithmetic
        q a h0 h1 x y dkp dkq =
      restartFourTangentRateOffDiagonalAlphaScalarCellsArithmetic
        (restartFourPArithmeticValue x) (restartFourPArithmeticValue y)
        (restartFourDeltaRatioSyntheticArithmetic q a h0 h1 y)
        (restartFourDeltaRatioSyntheticAlphaDerivArithmetic q a h0 h1 y)
        (restartFourDirectNormalPlusArithmetic q a x)
        (restartFourDirectNormalPlusAlphaDeriv q a x) dkp dkq := by
  rfl

macro "restart_four_alpha_rate_pvalue_certificate" : tactic =>
  `(tactic| simp only [restartFourPArithmeticValue] <;>
    (set_option leancert.trust "kernel" in checked_multivariate_mem))

macro "restart_four_alpha_rate_ratio_certificate" : tactic =>
  `(tactic| simp only [restartFourDeltaRatioSyntheticArithmetic,
      restartFourDeltaRatioSyntheticAlphaDerivArithmetic,
      restartFourDeltaSyntheticZDerivArithmetic,
      restartFourDeltaSyntheticArithmetic,
      restartFourFCoeff7, restartFourFCoeff6, restartFourFCoeff5,
      restartFourFCoeff4, restartFourFCoeff3, restartFourFCoeff2,
      restartFourFCoeff1, restartFourFCoeff0,
      restartFourQCoeff3, restartFourQCoeff2, restartFourQCoeff1,
      restartFourQCoeff0,
      restartFourPCoeff3, restartFourPCoeff2,
      restartFourPCoeff1, restartFourPCoeff0,
      restartFourQbarCoeff2,
      restartFourQbarCoeff1, restartFourQbarCoeff0,
      restartFourDeltaPlusArithmetic, restartFourC] <;>
    (set_option leancert.trust "kernel" in checked_multivariate_mem))

macro "restart_four_alpha_rate_normal_certificate" : tactic =>
  `(tactic| simp only [restartFourDirectNormalPlusArithmetic,
      restartFourDirectNormalPlusAlphaDeriv,
      restartFourPArithmeticDeriv, restartFourQArithmeticDeriv,
      restartFourPArithmeticValue, restartFourQArithmeticValue,
      restartFourC] <;>
    (set_option leancert.trust "kernel" in checked_multivariate_mem))

macro "restart_four_alpha_rate_scalar_certificate" : tactic =>
  `(tactic| simp only [
      restartFourTangentRateDiagonalAlphaScalarCellsArithmetic,
      restartFourTangentRateOffDiagonalAlphaScalarCellsArithmetic,
      restartFourC] <;>
    (set_option leancert.trust "kernel" in checked_multivariate_mem))

private theorem restartFourPValueAlphaRate0_raw :
    ∀ x0 ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    restartFourPArithmeticValue x0 ∈
      Icc (-511398 / 10000 : ℝ) (-511396 / 10000 : ℝ) := by
  restart_four_alpha_rate_pvalue_certificate

private theorem restartFourPValueAlphaRate1_raw :
    ∀ x1 ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    restartFourPArithmeticValue x1 ∈
      Icc (529928 / 100000000 : ℝ) (529929 / 100000000 : ℝ) := by
  restart_four_alpha_rate_pvalue_certificate

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
private theorem restartFourDeltaRatioAlphaRate0_raw :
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
    restartFourDeltaRatioSyntheticArithmetic q a h0 h1 x0 ∈
      Icc (-73529 / 10000 : ℝ) (-73528 / 10000 : ℝ) := by
  restart_four_alpha_rate_ratio_certificate

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
private theorem restartFourDeltaRatioAlphaDerivRate0_raw :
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
    restartFourDeltaRatioSyntheticAlphaDerivArithmetic q a h0 h1 x0 ∈
      Icc (120342 / 10000 : ℝ) (120343 / 10000 : ℝ) := by
  restart_four_alpha_rate_ratio_certificate

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
private theorem restartFourDeltaRatioAlphaRate1_raw :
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
    restartFourDeltaRatioSyntheticArithmetic q a h0 h1 x1 ∈
      Icc (102451 / 10000 : ℝ) (102452 / 10000 : ℝ) := by
  restart_four_alpha_rate_ratio_certificate

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
private theorem restartFourDeltaRatioAlphaDerivRate1_raw :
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
    restartFourDeltaRatioSyntheticAlphaDerivArithmetic q a h0 h1 x1 ∈
      Icc (-73874 / 10000 : ℝ) (-73873 / 10000 : ℝ) := by
  restart_four_alpha_rate_ratio_certificate

private theorem restartFourNormalAlphaRate0_raw :
    ∀ q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ),
    ∀ x0 ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    restartFourDirectNormalPlusArithmetic q a x0 ∈
      Icc (-6646576 / 10000 : ℝ) (-6646568 / 10000 : ℝ) := by
  restart_four_alpha_rate_normal_certificate

private theorem restartFourNormalAlphaDerivRate0_raw :
    ∀ q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ),
    ∀ x0 ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    restartFourDirectNormalPlusAlphaDeriv q a x0 ∈
      Icc (5599348 / 10000 : ℝ) (5599367 / 10000 : ℝ) := by
  restart_four_alpha_rate_normal_certificate

private theorem restartFourNormalAlphaRate1_raw :
    ∀ q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ),
    ∀ x1 ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    restartFourDirectNormalPlusArithmetic q a x1 ∈
      Icc (770324 / 10000000 : ℝ) (770326 / 10000000 : ℝ) := by
  restart_four_alpha_rate_normal_certificate

private theorem restartFourNormalAlphaDerivRate1_raw :
    ∀ q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ),
    ∀ x1 ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    restartFourDirectNormalPlusAlphaDeriv q a x1 ∈
      Icc (198205 / 1000000 : ℝ) (198207 / 1000000 : ℝ) := by
  restart_four_alpha_rate_normal_certificate

private theorem restartFourTangentRateAlpha00_fromScalarCells_raw :
    ∀ px ∈ Icc (-511398 / 10000 : ℝ) (-511396 / 10000 : ℝ),
    ∀ rq ∈ Icc (-73529 / 10000 : ℝ) (-73528 / 10000 : ℝ),
    ∀ drq ∈ Icc (120342 / 10000 : ℝ) (120343 / 10000 : ℝ),
    ∀ normal ∈ Icc (-6646576 / 10000 : ℝ) (-6646568 / 10000 : ℝ),
    ∀ dnormal ∈ Icc (5599348 / 10000 : ℝ) (5599367 / 10000 : ℝ),
    ∀ dkp ∈ Icc (344734 / 100 : ℝ) (344744 / 100 : ℝ),
    ∀ dkq ∈ Icc (-76102 / 100000 : ℝ) (-76099 / 100000 : ℝ),
    restartFourTangentRateDiagonalAlphaScalarCellsArithmetic
        px rq drq normal dnormal dkp dkq ∈
      Icc (-54083 : ℝ) (-54078 : ℝ) := by
  restart_four_alpha_rate_scalar_certificate

private theorem restartFourTangentRateAlpha01_fromScalarCells_raw :
    ∀ px ∈ Icc (529928 / 100000000 : ℝ) (529929 / 100000000 : ℝ),
    ∀ py ∈ Icc (-511398 / 10000 : ℝ) (-511396 / 10000 : ℝ),
    ∀ rq ∈ Icc (-73529 / 10000 : ℝ) (-73528 / 10000 : ℝ),
    ∀ drq ∈ Icc (120342 / 10000 : ℝ) (120343 / 10000 : ℝ),
    ∀ normal ∈ Icc (770324 / 10000000 : ℝ) (770326 / 10000000 : ℝ),
    ∀ dnormal ∈ Icc (198205 / 1000000 : ℝ) (198207 / 1000000 : ℝ),
    ∀ dkp ∈ Icc (315502 / 100000 : ℝ) (315503 / 100000 : ℝ),
    ∀ dkq ∈ Icc (-257730 / 100000 : ℝ) (-257728 / 100000 : ℝ),
    restartFourTangentRateOffDiagonalAlphaScalarCellsArithmetic
        px py rq drq normal dnormal dkp dkq ∈
      Icc (-21202 / 1000 : ℝ) (-106 / 5 : ℝ) := by
  restart_four_alpha_rate_scalar_certificate

private theorem restartFourTangentRateAlpha10_fromScalarCells_raw :
    ∀ px ∈ Icc (-511398 / 10000 : ℝ) (-511396 / 10000 : ℝ),
    ∀ py ∈ Icc (529928 / 100000000 : ℝ) (529929 / 100000000 : ℝ),
    ∀ rq ∈ Icc (102451 / 10000 : ℝ) (102452 / 10000 : ℝ),
    ∀ drq ∈ Icc (-73874 / 10000 : ℝ) (-73873 / 10000 : ℝ),
    ∀ normal ∈ Icc (-6646576 / 10000 : ℝ) (-6646568 / 10000 : ℝ),
    ∀ dnormal ∈ Icc (5599348 / 10000 : ℝ) (5599367 / 10000 : ℝ),
    ∀ dkp ∈ Icc (315502 / 100000 : ℝ) (315503 / 100000 : ℝ),
    ∀ dkq ∈ Icc (-257730 / 100000 : ℝ) (-257728 / 100000 : ℝ),
    restartFourTangentRateOffDiagonalAlphaScalarCellsArithmetic
        px py rq drq normal dnormal dkp dkq ∈
      Icc (311465 : ℝ) (311470 : ℝ) := by
  restart_four_alpha_rate_scalar_certificate

private theorem restartFourTangentRateAlpha11_fromScalarCells_raw :
    ∀ px ∈ Icc (529928 / 100000000 : ℝ) (529929 / 100000000 : ℝ),
    ∀ rq ∈ Icc (102451 / 10000 : ℝ) (102452 / 10000 : ℝ),
    ∀ drq ∈ Icc (-73874 / 10000 : ℝ) (-73873 / 10000 : ℝ),
    ∀ normal ∈ Icc (770324 / 10000000 : ℝ) (770326 / 10000000 : ℝ),
    ∀ dnormal ∈ Icc (198205 / 1000000 : ℝ) (198207 / 1000000 : ℝ),
    ∀ dkp ∈ Icc (105159 / 100000 : ℝ) (105161 / 100000 : ℝ),
    ∀ dkq ∈ Icc (-159123 / 100 : ℝ) (-159078 / 100 : ℝ),
    restartFourTangentRateDiagonalAlphaScalarCellsArithmetic
        px rq drq normal dnormal dkp dkq ∈
      Icc (2049 / 1000 : ℝ) (2051 / 1000 : ℝ) := by
  restart_four_alpha_rate_scalar_certificate

lemma restartFourPReducedKernelOffDiagonalSyntheticAlphaDeriv_swap
    (q a h0 h1 x z : ℝ) :
    restartFourPReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic
        q a h0 h1 x z =
      restartFourPReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic
        q a h0 h1 z x := by
  simp only [restartFourPReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic]
  rw [show z - x = -(x - z) by ring, div_neg]
  ring

lemma restartFourQReducedKernelOffDiagonalSyntheticAlphaDeriv_swap
    (q a h0 h1 x z : ℝ) :
    restartFourQReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic
        q a h0 h1 x z =
      restartFourQReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic
        q a h0 h1 z x := by
  simp only [restartFourQReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic]
  rw [show z - x = -(x - z) by ring, div_neg]
  ring

theorem restartFourTangentRateAlpha00_fromKernelCells_raw
    {q a h0 h1 x0 dkp dkq : ℝ}
    (hq : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ))
    (ha : a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ))
    (hh0 : h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ))
    (hh1 : h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ))
    (hx0 : x0 ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ))
    (hdkp : dkp ∈ Icc (344734 / 100 : ℝ) (344744 / 100 : ℝ))
    (hdkq : dkq ∈ Icc (-76102 / 100000 : ℝ) (-76099 / 100000 : ℝ)) :
    restartFourTangentRateDiagonalAlphaFromKernelCellsArithmetic
        q a h0 h1 x0 dkp dkq ∈ Icc (-54083 : ℝ) (-54078 : ℝ) := by
  rw [restartFourTangentRateDiagonalAlphaFromKernelCells_eq_scalarCells]
  exact restartFourTangentRateAlpha00_fromScalarCells_raw
    _ (restartFourPValueAlphaRate0_raw x0 hx0)
    _ (restartFourDeltaRatioAlphaRate0_raw
      q hq a ha h0 hh0 h1 hh1 x0 hx0)
    _ (restartFourDeltaRatioAlphaDerivRate0_raw
      q hq a ha h0 hh0 h1 hh1 x0 hx0)
    _ (restartFourNormalAlphaRate0_raw q hq a ha x0 hx0)
    _ (restartFourNormalAlphaDerivRate0_raw q hq a ha x0 hx0)
    dkp hdkp dkq hdkq

theorem restartFourTangentRateAlpha01_fromKernelCells_raw
    {q a h0 h1 x0 x1 dkp dkq : ℝ}
    (hq : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ))
    (ha : a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ))
    (hh0 : h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ))
    (hh1 : h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ))
    (hx0 : x0 ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ))
    (hx1 : x1 ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ))
    (hdkp : dkp ∈ Icc (315502 / 100000 : ℝ) (315503 / 100000 : ℝ))
    (hdkq : dkq ∈ Icc (-257730 / 100000 : ℝ) (-257728 / 100000 : ℝ)) :
    restartFourTangentRateOffDiagonalAlphaFromKernelCellsArithmetic
        q a h0 h1 x1 x0 dkp dkq ∈
      Icc (-21202 / 1000 : ℝ) (-106 / 5 : ℝ) := by
  rw [restartFourTangentRateOffDiagonalAlphaFromKernelCells_eq_scalarCells]
  exact restartFourTangentRateAlpha01_fromScalarCells_raw
    _ (restartFourPValueAlphaRate1_raw x1 hx1)
    _ (restartFourPValueAlphaRate0_raw x0 hx0)
    _ (restartFourDeltaRatioAlphaRate0_raw
      q hq a ha h0 hh0 h1 hh1 x0 hx0)
    _ (restartFourDeltaRatioAlphaDerivRate0_raw
      q hq a ha h0 hh0 h1 hh1 x0 hx0)
    _ (restartFourNormalAlphaRate1_raw q hq a ha x1 hx1)
    _ (restartFourNormalAlphaDerivRate1_raw q hq a ha x1 hx1)
    dkp hdkp dkq hdkq

theorem restartFourTangentRateAlpha10_fromKernelCells_raw
    {q a h0 h1 x0 x1 dkp dkq : ℝ}
    (hq : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ))
    (ha : a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ))
    (hh0 : h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ))
    (hh1 : h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ))
    (hx0 : x0 ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ))
    (hx1 : x1 ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ))
    (hdkp : dkp ∈ Icc (315502 / 100000 : ℝ) (315503 / 100000 : ℝ))
    (hdkq : dkq ∈ Icc (-257730 / 100000 : ℝ) (-257728 / 100000 : ℝ)) :
    restartFourTangentRateOffDiagonalAlphaFromKernelCellsArithmetic
        q a h0 h1 x0 x1 dkp dkq ∈
      Icc (311465 : ℝ) (311470 : ℝ) := by
  rw [restartFourTangentRateOffDiagonalAlphaFromKernelCells_eq_scalarCells]
  exact restartFourTangentRateAlpha10_fromScalarCells_raw
    _ (restartFourPValueAlphaRate0_raw x0 hx0)
    _ (restartFourPValueAlphaRate1_raw x1 hx1)
    _ (restartFourDeltaRatioAlphaRate1_raw
      q hq a ha h0 hh0 h1 hh1 x1 hx1)
    _ (restartFourDeltaRatioAlphaDerivRate1_raw
      q hq a ha h0 hh0 h1 hh1 x1 hx1)
    _ (restartFourNormalAlphaRate0_raw q hq a ha x0 hx0)
    _ (restartFourNormalAlphaDerivRate0_raw q hq a ha x0 hx0)
    dkp hdkp dkq hdkq

theorem restartFourTangentRateAlpha11_fromKernelCells_raw
    {q a h0 h1 x1 dkp dkq : ℝ}
    (hq : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ))
    (ha : a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ))
    (hh0 : h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ))
    (hh1 : h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ))
    (hx1 : x1 ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ))
    (hdkp : dkp ∈ Icc (105159 / 100000 : ℝ) (105161 / 100000 : ℝ))
    (hdkq : dkq ∈ Icc (-159123 / 100 : ℝ) (-159078 / 100 : ℝ)) :
    restartFourTangentRateDiagonalAlphaFromKernelCellsArithmetic
        q a h0 h1 x1 dkp dkq ∈
      Icc (2049 / 1000 : ℝ) (2051 / 1000 : ℝ) := by
  rw [restartFourTangentRateDiagonalAlphaFromKernelCells_eq_scalarCells]
  exact restartFourTangentRateAlpha11_fromScalarCells_raw
    _ (restartFourPValueAlphaRate1_raw x1 hx1)
    _ (restartFourDeltaRatioAlphaRate1_raw
      q hq a ha h0 hh0 h1 hh1 x1 hx1)
    _ (restartFourDeltaRatioAlphaDerivRate1_raw
      q hq a ha h0 hh0 h1 hh1 x1 hx1)
    _ (restartFourNormalAlphaRate1_raw q hq a ha x1 hx1)
    _ (restartFourNormalAlphaDerivRate1_raw q hq a ha x1 hx1)
    dkp hdkp dkq hdkq

theorem restartFourTangentRateAlpha00_fromKernelCells_certified
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourTangentRateDiagonalAlphaFromKernelCellsArithmetic q
        (restartFourCriticalAlpha hb q)
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q 0)
        (restartFourPReducedKernelDiagonalSyntheticAlphaDerivArithmetic q
          (restartFourCriticalAlpha hb q)
          (restartFourMinusRootBranch q 2)
          (restartFourMinusRootBranch q 5)
          (restartFourExternalScalar q 0))
        (restartFourQReducedKernelDiagonalSyntheticAlphaDerivArithmetic q
          (restartFourCriticalAlpha hb q)
          (restartFourMinusRootBranch q 2)
          (restartFourMinusRootBranch q 5)
          (restartFourExternalScalar q 0)) ∈
      Icc (-54083 : ℝ) (-54078 : ℝ) := by
  let a := restartFourCriticalAlpha hb q
  let h0 := restartFourMinusRootBranch q 2
  let h1 := restartFourMinusRootBranch q 5
  let x0 := restartFourExternalScalar q 0
  have hq' : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ) := by
    simpa [restartFourQInterval] using hq
  have ha0 : a ∈ restartFourAlphaInterval := by
    simpa [a] using (restartFourCriticalAlpha_spec hb hq).1
  have ha : a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ) := by
    simpa [restartFourAlphaInterval] using ha0
  have hh0 := restartFourCritical_removedZero_mem hq
  have hh1 := restartFourCritical_removedOne_mem hq
  have hx0 := restartFourCritical_externalZero_mem hq
  have hkp := restartFourPDiagonalKernelAlpha0_raw
    q hq' a ha h0 hh0 h1 hh1 x0 hx0
  have hkq := restartFourQDiagonalKernelAlpha0_raw
    q hq' a ha h0 hh0 h1 hh1 x0 hx0
  simpa [a, h0, h1, x0] using
    restartFourTangentRateAlpha00_fromKernelCells_raw
      hq' ha hh0 hh1 hx0 hkp hkq

theorem restartFourTangentRateAlpha01_fromKernelCells_certified
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourTangentRateOffDiagonalAlphaFromKernelCellsArithmetic q
        (restartFourCriticalAlpha hb q)
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q 1)
        (restartFourExternalScalar q 0)
        (restartFourPReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic q
          (restartFourCriticalAlpha hb q)
          (restartFourMinusRootBranch q 2)
          (restartFourMinusRootBranch q 5)
          (restartFourExternalScalar q 1)
          (restartFourExternalScalar q 0))
        (restartFourQReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic q
          (restartFourCriticalAlpha hb q)
          (restartFourMinusRootBranch q 2)
          (restartFourMinusRootBranch q 5)
          (restartFourExternalScalar q 1)
          (restartFourExternalScalar q 0)) ∈
      Icc (-21202 / 1000 : ℝ) (-106 / 5 : ℝ) := by
  let a := restartFourCriticalAlpha hb q
  let h0 := restartFourMinusRootBranch q 2
  let h1 := restartFourMinusRootBranch q 5
  let x0 := restartFourExternalScalar q 0
  let x1 := restartFourExternalScalar q 1
  have hq' : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ) := by
    simpa [restartFourQInterval] using hq
  have ha0 : a ∈ restartFourAlphaInterval := by
    simpa [a] using (restartFourCriticalAlpha_spec hb hq).1
  have ha : a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ) := by
    simpa [restartFourAlphaInterval] using ha0
  have hh0 := restartFourCritical_removedZero_mem hq
  have hh1 := restartFourCritical_removedOne_mem hq
  have hx0 := restartFourCritical_externalZero_mem hq
  have hx1 := restartFourCritical_externalOne_mem hq
  have hkp0 := restartFourPOffDiagonalKernelAlpha01_raw
    q hq' a ha h0 hh0 h1 hh1 x0 hx0 x1 hx1
  have hkq0 := restartFourQOffDiagonalKernelAlpha01_raw
    q hq' a ha h0 hh0 h1 hh1 x0 hx0 x1 hx1
  have hkp : restartFourPReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic
      q a h0 h1 x1 x0 ∈
        Icc (315502 / 100000 : ℝ) (315503 / 100000 : ℝ) := by
    rw [← restartFourPReducedKernelOffDiagonalSyntheticAlphaDeriv_swap
      q a h0 h1 x0 x1]
    exact hkp0
  have hkq : restartFourQReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic
      q a h0 h1 x1 x0 ∈
        Icc (-257730 / 100000 : ℝ) (-257728 / 100000 : ℝ) := by
    rw [← restartFourQReducedKernelOffDiagonalSyntheticAlphaDeriv_swap
      q a h0 h1 x0 x1]
    exact hkq0
  simpa [a, h0, h1, x0, x1] using
    restartFourTangentRateAlpha01_fromKernelCells_raw
      hq' ha hh0 hh1 hx0 hx1 hkp hkq

theorem restartFourTangentRateAlpha10_fromKernelCells_certified
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourTangentRateOffDiagonalAlphaFromKernelCellsArithmetic q
        (restartFourCriticalAlpha hb q)
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q 0)
        (restartFourExternalScalar q 1)
        (restartFourPReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic q
          (restartFourCriticalAlpha hb q)
          (restartFourMinusRootBranch q 2)
          (restartFourMinusRootBranch q 5)
          (restartFourExternalScalar q 0)
          (restartFourExternalScalar q 1))
        (restartFourQReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic q
          (restartFourCriticalAlpha hb q)
          (restartFourMinusRootBranch q 2)
          (restartFourMinusRootBranch q 5)
          (restartFourExternalScalar q 0)
          (restartFourExternalScalar q 1)) ∈
      Icc (311465 : ℝ) (311470 : ℝ) := by
  let a := restartFourCriticalAlpha hb q
  let h0 := restartFourMinusRootBranch q 2
  let h1 := restartFourMinusRootBranch q 5
  let x0 := restartFourExternalScalar q 0
  let x1 := restartFourExternalScalar q 1
  have hq' : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ) := by
    simpa [restartFourQInterval] using hq
  have ha0 : a ∈ restartFourAlphaInterval := by
    simpa [a] using (restartFourCriticalAlpha_spec hb hq).1
  have ha : a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ) := by
    simpa [restartFourAlphaInterval] using ha0
  have hh0 := restartFourCritical_removedZero_mem hq
  have hh1 := restartFourCritical_removedOne_mem hq
  have hx0 := restartFourCritical_externalZero_mem hq
  have hx1 := restartFourCritical_externalOne_mem hq
  have hkp := restartFourPOffDiagonalKernelAlpha01_raw
    q hq' a ha h0 hh0 h1 hh1 x0 hx0 x1 hx1
  have hkq := restartFourQOffDiagonalKernelAlpha01_raw
    q hq' a ha h0 hh0 h1 hh1 x0 hx0 x1 hx1
  simpa [a, h0, h1, x0, x1] using
    restartFourTangentRateAlpha10_fromKernelCells_raw
      hq' ha hh0 hh1 hx0 hx1 hkp hkq

theorem restartFourTangentRateAlpha11_fromKernelCells_certified
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourTangentRateDiagonalAlphaFromKernelCellsArithmetic q
        (restartFourCriticalAlpha hb q)
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q 1)
        (restartFourPReducedKernelDiagonalSyntheticAlphaDerivArithmetic q
          (restartFourCriticalAlpha hb q)
          (restartFourMinusRootBranch q 2)
          (restartFourMinusRootBranch q 5)
          (restartFourExternalScalar q 1))
        (restartFourQReducedKernelDiagonalSyntheticAlphaDerivArithmetic q
          (restartFourCriticalAlpha hb q)
          (restartFourMinusRootBranch q 2)
          (restartFourMinusRootBranch q 5)
          (restartFourExternalScalar q 1)) ∈
      Icc (2049 / 1000 : ℝ) (2051 / 1000 : ℝ) := by
  let a := restartFourCriticalAlpha hb q
  let h0 := restartFourMinusRootBranch q 2
  let h1 := restartFourMinusRootBranch q 5
  let x1 := restartFourExternalScalar q 1
  have hq' : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ) := by
    simpa [restartFourQInterval] using hq
  have ha0 : a ∈ restartFourAlphaInterval := by
    simpa [a] using (restartFourCriticalAlpha_spec hb hq).1
  have ha : a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ) := by
    simpa [restartFourAlphaInterval] using ha0
  have hh0 := restartFourCritical_removedZero_mem hq
  have hh1 := restartFourCritical_removedOne_mem hq
  have hx1 := restartFourCritical_externalOne_mem hq
  have hkp := restartFourPDiagonalKernelAlpha1_raw
    q hq' a ha h0 hh0 h1 hh1 x1 hx1
  have hkq := restartFourQDiagonalKernelAlpha1_raw
    q hq' a ha h0 hh0 h1 hh1 x1 hx1
  simpa [a, h0, h1, x1] using
    restartFourTangentRateAlpha11_fromKernelCells_raw
      hq' ha hh0 hh1 hx1 hkp hkq

end


end ProofProject
