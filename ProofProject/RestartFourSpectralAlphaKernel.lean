module

public import ProofProject.RestartFourSpectralTightCertificates

@[expose] public section


/-!
# Alpha derivatives of the reduced restart-four spectral kernels

The diagonal and off-diagonal kernel formulas expose the cancellation that
is hidden when the two endpoint numerators are differentiated separately.
Only first derivatives of the synthetic completion factor are required.
-/

namespace ProofProject

noncomputable section

open Set

def restartFourReducedBaseZAlphaDerivArithmetic
    (da dda ra dra dz ddz rz drz a z : ℝ) : ℝ :=
  let n := da / ra * rz - dz
  let nz := da / ra * drz - ddz
  let du := (dda * ra - da * dra) / ra ^ 2
  let dn := du * rz
  let dnz := du * drz
  let v := restartFourC * (z - a)
  let dv := -restartFourC
  let top := nz * v - n * restartFourC
  let dtop := dnz * v + nz * dv - dn * restartFourC
  (dtop * v ^ 2 - top * (2 * v * dv)) / (v ^ 2) ^ 2

def restartFourPReducedKernelDiagonalSyntheticAlphaDerivArithmetic
    (q a h0 h1 x : ℝ) : ℝ :=
  let da := restartFourDeltaSyntheticArithmetic q h0 h1 a
  let dda := restartFourDeltaSyntheticZDerivArithmetic q h0 h1 a
  let dx := restartFourDeltaPlusArithmetic h0 h1 x
  let ddx := restartFourDeltaSyntheticZDerivArithmetic q h0 h1 x
  let pa := restartFourPArithmeticValue a
  let dpa := restartFourPArithmeticDeriv a
  let px := restartFourPArithmeticValue x
  let dpx := restartFourPArithmeticDeriv x
  let dux := restartFourReducedBaseAlphaDeriv
    da dda pa dpa dx px a x
  let ddux := restartFourReducedBaseZAlphaDerivArithmetic
    da dda pa dpa dx ddx px dpx a x
  dux * dpx - ddux * px

def restartFourQReducedKernelDiagonalSyntheticAlphaDerivArithmetic
    (q a h0 h1 x : ℝ) : ℝ :=
  let da := restartFourDeltaSyntheticArithmetic q h0 h1 a
  let dda := restartFourDeltaSyntheticZDerivArithmetic q h0 h1 a
  let dx := restartFourDeltaPlusArithmetic h0 h1 x
  let ddx := restartFourDeltaSyntheticZDerivArithmetic q h0 h1 x
  let qa := restartFourQArithmeticValue q a
  let dqa := restartFourQArithmeticDeriv q a
  let qx := -restartFourC / restartFourPArithmeticValue x
  let dqx := restartFourQArithmeticDeriv q x
  let dux := restartFourReducedBaseAlphaDeriv
    da dda qa dqa dx qx a x
  let ddux := restartFourReducedBaseZAlphaDerivArithmetic
    da dda qa dqa dx ddx qx dqx a x
  dux * dqx - ddux * qx

def restartFourPReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic
    (q a h0 h1 x z : ℝ) : ℝ :=
  let da := restartFourDeltaSyntheticArithmetic q h0 h1 a
  let dda := restartFourDeltaSyntheticZDerivArithmetic q h0 h1 a
  let pa := restartFourPArithmeticValue a
  let dpa := restartFourPArithmeticDeriv a
  let dx := restartFourDeltaPlusArithmetic h0 h1 x
  let dz := restartFourDeltaPlusArithmetic h0 h1 z
  let px := restartFourPArithmeticValue x
  let pz := restartFourPArithmeticValue z
  let dbx := restartFourReducedBaseAlphaDeriv
    da dda pa dpa dx px a x
  let dbz := restartFourReducedBaseAlphaDeriv
    da dda pa dpa dz pz a z
  (dbz * px - dbx * pz) / (x - z)

def restartFourQReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic
    (q a h0 h1 x z : ℝ) : ℝ :=
  let da := restartFourDeltaSyntheticArithmetic q h0 h1 a
  let dda := restartFourDeltaSyntheticZDerivArithmetic q h0 h1 a
  let qa := restartFourQArithmeticValue q a
  let dqa := restartFourQArithmeticDeriv q a
  let dx := restartFourDeltaPlusArithmetic h0 h1 x
  let dz := restartFourDeltaPlusArithmetic h0 h1 z
  let qx := -restartFourC / restartFourPArithmeticValue x
  let qz := -restartFourC / restartFourPArithmeticValue z
  let dbx := restartFourReducedBaseAlphaDeriv
    da dda qa dqa dx qx a x
  let dbz := restartFourReducedBaseAlphaDeriv
    da dda qa dqa dz qz a z
  (dbz * qx - dbx * qz) / (x - z)

macro "restart_four_alpha_kernel_certificate" : tactic =>
  `(tactic| simp only [
      restartFourPReducedKernelDiagonalSyntheticAlphaDerivArithmetic,
      restartFourQReducedKernelDiagonalSyntheticAlphaDerivArithmetic,
      restartFourPReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic,
      restartFourQReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic,
      restartFourReducedBaseZAlphaDerivArithmetic,
      restartFourReducedBaseAlphaDeriv,
      restartFourDeltaSyntheticZDerivArithmetic,
      restartFourDeltaSyntheticArithmetic,
      restartFourFCoeff7, restartFourFCoeff6, restartFourFCoeff5,
      restartFourFCoeff4, restartFourFCoeff3, restartFourFCoeff2,
      restartFourFCoeff1, restartFourFCoeff0,
      restartFourQCoeff3, restartFourQCoeff2, restartFourQCoeff1,
      restartFourQCoeff0,
      restartFourPCoeff3, restartFourPCoeff2, restartFourPCoeff1,
      restartFourPCoeff0,
      restartFourQbarCoeff2, restartFourQbarCoeff1,
      restartFourQbarCoeff0,
      restartFourDeltaPlusArithmetic,
      restartFourPArithmeticDeriv,
      restartFourPArithmeticValue,
      restartFourQArithmeticDeriv,
      restartFourQArithmeticValue,
      restartFourC] <;>
    (set_option leancert.trust "kernel" in checked_multivariate_mem))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem restartFourPDiagonalKernelAlpha0_raw :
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
    restartFourPReducedKernelDiagonalSyntheticAlphaDerivArithmetic
        q a h0 h1 x0 ∈ Icc (344734 / 100 : ℝ) (344744 / 100 : ℝ) := by
  restart_four_alpha_kernel_certificate

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourQDiagonalKernelAlpha0_raw :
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
    restartFourQReducedKernelDiagonalSyntheticAlphaDerivArithmetic
        q a h0 h1 x0 ∈
      Icc (-76102 / 100000 : ℝ) (-76099 / 100000 : ℝ) := by
  restart_four_alpha_kernel_certificate

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem restartFourPOffDiagonalKernelAlpha01_raw :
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
    restartFourPReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic
        q a h0 h1 x0 x1 ∈
      Icc (315502 / 100000 : ℝ) (315503 / 100000 : ℝ) := by
  restart_four_alpha_kernel_certificate

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem restartFourQOffDiagonalKernelAlpha01_raw :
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
    restartFourQReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic
        q a h0 h1 x0 x1 ∈
      Icc (-257730 / 100000 : ℝ) (-257728 / 100000 : ℝ) := by
  restart_four_alpha_kernel_certificate

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem restartFourPDiagonalKernelAlpha1_raw :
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
    restartFourPReducedKernelDiagonalSyntheticAlphaDerivArithmetic
        q a h0 h1 x1 ∈ Icc (105159 / 100000 : ℝ) (105161 / 100000 : ℝ) := by
  restart_four_alpha_kernel_certificate

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem restartFourQDiagonalKernelAlpha1_raw :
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
    restartFourQReducedKernelDiagonalSyntheticAlphaDerivArithmetic
        q a h0 h1 x1 ∈ Icc (-159123 / 100 : ℝ) (-159078 / 100 : ℝ) := by
  restart_four_alpha_kernel_certificate

def restartFourDeltaRatioSyntheticAlphaDerivArithmetic
    (q a h0 h1 x : ℝ) : ℝ :=
  let da := restartFourDeltaSyntheticArithmetic q h0 h1 a
  let dda := restartFourDeltaSyntheticZDerivArithmetic q h0 h1 a
  let dx := restartFourDeltaPlusArithmetic h0 h1 x
  let num := dx - da
  let dnum := -dda
  let den := x - a
  let dden := -1
  (dnum * den - num * dden) / den ^ 2

def restartFourTangentRateDiagonalAlphaFromKernelCellsArithmetic
    (q a h0 h1 x dkp dkq : ℝ) : ℝ :=
  let px := restartFourPArithmeticValue x
  let rq := (restartFourDeltaPlusArithmetic h0 h1 x -
    restartFourDeltaSyntheticArithmetic q h0 h1 a) / (x - a)
  let drq := restartFourDeltaRatioSyntheticAlphaDerivArithmetic
    q a h0 h1 x
  let normal := restartFourDirectNormalPlusArithmetic q a x
  let dnormal := restartFourDirectNormalPlusAlphaDeriv q a x
  (-2 / restartFourC) *
    (4 * restartFourC * dkp + 4 * px ^ 2 * dkq -
      (dnormal * rq + normal * drq))

def restartFourTangentRateOffDiagonalAlphaFromKernelCellsArithmetic
    (q a h0 h1 x y dkp dkq : ℝ) : ℝ :=
  let px := restartFourPArithmeticValue x
  let py := restartFourPArithmeticValue y
  let rq := (restartFourDeltaPlusArithmetic h0 h1 y -
    restartFourDeltaSyntheticArithmetic q h0 h1 a) / (y - a)
  let drq := restartFourDeltaRatioSyntheticAlphaDerivArithmetic
    q a h0 h1 y
  let normal := restartFourDirectNormalPlusArithmetic q a x
  let dnormal := restartFourDirectNormalPlusAlphaDeriv q a x
  (-2 / restartFourC) *
    (4 * px * (restartFourC * dkp / py + py * dkq) -
      (dnormal * rq + normal * drq))

macro "restart_four_alpha_rate_from_kernel_cells_certificate" : tactic =>
  `(tactic| simp only [
      restartFourTangentRateDiagonalAlphaFromKernelCellsArithmetic,
      restartFourTangentRateOffDiagonalAlphaFromKernelCellsArithmetic,
      restartFourDeltaRatioSyntheticAlphaDerivArithmetic,
      restartFourDirectNormalPlusAlphaDeriv,
      restartFourDirectNormalPlusArithmetic,
      restartFourDeltaSyntheticZDerivArithmetic,
      restartFourDeltaSyntheticArithmetic,
      restartFourFCoeff7, restartFourFCoeff6, restartFourFCoeff5,
      restartFourFCoeff4, restartFourFCoeff3, restartFourFCoeff2,
      restartFourFCoeff1, restartFourFCoeff0,
      restartFourQCoeff3, restartFourQCoeff2, restartFourQCoeff1,
      restartFourQCoeff0,
      restartFourPCoeff3, restartFourPCoeff2, restartFourPCoeff1,
      restartFourPCoeff0,
      restartFourQbarCoeff2, restartFourQbarCoeff1,
      restartFourQbarCoeff0,
      restartFourDeltaPlusArithmetic,
      restartFourPArithmeticDeriv,
      restartFourPArithmeticValue,
      restartFourQArithmeticDeriv,
      restartFourQArithmeticValue,
      restartFourC] <;>
    (set_option leancert.trust "kernel" in checked_multivariate_mem))

end

end ProofProject
