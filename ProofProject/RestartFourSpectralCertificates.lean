module

public import ProofProject.RestartFourSpectralBridge

@[expose] public section


/-!
# Kernel certificates for the restart-four spectral coefficients

The tangent cells are evaluated through their shared endpoint-linear
brackets. This is the reduced DAG: it avoids both the broad
unfactored tangent expression and the dependency loss caused by enclosing
the two endpoint numerators separately. The five enclosures needed both here
and by the later Hopf discriminant calculation are certified once at the
stronger precision; the coarser interfaces below use exact interval inclusion.
-/

namespace ProofProject

noncomputable section

open Set

macro "restart_four_tangent_bracket_certificate" : tactic =>
  `(tactic| simp only [restartFourPReducedKernelDiagonalSyntheticArithmetic,
      restartFourQReducedKernelDiagonalSyntheticArithmetic,
      restartFourPReducedKernelOffDiagonalSyntheticArithmetic,
      restartFourQReducedKernelOffDiagonalSyntheticArithmetic,
      restartFourReducedBaseZDerivArithmetic, restartFourReducedBase,
      restartFourReducedKernel,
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
theorem restartFourPDiagonalKernel0_tight_raw :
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
    restartFourPReducedKernelDiagonalSyntheticArithmetic q a h0 h1 x0 ∈
      Icc (4239860 / 1000 : ℝ) (4239881 / 1000 : ℝ) := by
  restart_four_tangent_bracket_certificate

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem restartFourPDiagonalKernel0_raw :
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
    restartFourPReducedKernelDiagonalSyntheticArithmetic q a h0 h1 x0 ∈
      Icc (423986 / 100 : ℝ) (423989 / 100 : ℝ) := by
  intro q hq a ha h0 hh0 h1 hh1 x0 hx0
  have htight := restartFourPDiagonalKernel0_tight_raw q hq a ha h0 hh0 h1 hh1 x0 hx0
  exact Set.Icc_subset_Icc (by norm_num) (by norm_num) htight

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem restartFourQDiagonalKernel0_tight_raw :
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
    restartFourQReducedKernelDiagonalSyntheticArithmetic q a h0 h1 x0 ∈
      Icc (1997480 / 1000000 : ℝ) (1997483 / 1000000 : ℝ) := by
  restart_four_tangent_bracket_certificate

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem restartFourQDiagonalKernel0_raw :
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
    restartFourQReducedKernelDiagonalSyntheticArithmetic q a h0 h1 x0 ∈
      Icc (199748 / 100000 : ℝ) (199749 / 100000 : ℝ) := by
  intro q hq a ha h0 hh0 h1 hh1 x0 hx0
  have htight := restartFourQDiagonalKernel0_tight_raw q hq a ha h0 hh0 h1 hh1 x0 hx0
  exact Set.Icc_subset_Icc (by norm_num) (by norm_num) htight

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem restartFourPDiagonalKernel1_raw :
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
    restartFourPReducedKernelDiagonalSyntheticArithmetic q a h0 h1 x1 ∈
      Icc (199259 / 100000 : ℝ) (199260 / 100000 : ℝ) := by
  restart_four_tangent_bracket_certificate

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem restartFourQDiagonalKernel1_raw :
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
    restartFourQReducedKernelDiagonalSyntheticArithmetic q a h0 h1 x1 ∈
      Icc (38769 / 10 : ℝ) (38771 / 10 : ℝ) := by
  restart_four_tangent_bracket_certificate

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem restartFourPOffDiagonalKernel01_tight_raw :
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
    restartFourPReducedKernelOffDiagonalSyntheticArithmetic
        q a h0 h1 x0 x1 ∈
      Icc (4604696 / 1000000 : ℝ) (4604699 / 1000000 : ℝ) := by
  restart_four_tangent_bracket_certificate

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem restartFourPOffDiagonalKernel01_raw :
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
    restartFourPReducedKernelOffDiagonalSyntheticArithmetic
        q a h0 h1 x0 x1 ∈
      Icc (460469 / 100000 : ℝ) (460470 / 100000 : ℝ) := by
  intro q hq a ha h0 hh0 h1 hh1 x0 hx0 x1 hx1
  have htight := restartFourPOffDiagonalKernel01_tight_raw q hq a ha h0 hh0 h1 hh1 x0 hx0 x1 hx1
  exact Set.Icc_subset_Icc (by norm_num) (by norm_num) htight

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem restartFourQOffDiagonalKernel01_tight_raw :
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
    restartFourQReducedKernelOffDiagonalSyntheticArithmetic
        q a h0 h1 x0 x1 ∈
      Icc (6054329 / 1000000 : ℝ) (6054332 / 1000000 : ℝ) := by
  restart_four_tangent_bracket_certificate

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem restartFourQOffDiagonalKernel01_raw :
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
    restartFourQReducedKernelOffDiagonalSyntheticArithmetic
        q a h0 h1 x0 x1 ∈
      Icc (605432 / 100000 : ℝ) (605434 / 100000 : ℝ) := by
  intro q hq a ha h0 hh0 h1 hh1 x0 hx0 x1 hx1
  have htight := restartFourQOffDiagonalKernel01_tight_raw q hq a ha h0 hh0 h1 hh1 x0 hx0 x1 hx1
  exact Set.Icc_subset_Icc (by norm_num) (by norm_num) htight

macro "restart_four_bracket_from_cells_certificate" : tactic =>
  `(tactic| simp only [restartFourTangentBracketDiagonalFromCellsArithmetic,
      restartFourTangentBracketOffDiagonalFromCellsArithmetic,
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
      restartFourDirectNormalPlusArithmetic,
      restartFourDeltaPlusArithmetic,
      restartFourVCArithmetic,
      restartFourPArithmeticValue,
      restartFourQArithmeticValue,
      restartFourC] <;>
    (set_option leancert.trust "kernel" in checked_multivariate_mem))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem restartFourTangentBracket00_fromCells_raw :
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
    ∀ kp ∈ Icc (423986 / 100 : ℝ) (423989 / 100 : ℝ),
    ∀ kq ∈ Icc (199748 / 100000 : ℝ) (199749 / 100000 : ℝ),
    restartFourTangentBracketDiagonalFromCellsArithmetic
        q a h0 h1 x0 kp kq ∈ Icc (31788 : ℝ) (31790 : ℝ) := by
  restart_four_bracket_from_cells_certificate

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem restartFourTangentBracket11_tight_fromCells_raw :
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
    ∀ kp ∈ Icc (199259 / 100000 : ℝ) (199260 / 100000 : ℝ),
    ∀ kq ∈ Icc (38769 / 10 : ℝ) (38771 / 10 : ℝ),
    restartFourTangentBracketDiagonalFromCellsArithmetic
        q a h0 h1 x1 kp kq ∈ Icc (339 / 100 : ℝ) (341 / 100 : ℝ) := by
  restart_four_bracket_from_cells_certificate

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem restartFourTangentBracket11_fromCells_raw :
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
    ∀ kp ∈ Icc (199259 / 100000 : ℝ) (199260 / 100000 : ℝ),
    ∀ kq ∈ Icc (38769 / 10 : ℝ) (38771 / 10 : ℝ),
    restartFourTangentBracketDiagonalFromCellsArithmetic
        q a h0 h1 x1 kp kq ∈ Icc (3 : ℝ) (4 : ℝ) := by
  intro q hq a ha h0 hh0 h1 hh1 x1 hx1 kp hkp kq hkq
  have htight := restartFourTangentBracket11_tight_fromCells_raw q hq a ha h0 hh0 h1 hh1 x1 hx1 kp hkp kq hkq
  exact Set.Icc_subset_Icc (by norm_num) (by norm_num) htight

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem restartFourTangentBracket01_fromCells_raw :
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
    ∀ kp ∈ Icc (460469 / 100000 : ℝ) (460470 / 100000 : ℝ),
    ∀ kq ∈ Icc (605432 / 100000 : ℝ) (605434 / 100000 : ℝ),
    restartFourTangentBracketOffDiagonalFromCellsArithmetic
        q a h0 h1 x1 x0 kp kq ∈ Icc (-5 : ℝ) (-4 : ℝ) := by
  restart_four_bracket_from_cells_certificate

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem restartFourTangentBracket10_fromCells_raw :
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
    ∀ kp ∈ Icc (460469 / 100000 : ℝ) (460470 / 100000 : ℝ),
    ∀ kq ∈ Icc (605432 / 100000 : ℝ) (605434 / 100000 : ℝ),
    restartFourTangentBracketOffDiagonalFromCellsArithmetic
        q a h0 h1 x0 x1 kp kq ∈
      Icc (-38470 : ℝ) (-38465 : ℝ) := by
  restart_four_bracket_from_cells_certificate

end

end ProofProject
