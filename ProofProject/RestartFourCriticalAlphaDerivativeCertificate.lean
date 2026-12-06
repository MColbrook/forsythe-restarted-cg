module

public import ProofProject.RestartFourCriticalRateCertificate
public import ProofProject.RestartFourCriticalAlphaDerivative

@[expose] public section


/-!
# Kernel certificate for the restart-four alpha derivative

The four first-jet cells are certified separately on the reduced five-variable
box.  Their enclosures are then composed algebraically with the already
certified value cells.
-/

namespace ProofProject

noncomputable section

open Set

macro "restart_four_alpha_deriv_cell_certificate" : tactic =>
  `(tactic| simp only [restartFourNumeratorPlusAlphaDeriv,
      restartFourPScaledKernelAlphaDeriv,
      restartFourQScaledKernelPlusAlphaDeriv,
      restartFourDirectNormalPlusAlphaDeriv,
      restartFourDirectNormalPlusArithmetic,
      restartFourReducedBaseAlphaDeriv,
      restartFourDeltaQuotientAlphaDeriv,
      restartFourDeltaQuotientArithmetic,
      restartFourDeltaPlusArithmetic,
      restartFourPArithmeticDeriv,
      restartFourQArithmeticDeriv,
      restartFourPArithmeticValue,
      restartFourQArithmeticValue,
      restartFourC] <;>
    (set_option leancert.trust "kernel" in checked_multivariate_mem))

theorem restartFourCritical_alphaDeriv_numerator00_raw :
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
    ∀ x ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    restartFourNumeratorPlusAlphaDeriv q a h0 h1 x 0 ∈
      Icc (-1898934 : ℝ) (-1898703 : ℝ) := by
  restart_four_alpha_deriv_cell_certificate

theorem restartFourCritical_alphaDeriv_numerator01_raw :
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
    ∀ x ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    restartFourNumeratorPlusAlphaDeriv q a h0 h1 x 1 ∈
      Icc (4245837 : ℝ) (4245883 : ℝ) := by
  restart_four_alpha_deriv_cell_certificate

theorem restartFourCritical_alphaDeriv_numerator10_raw :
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
    ∀ x ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    restartFourNumeratorPlusAlphaDeriv q a h0 h1 x 0 ∈
      Icc (76317 / 1000 : ℝ) (76341 / 1000 : ℝ) := by
  restart_four_alpha_deriv_cell_certificate

theorem restartFourCritical_alphaDeriv_numerator11_raw :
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
    ∀ x ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    restartFourNumeratorPlusAlphaDeriv q a h0 h1 x 1 ∈
      Icc (-42342 / 1000 : ℝ) (-42329 / 1000 : ℝ) := by
  restart_four_alpha_deriv_cell_certificate

macro "restart_four_delta_quotient_certificate" : tactic =>
  `(tactic| simp only [restartFourDeltaQuotientArithmetic,
      restartFourPArithmeticValue, restartFourQArithmeticValue,
      restartFourC] <;>
    (set_option leancert.trust "kernel" in checked_multivariate_mem))

theorem restartFourCritical_alphaDeriv_d0_raw :
    ∀ q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    restartFourDeltaQuotientArithmetic q h0 h1 0 ∈
      Icc (-19169406 / 1000000 : ℝ) (-19169405 / 1000000 : ℝ) := by
  restart_four_delta_quotient_certificate

theorem restartFourCritical_alphaDeriv_d1_raw :
    ∀ q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    restartFourDeltaQuotientArithmetic q h0 h1 1 ∈
      Icc (27898139 / 1000000 : ℝ) (27898141 / 1000000 : ℝ) := by
  restart_four_delta_quotient_certificate

theorem restartFourCritical_alphaDeriv_dx0_raw :
    ∀ h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x0 ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    restartFourDeltaPlusArithmetic h0 h1 x0 ∈
      Icc (-341734 / 1000000 : ℝ) (-341732 / 1000000 : ℝ) := by
  simp only [restartFourDeltaPlusArithmetic, restartFourC]
  set_option leancert.trust "kernel" in checked_multivariate_mem

theorem restartFourCritical_alphaDeriv_dx1_raw :
    ∀ h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x1 ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    restartFourDeltaPlusArithmetic h0 h1 x1 ∈
      Icc (-226601 / 1000000 : ℝ) (-226599 / 1000000 : ℝ) := by
  simp only [restartFourDeltaPlusArithmetic, restartFourC]
  set_option leancert.trust "kernel" in checked_multivariate_mem

macro "restart_four_normal_jet_certificate" : tactic =>
  `(tactic| simp only [restartFourDirectNormalPlusArithmetic,
      restartFourDirectNormalPlusAlphaDeriv,
      restartFourPArithmeticDeriv, restartFourQArithmeticDeriv,
      restartFourPArithmeticValue, restartFourQArithmeticValue,
      restartFourC] <;>
    (set_option leancert.trust "kernel" in checked_multivariate_mem))

theorem restartFourCritical_alphaDeriv_normal0_raw :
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
      Icc (-664658 / 1000 : ℝ) (-664656 / 1000 : ℝ) := by
  restart_four_normal_jet_certificate

theorem restartFourCritical_alphaDeriv_normal1_raw :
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
      Icc (77 / 1000 : ℝ) (78 / 1000 : ℝ) := by
  restart_four_normal_jet_certificate

theorem restartFourCritical_alphaDeriv_dnormal0_raw :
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
      Icc (559934 / 1000 : ℝ) (559937 / 1000 : ℝ) := by
  restart_four_normal_jet_certificate

theorem restartFourCritical_alphaDeriv_dnormal1_raw :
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
      Icc (198 / 1000 : ℝ) (199 / 1000 : ℝ) := by
  restart_four_normal_jet_certificate

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
private theorem restartFourCritical_alphaDeriv_fromScalarCells_raw :
    ∀ x0 ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    ∀ x1 ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    ∀ d0 ∈ Icc (-19169406 / 1000000 : ℝ) (-19169405 / 1000000 : ℝ),
    ∀ d1 ∈ Icc (27898139 / 1000000 : ℝ) (27898141 / 1000000 : ℝ),
    ∀ dx0 ∈ Icc (-341734 / 1000000 : ℝ) (-341732 / 1000000 : ℝ),
    ∀ dx1 ∈ Icc (-226601 / 1000000 : ℝ) (-226599 / 1000000 : ℝ),
    ∀ normal0 ∈ Icc (-664658 / 1000 : ℝ) (-664656 / 1000 : ℝ),
    ∀ normal1 ∈ Icc (77 / 1000 : ℝ) (78 / 1000 : ℝ),
    ∀ dnormal0 ∈ Icc (559934 / 1000 : ℝ) (559937 / 1000 : ℝ),
    ∀ dnormal1 ∈ Icc (198 / 1000 : ℝ) (199 / 1000 : ℝ),
    ∀ n00 ∈ Icc (-2294536 : ℝ) (-2294505 : ℝ),
    ∀ n01 ∈ Icc (5152329 : ℝ) (5152339 : ℝ),
    ∀ n10 ∈ Icc (-158246 / 1000 : ℝ) (-158242 / 1000 : ℝ),
    ∀ n11 ∈ Icc (75136 / 1000 : ℝ) (75139 / 1000 : ℝ),
    ∀ dn00 ∈ Icc (-1898934 : ℝ) (-1898703 : ℝ),
    ∀ dn01 ∈ Icc (4245837 : ℝ) (4245883 : ℝ),
    ∀ dn10 ∈ Icc (76317 / 1000 : ℝ) (76341 / 1000 : ℝ),
    ∀ dn11 ∈ Icc (-42342 / 1000 : ℝ) (-42329 / 1000 : ℝ),
    restartFourResidualAlphaDerivFromScalarCellsArithmetic x0 x1
      d0 d1 dx0 dx1 normal0 normal1 dnormal0 dnormal1
      n00 n01 n10 n11 dn00 dn01 dn10 dn11 ≤ (-150000 : ℚ) := by
  simp only [restartFourResidualAlphaDerivFromScalarCellsArithmetic,
    restartFourEndpointLinearArithmetic, restartFourC]
  checked_multivariate_bound (trust := kernel)

theorem restartFourCritical_alphaDeriv_plus_certified
    {q a h0 h1 x0 x1 : ℝ}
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
      (117645449247759 / 53687091200000 : ℝ)) :
    restartFourResidualFromCellsAlphaDerivArithmetic q a h0 h1 x0 x1
      (restartFourNumeratorPlusArithmetic q a h0 h1 x0 0)
      (restartFourNumeratorPlusArithmetic q a h0 h1 x0 1)
      (restartFourNumeratorPlusArithmetic q a h0 h1 x1 0)
      (restartFourNumeratorPlusArithmetic q a h0 h1 x1 1)
      (restartFourNumeratorPlusAlphaDeriv q a h0 h1 x0 0)
      (restartFourNumeratorPlusAlphaDeriv q a h0 h1 x0 1)
      (restartFourNumeratorPlusAlphaDeriv q a h0 h1 x1 0)
      (restartFourNumeratorPlusAlphaDeriv q a h0 h1 x1 1) ≤
        (-150000 : ℚ) := by
  rw [restartFourResidualFromCellsAlphaDeriv_eq_scalarCells]
  exact restartFourCritical_alphaDeriv_fromScalarCells_raw
    x0 hx0 x1 hx1
    _ (restartFourCritical_alphaDeriv_d0_raw q hq h0 hh0 h1 hh1)
    _ (restartFourCritical_alphaDeriv_d1_raw q hq h0 hh0 h1 hh1)
    _ (restartFourCritical_alphaDeriv_dx0_raw h0 hh0 h1 hh1 x0 hx0)
    _ (restartFourCritical_alphaDeriv_dx1_raw h0 hh0 h1 hh1 x1 hx1)
    _ (restartFourCritical_alphaDeriv_normal0_raw q hq a ha x0 hx0)
    _ (restartFourCritical_alphaDeriv_normal1_raw q hq a ha x1 hx1)
    _ (restartFourCritical_alphaDeriv_dnormal0_raw q hq a ha x0 hx0)
    _ (restartFourCritical_alphaDeriv_dnormal1_raw q hq a ha x1 hx1)
    _ (restartFourCritical_rate_numerator00_raw q hq a ha h0 hh0 h1 hh1 x0 hx0)
    _ (restartFourCritical_rate_numerator01_raw q hq a ha h0 hh0 h1 hh1 x0 hx0)
    _ (restartFourCritical_rate_numerator10_raw q hq a ha h0 hh0 h1 hh1 x1 hx1)
    _ (restartFourCritical_rate_numerator11_raw q hq a ha h0 hh0 h1 hh1 x1 hx1)
    _ (restartFourCritical_alphaDeriv_numerator00_raw q hq a ha h0 hh0 h1 hh1 x0 hx0)
    _ (restartFourCritical_alphaDeriv_numerator01_raw q hq a ha h0 hh0 h1 hh1 x0 hx0)
    _ (restartFourCritical_alphaDeriv_numerator10_raw q hq a ha h0 hh0 h1 hh1 x1 hx1)
    _ (restartFourCritical_alphaDeriv_numerator11_raw q hq a ha h0 hh0 h1 hh1 x1 hx1)

theorem restartFourCritical_alphaDeriv_certified
    (q : ℝ) (hq : q ∈ restartFourQInterval)
    (a : ℝ) (ha : a ∈ restartFourAlphaInterval) :
    deriv (fun x ↦ restartFourCriticalResidual q x) a < 0 := by
  let h0 := restartFourMinusRootBranch q 2
  let h1 := restartFourMinusRootBranch q 5
  let x0 := restartFourExternalScalar q 0
  let x1 := restartFourExternalScalar q 1
  have hh0 := restartFourCritical_removedZero_mem hq
  have hh1 := restartFourCritical_removedOne_mem hq
  have hx0 := restartFourCritical_externalZero_mem hq
  have hx1 := restartFourCritical_externalOne_mem hq
  have hq' : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ) := by
    simpa [restartFourQInterval] using hq
  have ha' : a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ) := by
    simpa [restartFourAlphaInterval] using ha
  have hden : (a - h0) * (a - h1) ≠ 0 := by
    apply mul_ne_zero <;> apply sub_ne_zero.mpr
    · dsimp [h0]
      norm_num [restartFourAlphaInterval] at ha hh0 ⊢
      linarith
    · dsimp [h1]
      norm_num [restartFourAlphaInterval] at ha hh1 ⊢
      linarith
  have hpa := restartFourPArithmetic_alpha_ne_zero ha
  have hqa := restartFourQArithmetic_alpha_ne_zero hq ha
  have hx0a : x0 ≠ a := by
    exact restartFourExternalScalar_ne_alpha hq ha 0
  have hx1a : x1 ≠ a := by
    exact restartFourExternalScalar_ne_alpha hq ha 1
  have hzeroa : (0 : ℝ) ≠ a := by
    norm_num [restartFourAlphaInterval] at ha ⊢
    linarith
  have honea : (1 : ℝ) ≠ a := by
    norm_num [restartFourAlphaInterval] at ha ⊢
    linarith
  let D := restartFourResidualFromCellsAlphaDerivArithmetic q a h0 h1 x0 x1
      (restartFourNumeratorPlusArithmetic q a h0 h1 x0 0)
      (restartFourNumeratorPlusArithmetic q a h0 h1 x0 1)
      (restartFourNumeratorPlusArithmetic q a h0 h1 x1 0)
      (restartFourNumeratorPlusArithmetic q a h0 h1 x1 1)
      (restartFourNumeratorPlusAlphaDeriv q a h0 h1 x0 0)
      (restartFourNumeratorPlusAlphaDeriv q a h0 h1 x0 1)
      (restartFourNumeratorPlusAlphaDeriv q a h0 h1 x1 0)
      (restartFourNumeratorPlusAlphaDeriv q a h0 h1 x1 1)
  have hred : HasDerivAt
      (fun t ↦ restartFourResidualReducedArithmetic q t h0 h1 x0 x1)
      D a := by
    exact restartFourResidualReducedArithmetic_hasDerivAt
      hden hpa hqa hx0a hx1a hzeroa honea
  have hplus : HasDerivAt
      (fun t ↦ restartFourResidualPlusArithmetic q t h0 h1 x0 x1)
      D a := by
    refine hred.congr_of_eventuallyEq ?_
    filter_upwards [] with t
    exact restartFourResidualPlus_eq_reducedArithmetic q t h0 h1 x0 x1
  have hactual : HasDerivAt (fun t ↦ restartFourCriticalResidual q t)
      (deriv (fun t ↦ restartFourCriticalResidual q t) a) a := by
    have hp : AnalyticAt ℝ (fun t : ℝ ↦ (q, t)) a :=
      analyticAt_const.prod analyticAt_id
    exact ((restartFourCriticalResidual_analyticOnNhd (q, a) ⟨hq, ha⟩).comp hp)
      |>.differentiableAt.hasDerivAt
  have hplusActual : HasDerivWithinAt
      (fun t ↦ restartFourCriticalResidual q t) D
      restartFourAlphaInterval a := by
    refine hplus.hasDerivWithinAt.congr_of_mem ?_ ha
    intro t ht
    exact restartFourCriticalResidual_eq_plusArithmetic hq ht
  have hud : UniqueDiffOn ℝ restartFourAlphaInterval := by
    change UniqueDiffOn ℝ (Icc (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ))
    exact uniqueDiffOn_Icc (by norm_num)
  have hlinear := hud.eq ha hactual.hasDerivWithinAt hplusActual
  have hderiv : deriv (fun t ↦ restartFourCriticalResidual q t) a = D := by
    have := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hlinear
    simpa using this
  have hbound : D ≤ (-150000 : ℚ) := by
    exact restartFourCritical_alphaDeriv_plus_certified hq' ha' hh0 hh1 hx0 hx1
  rw [hderiv]
  exact lt_of_le_of_lt hbound (by norm_num)

end

end ProofProject
