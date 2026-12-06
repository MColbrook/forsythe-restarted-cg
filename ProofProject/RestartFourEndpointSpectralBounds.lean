module

public import ProofProject.RestartFourEndpointSpectralCells
public import ProofProject.RestartFourEndpointNormalCells
public import ProofProject.RestartFourEndpointKappaCell
public import ProofProject.RestartFourEndpointEllCells

@[expose] public section


/-!
# Spectral-cell bounds on the actual left critical branch

This module is the exact bridge from the small endpoint LeanCert leaves to the
reduced spectral formula.  No new numerical evaluation occurs here.
-/

namespace ProofProject

noncomputable section

open Set

private lemma restartFourLeft_alpha_interior
    (hb : RestartFourCriticalAlphaBounds) :
    restartFourCriticalAlpha hb restartFourQLowerEndpoint ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint :=
  restartFourCriticalAlpha_mem_interior hb restartFourQLowerEndpoint_mem

private lemma restartFourLeft_pAlphaOff_swap
    (q a h0 h1 x z : ℝ) :
    restartFourPReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic
        q a h0 h1 x z =
      restartFourPReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic
        q a h0 h1 z x := by
  simp only [restartFourPReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic]
  rw [show z - x = -(x - z) by ring, div_neg]
  ring

private lemma restartFourLeft_qAlphaOff_swap
    (q a h0 h1 x z : ℝ) :
    restartFourQReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic
        q a h0 h1 x z =
      restartFourQReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic
        q a h0 h1 z x := by
  simp only [restartFourQReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic]
  rw [show z - x = -(x - z) by ring, div_neg]
  ring

theorem restartFourLeft_normal0_certified
    (hb : RestartFourCriticalAlphaBounds) :
    restartFourDirectNormalPlusArithmetic restartFourQLowerEndpoint
        (restartFourCriticalAlpha hb restartFourQLowerEndpoint)
        (restartFourExternalScalar restartFourQLowerEndpoint 0) ∈
      Icc (-664.6572048908460 : ℝ) (-664.6572048908457 : ℝ) :=
  restartFourLeft_normal0_raw
    _ (restartFourCriticalAlpha_left_mem_tight hb)
    _ restartFourLeft_externalZero_mem_tight

theorem restartFourLeft_normal1_certified
    (hb : RestartFourCriticalAlphaBounds) :
    restartFourDirectNormalPlusArithmetic restartFourQLowerEndpoint
        (restartFourCriticalAlpha hb restartFourQLowerEndpoint)
        (restartFourExternalScalar restartFourQLowerEndpoint 1) ∈
      Icc (0.0770325095801181 : ℝ) (0.0770325095801184 : ℝ) :=
  restartFourLeft_normal1_raw
    _ (restartFourCriticalAlpha_left_mem_tight hb)
    _ restartFourLeft_externalOne_mem_tight

theorem restartFourLeft_normalAlpha0_certified
    (hb : RestartFourCriticalAlphaBounds) :
    restartFourDirectNormalPlusAlphaDeriv restartFourQLowerEndpoint
        (restartFourCriticalAlpha hb restartFourQLowerEndpoint)
        (restartFourExternalScalar restartFourQLowerEndpoint 0) ∈
      Icc (559.9357547912670 : ℝ) (559.9357547912680 : ℝ) :=
  restartFourLeft_normalAlpha0_raw
    _ (restartFourCriticalAlpha_left_mem_tight hb)
    _ restartFourLeft_externalZero_mem_tight

theorem restartFourLeft_normalAlpha1_certified
    (hb : RestartFourCriticalAlphaBounds) :
    restartFourDirectNormalPlusAlphaDeriv restartFourQLowerEndpoint
        (restartFourCriticalAlpha hb restartFourQLowerEndpoint)
        (restartFourExternalScalar restartFourQLowerEndpoint 1) ∈
      Icc (0.1982059566926241 : ℝ) (0.1982059566926245 : ℝ) :=
  restartFourLeft_normalAlpha1_raw
    _ (restartFourCriticalAlpha_left_mem_tight hb)
    _ restartFourLeft_externalOne_mem_tight

theorem restartFourLeft_tangent00_certified
    (hb : RestartFourCriticalAlphaBounds) :
    restartFourTangentRatePlusArithmetic restartFourQLowerEndpoint
        (restartFourCriticalAlpha hb restartFourQLowerEndpoint)
        (restartFourMinusRootBranch restartFourQLowerEndpoint 2)
        (restartFourMinusRootBranch restartFourQLowerEndpoint 5)
        (restartFourExternalScalar restartFourQLowerEndpoint 0)
        (restartFourExternalScalar restartFourQLowerEndpoint 0)
        (restartFourDeltaPlusArithmetic
          (restartFourMinusRootBranch restartFourQLowerEndpoint 2)
          (restartFourMinusRootBranch restartFourQLowerEndpoint 5)
          (restartFourExternalScalar restartFourQLowerEndpoint 0)) ∈
      Icc (-202764.0688260586834773 : ℝ)
        (-202764.0688260585574919 : ℝ) := by
  rw [restartFourTangentRatePlus_eq_bracketReducedArithmetic]
  rw [← restartFourTangentBracketDiagonalSynthetic_eq_reduced
    restartFourQLowerEndpoint_mem
    (restartFourCriticalAlpha_spec hb restartFourQLowerEndpoint_mem).1 0]
  exact restartFourLeft_tangentRate00_raw
    _ (restartFourCriticalAlpha_left_mem_tight hb)
    _ restartFourLeft_removedZero_mem_tight
    _ restartFourLeft_removedOne_mem_tight
    _ restartFourLeft_externalZero_mem_tight

theorem restartFourLeft_tangent01_certified
    (hb : RestartFourCriticalAlphaBounds) :
    restartFourTangentRatePlusArithmetic restartFourQLowerEndpoint
        (restartFourCriticalAlpha hb restartFourQLowerEndpoint)
        (restartFourMinusRootBranch restartFourQLowerEndpoint 2)
        (restartFourMinusRootBranch restartFourQLowerEndpoint 5)
        (restartFourExternalScalar restartFourQLowerEndpoint 1)
        (restartFourExternalScalar restartFourQLowerEndpoint 0)
        (restartFourDeltaPlusArithmetic
          (restartFourMinusRootBranch restartFourQLowerEndpoint 2)
          (restartFourMinusRootBranch restartFourQLowerEndpoint 5)
          (restartFourExternalScalar restartFourQLowerEndpoint 0)) ∈
      Icc (30.252230487522805 : ℝ) (30.252230487522824 : ℝ) := by
  rw [restartFourTangentRatePlus_eq_bracketReducedArithmetic]
  rw [← restartFourTangentBracketOffDiagonalSynthetic_eq_reduced
    restartFourQLowerEndpoint_mem
    (restartFourCriticalAlpha_spec hb restartFourQLowerEndpoint_mem).1
    (g := (1 : Fin 2)) (h := (0 : Fin 2)) (by decide)]
  exact restartFourLeft_tangentRate01_raw
    _ (restartFourCriticalAlpha_left_mem_tight hb)
    _ restartFourLeft_removedZero_mem_tight
    _ restartFourLeft_removedOne_mem_tight
    _ restartFourLeft_externalZero_mem_tight
    _ restartFourLeft_externalOne_mem_tight

theorem restartFourLeft_tangent10_certified
    (hb : RestartFourCriticalAlphaBounds) :
    restartFourTangentRatePlusArithmetic restartFourQLowerEndpoint
        (restartFourCriticalAlpha hb restartFourQLowerEndpoint)
        (restartFourMinusRootBranch restartFourQLowerEndpoint 2)
        (restartFourMinusRootBranch restartFourQLowerEndpoint 5)
        (restartFourExternalScalar restartFourQLowerEndpoint 0)
        (restartFourExternalScalar restartFourQLowerEndpoint 1)
        (restartFourDeltaPlusArithmetic
          (restartFourMinusRootBranch restartFourQLowerEndpoint 2)
          (restartFourMinusRootBranch restartFourQLowerEndpoint 5)
          (restartFourExternalScalar restartFourQLowerEndpoint 1)) ∈
      Icc (245367.2076813542 : ℝ) (245367.2076813546 : ℝ) := by
  rw [restartFourTangentRatePlus_eq_bracketReducedArithmetic]
  rw [← restartFourTangentBracketOffDiagonalSynthetic_eq_reduced
    restartFourQLowerEndpoint_mem
    (restartFourCriticalAlpha_spec hb restartFourQLowerEndpoint_mem).1
    (g := (0 : Fin 2)) (h := (1 : Fin 2)) (by decide)]
  exact restartFourLeft_tangentRate10_raw
    _ (restartFourCriticalAlpha_left_mem_tight hb)
    _ restartFourLeft_removedZero_mem_tight
    _ restartFourLeft_removedOne_mem_tight
    _ restartFourLeft_externalZero_mem_tight
    _ restartFourLeft_externalOne_mem_tight

theorem restartFourLeft_tangent11_certified
    (hb : RestartFourCriticalAlphaBounds) :
    restartFourTangentRatePlusArithmetic restartFourQLowerEndpoint
        (restartFourCriticalAlpha hb restartFourQLowerEndpoint)
        (restartFourMinusRootBranch restartFourQLowerEndpoint 2)
        (restartFourMinusRootBranch restartFourQLowerEndpoint 5)
        (restartFourExternalScalar restartFourQLowerEndpoint 1)
        (restartFourExternalScalar restartFourQLowerEndpoint 1)
        (restartFourDeltaPlusArithmetic
          (restartFourMinusRootBranch restartFourQLowerEndpoint 2)
          (restartFourMinusRootBranch restartFourQLowerEndpoint 5)
          (restartFourExternalScalar restartFourQLowerEndpoint 1)) ∈
      Icc (-21.6853346162471 : ℝ) (-21.6853346162467 : ℝ) := by
  rw [restartFourTangentRatePlus_eq_bracketReducedArithmetic]
  rw [← restartFourTangentBracketDiagonalSynthetic_eq_reduced
    restartFourQLowerEndpoint_mem
    (restartFourCriticalAlpha_spec hb restartFourQLowerEndpoint_mem).1 1]
  exact restartFourLeft_tangentRate11_raw
    _ (restartFourCriticalAlpha_left_mem_tight hb)
    _ restartFourLeft_removedZero_mem_tight
    _ restartFourLeft_removedOne_mem_tight
    _ restartFourLeft_externalOne_mem_tight

private lemma restartFourLeft_alphaOff_p10
    (hb : RestartFourCriticalAlphaBounds) :
    restartFourPReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic
        restartFourQLowerEndpoint
        (restartFourCriticalAlpha hb restartFourQLowerEndpoint)
        (restartFourMinusRootBranch restartFourQLowerEndpoint 2)
        (restartFourMinusRootBranch restartFourQLowerEndpoint 5)
        (restartFourExternalScalar restartFourQLowerEndpoint 1)
        (restartFourExternalScalar restartFourQLowerEndpoint 0) ∈
      Icc (3.15502541036248 : ℝ) (3.15502541036252 : ℝ) := by
  rw [restartFourLeft_pAlphaOff_swap]
  exact restartFourLeft_pOffDiagonalAlpha_raw
    _ (restartFourCriticalAlpha_left_mem_tight hb)
    _ restartFourLeft_removedZero_mem_tight
    _ restartFourLeft_removedOne_mem_tight
    _ restartFourLeft_externalZero_mem_tight
    _ restartFourLeft_externalOne_mem_tight

private lemma restartFourLeft_alphaOff_q10
    (hb : RestartFourCriticalAlphaBounds) :
    restartFourQReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic
        restartFourQLowerEndpoint
        (restartFourCriticalAlpha hb restartFourQLowerEndpoint)
        (restartFourMinusRootBranch restartFourQLowerEndpoint 2)
        (restartFourMinusRootBranch restartFourQLowerEndpoint 5)
        (restartFourExternalScalar restartFourQLowerEndpoint 1)
        (restartFourExternalScalar restartFourQLowerEndpoint 0) ∈
      Icc (-2.5772891624930399 : ℝ) (-2.5772891624930362 : ℝ) := by
  rw [restartFourLeft_qAlphaOff_swap]
  exact restartFourLeft_qOffDiagonalAlpha_raw
    _ (restartFourCriticalAlpha_left_mem_tight hb)
    _ restartFourLeft_removedZero_mem_tight
    _ restartFourLeft_removedOne_mem_tight
    _ restartFourLeft_externalZero_mem_tight
    _ restartFourLeft_externalOne_mem_tight

theorem restartFourLeft_tangentAlpha00_certified
    (hb : RestartFourCriticalAlphaBounds) :
    restartFourTangentRatePlusAlphaDerivArithmetic restartFourQLowerEndpoint
        (restartFourCriticalAlpha hb restartFourQLowerEndpoint)
        (restartFourMinusRootBranch restartFourQLowerEndpoint 2)
        (restartFourMinusRootBranch restartFourQLowerEndpoint 5)
        (restartFourExternalScalar restartFourQLowerEndpoint 0)
        (restartFourExternalScalar restartFourQLowerEndpoint 0)
        (restartFourDeltaPlusArithmetic
          (restartFourMinusRootBranch restartFourQLowerEndpoint 2)
          (restartFourMinusRootBranch restartFourQLowerEndpoint 5)
          (restartFourExternalScalar restartFourQLowerEndpoint 0)) ∈
      Icc (-54080.613022166 : ℝ) (-54080.613022163 : ℝ) := by
  rw [restartFourTangentRatePlusAlphaDeriv_eq_diagonalKernelCells
    restartFourQLowerEndpoint_mem (restartFourLeft_alpha_interior hb) 0]
  exact restartFourLeft_tangentRateAlpha00_fromCells_raw
    _ (restartFourCriticalAlpha_left_mem_tight hb)
    _ restartFourLeft_removedZero_mem_tight
    _ restartFourLeft_removedOne_mem_tight
    _ restartFourLeft_externalZero_mem_tight
    _ (restartFourLeft_pDiagonalAlpha0_raw
      _ (restartFourCriticalAlpha_left_mem_tight hb)
      _ restartFourLeft_removedZero_mem_tight
      _ restartFourLeft_removedOne_mem_tight
      _ restartFourLeft_externalZero_mem_tight)
    _ (restartFourLeft_qDiagonalAlpha0_raw
      _ (restartFourCriticalAlpha_left_mem_tight hb)
      _ restartFourLeft_removedZero_mem_tight
      _ restartFourLeft_removedOne_mem_tight
      _ restartFourLeft_externalZero_mem_tight)

theorem restartFourLeft_tangentAlpha01_certified
    (hb : RestartFourCriticalAlphaBounds) :
    restartFourTangentRatePlusAlphaDerivArithmetic restartFourQLowerEndpoint
        (restartFourCriticalAlpha hb restartFourQLowerEndpoint)
        (restartFourMinusRootBranch restartFourQLowerEndpoint 2)
        (restartFourMinusRootBranch restartFourQLowerEndpoint 5)
        (restartFourExternalScalar restartFourQLowerEndpoint 1)
        (restartFourExternalScalar restartFourQLowerEndpoint 0)
        (restartFourDeltaPlusArithmetic
          (restartFourMinusRootBranch restartFourQLowerEndpoint 2)
          (restartFourMinusRootBranch restartFourQLowerEndpoint 5)
          (restartFourExternalScalar restartFourQLowerEndpoint 0)) ∈
      Icc (-21.200651802194 : ℝ) (-21.200651802192 : ℝ) := by
  rw [restartFourTangentRatePlusAlphaDeriv_eq_offDiagonalKernelCells
    restartFourQLowerEndpoint_mem (restartFourLeft_alpha_interior hb)
    (g := (1 : Fin 2)) (h := (0 : Fin 2)) (by decide)]
  exact restartFourLeft_tangentRateAlpha01_fromCells_raw
    _ (restartFourCriticalAlpha_left_mem_tight hb)
    _ restartFourLeft_removedZero_mem_tight
    _ restartFourLeft_removedOne_mem_tight
    _ restartFourLeft_externalZero_mem_tight
    _ restartFourLeft_externalOne_mem_tight
    _ (restartFourLeft_alphaOff_p10 hb)
    _ (restartFourLeft_alphaOff_q10 hb)

theorem restartFourLeft_tangentAlpha10_certified
    (hb : RestartFourCriticalAlphaBounds) :
    restartFourTangentRatePlusAlphaDerivArithmetic restartFourQLowerEndpoint
        (restartFourCriticalAlpha hb restartFourQLowerEndpoint)
        (restartFourMinusRootBranch restartFourQLowerEndpoint 2)
        (restartFourMinusRootBranch restartFourQLowerEndpoint 5)
        (restartFourExternalScalar restartFourQLowerEndpoint 0)
        (restartFourExternalScalar restartFourQLowerEndpoint 1)
        (restartFourDeltaPlusArithmetic
          (restartFourMinusRootBranch restartFourQLowerEndpoint 2)
          (restartFourMinusRootBranch restartFourQLowerEndpoint 5)
          (restartFourExternalScalar restartFourQLowerEndpoint 1)) ∈
      Icc (311467.69820622 : ℝ) (311467.69820624 : ℝ) := by
  rw [restartFourTangentRatePlusAlphaDeriv_eq_offDiagonalKernelCells
    restartFourQLowerEndpoint_mem (restartFourLeft_alpha_interior hb)
    (g := (0 : Fin 2)) (h := (1 : Fin 2)) (by decide)]
  exact restartFourLeft_tangentRateAlpha10_fromCells_raw
    _ (restartFourCriticalAlpha_left_mem_tight hb)
    _ restartFourLeft_removedZero_mem_tight
    _ restartFourLeft_removedOne_mem_tight
    _ restartFourLeft_externalZero_mem_tight
    _ restartFourLeft_externalOne_mem_tight
    _ (restartFourLeft_pOffDiagonalAlpha_raw
      _ (restartFourCriticalAlpha_left_mem_tight hb)
      _ restartFourLeft_removedZero_mem_tight
      _ restartFourLeft_removedOne_mem_tight
      _ restartFourLeft_externalZero_mem_tight
      _ restartFourLeft_externalOne_mem_tight)
    _ (restartFourLeft_qOffDiagonalAlpha_raw
      _ (restartFourCriticalAlpha_left_mem_tight hb)
      _ restartFourLeft_removedZero_mem_tight
      _ restartFourLeft_removedOne_mem_tight
      _ restartFourLeft_externalZero_mem_tight
      _ restartFourLeft_externalOne_mem_tight)

theorem restartFourLeft_tangentAlpha11_certified
    (hb : RestartFourCriticalAlphaBounds) :
    restartFourTangentRatePlusAlphaDerivArithmetic restartFourQLowerEndpoint
        (restartFourCriticalAlpha hb restartFourQLowerEndpoint)
        (restartFourMinusRootBranch restartFourQLowerEndpoint 2)
        (restartFourMinusRootBranch restartFourQLowerEndpoint 5)
        (restartFourExternalScalar restartFourQLowerEndpoint 1)
        (restartFourExternalScalar restartFourQLowerEndpoint 1)
        (restartFourDeltaPlusArithmetic
          (restartFourMinusRootBranch restartFourQLowerEndpoint 2)
          (restartFourMinusRootBranch restartFourQLowerEndpoint 5)
          (restartFourExternalScalar restartFourQLowerEndpoint 1)) ∈
      Icc (2.04989805702 : ℝ) (2.04989805704 : ℝ) := by
  rw [restartFourTangentRatePlusAlphaDeriv_eq_diagonalKernelCells
    restartFourQLowerEndpoint_mem (restartFourLeft_alpha_interior hb) 1]
  exact restartFourLeft_tangentRateAlpha11_fromCells_raw
    _ (restartFourCriticalAlpha_left_mem_tight hb)
    _ restartFourLeft_removedZero_mem_tight
    _ restartFourLeft_removedOne_mem_tight
    _ restartFourLeft_externalOne_mem_tight
    _ (restartFourLeft_pDiagonalAlpha1_raw
      _ (restartFourCriticalAlpha_left_mem_tight hb)
      _ restartFourLeft_removedZero_mem_tight
      _ restartFourLeft_removedOne_mem_tight
      _ restartFourLeft_externalOne_mem_tight)
    _ (restartFourLeft_qDiagonalAlpha1_raw
      _ (restartFourCriticalAlpha_left_mem_tight hb)
      _ restartFourLeft_removedZero_mem_tight
      _ restartFourLeft_removedOne_mem_tight
      _ restartFourLeft_externalOne_mem_tight)

theorem restartFourLeft_kappa_certified
    (hb : RestartFourCriticalAlphaBounds) :
    restartFourKappaReducedArithmetic restartFourQLowerEndpoint
        (restartFourCriticalAlpha hb restartFourQLowerEndpoint)
        (restartFourMinusRootBranch restartFourQLowerEndpoint 2)
        (restartFourMinusRootBranch restartFourQLowerEndpoint 5) ∈
      Icc (-125.353057746707 : ℝ) (-125.353057746706 : ℝ) :=
  restartFourLeft_kappa_raw
    _ (restartFourCriticalAlpha_left_mem_tight hb)
    _ restartFourLeft_removedZero_mem_tight
    _ restartFourLeft_removedOne_mem_tight

theorem restartFourLeft_ell0_certified
    (hb : RestartFourCriticalAlphaBounds) :
    restartFourEllReducedArithmetic restartFourQLowerEndpoint
        (restartFourCriticalAlpha hb restartFourQLowerEndpoint)
        (restartFourMinusRootBranch restartFourQLowerEndpoint 2)
        (restartFourMinusRootBranch restartFourQLowerEndpoint 5)
        (restartFourExternalScalar restartFourQLowerEndpoint 0) ∈
      Icc (46.900326769195 : ℝ) (46.900326769196 : ℝ) :=
  restartFourLeft_ell0_raw
    _ (restartFourCriticalAlpha_left_mem_tight hb)
    _ restartFourLeft_removedZero_mem_tight
    _ restartFourLeft_removedOne_mem_tight
    _ restartFourLeft_externalZero_mem_tight

theorem restartFourLeft_ell1_certified
    (hb : RestartFourCriticalAlphaBounds) :
    restartFourEllReducedArithmetic restartFourQLowerEndpoint
        (restartFourCriticalAlpha hb restartFourQLowerEndpoint)
        (restartFourMinusRootBranch restartFourQLowerEndpoint 2)
        (restartFourMinusRootBranch restartFourQLowerEndpoint 5)
        (restartFourExternalScalar restartFourQLowerEndpoint 1) ∈
      Icc (-65.348787380502 : ℝ) (-65.348787380501 : ℝ) :=
  restartFourLeft_ell1_raw
    _ (restartFourCriticalAlpha_left_mem_tight hb)
    _ restartFourLeft_removedZero_mem_tight
    _ restartFourLeft_removedOne_mem_tight
    _ restartFourLeft_externalOne_mem_tight

end

end ProofProject
