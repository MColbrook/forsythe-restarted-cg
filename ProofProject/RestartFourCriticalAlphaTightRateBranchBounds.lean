module

public import ProofProject.RestartFourCriticalAlphaTightRate00
public import ProofProject.RestartFourCriticalAlphaTightRate01
public import ProofProject.RestartFourCriticalAlphaTightRate10
public import ProofProject.RestartFourCriticalAlphaTightRate11
public import ProofProject.RestartFourSpectralAlphaBranchBounds

@[expose] public section


/-!
# Tight alpha-slice tangent derivatives on the critical branch
-/

namespace ProofProject
noncomputable section
open Set

theorem restartFourTangentRatePlusAlpha00_tightBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourTangentRatePlusAlphaDerivArithmetic q
        (restartFourCriticalAlpha hb q)
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q 0)
        (restartFourExternalScalar q 0)
        (restartFourDeltaPlusArithmetic
          (restartFourMinusRootBranch q 2)
          (restartFourMinusRootBranch q 5)
          (restartFourExternalScalar q 0)) ∈
      Icc (-54080.8 : ℝ) (-54080.4 : ℝ) := by
  rw [restartFourTangentRatePlusAlphaDeriv_eq_diagonalKernelCells hq
    (restartFourCriticalAlpha_mem_interior hb hq) 0]
  apply restartFourCriticalAlphaTightRate00_raw
  · simpa [restartFourQInterval] using hq
  · exact restartFourCriticalAlpha_mem_transported hb hq
  · exact restartFourCritical_removedZero_mem hq
  · exact restartFourCritical_removedOne_mem hq
  · exact restartFourCritical_externalZero_mem hq

theorem restartFourTangentRatePlusAlpha01_tightBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourTangentRatePlusAlphaDerivArithmetic q
        (restartFourCriticalAlpha hb q)
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q 1)
        (restartFourExternalScalar q 0)
        (restartFourDeltaPlusArithmetic
          (restartFourMinusRootBranch q 2)
          (restartFourMinusRootBranch q 5)
          (restartFourExternalScalar q 0)) ∈
      Icc (-21.20067 : ℝ) (-21.20063 : ℝ) := by
  rw [restartFourTangentRatePlusAlphaDeriv_eq_offDiagonalKernelCells hq
    (restartFourCriticalAlpha_mem_interior hb hq)
    (g := (1 : Fin 2)) (h := (0 : Fin 2)) (by decide)]
  apply restartFourCriticalAlphaTightRate01_raw
  · simpa [restartFourQInterval] using hq
  · exact restartFourCriticalAlpha_mem_transported hb hq
  · exact restartFourCritical_removedZero_mem hq
  · exact restartFourCritical_removedOne_mem hq
  · exact restartFourCritical_externalZero_mem hq
  · exact restartFourCritical_externalOne_mem hq

theorem restartFourTangentRatePlusAlpha10_tightBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourTangentRatePlusAlphaDerivArithmetic q
        (restartFourCriticalAlpha hb q)
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q 0)
        (restartFourExternalScalar q 1)
        (restartFourDeltaPlusArithmetic
          (restartFourMinusRootBranch q 2)
          (restartFourMinusRootBranch q 5)
          (restartFourExternalScalar q 1)) ∈
      Icc (311467.5 : ℝ) (311467.9 : ℝ) := by
  rw [restartFourTangentRatePlusAlphaDeriv_eq_offDiagonalKernelCells hq
    (restartFourCriticalAlpha_mem_interior hb hq)
    (g := (0 : Fin 2)) (h := (1 : Fin 2)) (by decide)]
  apply restartFourCriticalAlphaTightRate10_raw
  · simpa [restartFourQInterval] using hq
  · exact restartFourCriticalAlpha_mem_transported hb hq
  · exact restartFourCritical_removedZero_mem hq
  · exact restartFourCritical_removedOne_mem hq
  · exact restartFourCritical_externalZero_mem hq
  · exact restartFourCritical_externalOne_mem hq

theorem restartFourTangentRatePlusAlpha11_tightBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourTangentRatePlusAlphaDerivArithmetic q
        (restartFourCriticalAlpha hb q)
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q 1)
        (restartFourExternalScalar q 1)
        (restartFourDeltaPlusArithmetic
          (restartFourMinusRootBranch q 2)
          (restartFourMinusRootBranch q 5)
          (restartFourExternalScalar q 1)) ∈
      Icc (2.04988 : ℝ) (2.04992 : ℝ) := by
  rw [restartFourTangentRatePlusAlphaDeriv_eq_diagonalKernelCells hq
    (restartFourCriticalAlpha_mem_interior hb hq) 1]
  apply restartFourCriticalAlphaTightRate11_raw
  · simpa [restartFourQInterval] using hq
  · exact restartFourCriticalAlpha_mem_transported hb hq
  · exact restartFourCritical_removedZero_mem hq
  · exact restartFourCritical_removedOne_mem hq
  · exact restartFourCritical_externalOne_mem hq

theorem restartFourDirectTangentRateAlpha00_tightBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    deriv (fun a ↦ restartFourDirectTangentRate q a 0 0)
        (restartFourCriticalAlpha hb q) ∈
      Icc (-54080.8 : ℝ) (-54080.4 : ℝ) := by
  rw [restartFourDirectTangentRate_alphaDeriv_eq_plusArithmetic hq
    (restartFourCriticalAlpha_mem_interior hb hq) 0 0]
  exact restartFourTangentRatePlusAlpha00_tightBounds hb hq

theorem restartFourDirectTangentRateAlpha01_tightBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    deriv (fun a ↦ restartFourDirectTangentRate q a 0 1)
        (restartFourCriticalAlpha hb q) ∈
      Icc (-21.20067 : ℝ) (-21.20063 : ℝ) := by
  rw [restartFourDirectTangentRate_alphaDeriv_eq_plusArithmetic hq
    (restartFourCriticalAlpha_mem_interior hb hq) 0 1]
  exact restartFourTangentRatePlusAlpha01_tightBounds hb hq

theorem restartFourDirectTangentRateAlpha10_tightBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    deriv (fun a ↦ restartFourDirectTangentRate q a 1 0)
        (restartFourCriticalAlpha hb q) ∈
      Icc (311467.5 : ℝ) (311467.9 : ℝ) := by
  rw [restartFourDirectTangentRate_alphaDeriv_eq_plusArithmetic hq
    (restartFourCriticalAlpha_mem_interior hb hq) 1 0]
  exact restartFourTangentRatePlusAlpha10_tightBounds hb hq

theorem restartFourDirectTangentRateAlpha11_tightBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    deriv (fun a ↦ restartFourDirectTangentRate q a 1 1)
        (restartFourCriticalAlpha hb q) ∈
      Icc (2.04988 : ℝ) (2.04992 : ℝ) := by
  rw [restartFourDirectTangentRate_alphaDeriv_eq_plusArithmetic hq
    (restartFourCriticalAlpha_mem_interior hb hq) 1 1]
  exact restartFourTangentRatePlusAlpha11_tightBounds hb hq

end
end ProofProject
