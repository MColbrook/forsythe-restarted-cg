module

public import ProofProject.RestartFourSpectralAlphaBridge
public import ProofProject.RestartFourSpectralAlphaRateCells

@[expose] public section


/-!
# Alpha-partial tangent-rate bounds on the restart-four critical branch

This module joins the exact derivative identities from
`RestartFourSpectralAlphaBridge` to the kernel-checked scalar-cell bounds from
`RestartFourSpectralAlphaRateCells`.  Keeping the join in a separate module
avoids an import cycle between the analytic and numerical layers.
-/

namespace ProofProject

noncomputable section

open Set

private lemma restartFourAnalyticAt_hasDerivAt_comp_graph
    {f : ℝ × ℝ → ℝ} {alpha : ℝ → ℝ} {q alpha' : ℝ}
    (hf : AnalyticAt ℝ f (q, alpha q))
    (halpha : HasDerivAt alpha alpha' q) :
    HasDerivAt (fun t ↦ f (t, alpha t))
      (deriv (fun t ↦ f (t, alpha q)) q +
        deriv (fun a ↦ f (q, a)) (alpha q) * alpha') q := by
  let L := fderiv ℝ f (q, alpha q)
  have hpair := (hasDerivAt_id q).prodMk halpha
  have hcomp0 := hf.hasStrictFDerivAt.hasFDerivAt.comp q hpair.hasFDerivAt
  have hcomp : HasDerivAt (fun t ↦ f (t, alpha t))
      (L (1, alpha')) q := by
    simpa [Function.comp_def, L] using hcomp0.hasDerivAt
  have hqPair : HasFDerivAt (fun t : ℝ ↦ (t, alpha q))
      (ContinuousLinearMap.inl ℝ ℝ ℝ) q :=
    hasFDerivAt_prodMk_left q (alpha q)
  have hqComp := hf.hasStrictFDerivAt.hasFDerivAt.comp q hqPair
  have hqSlope : L (1, 0) = deriv (fun t ↦ f (t, alpha q)) q := by
    have hderiv := hqComp.hasDerivAt.deriv
    simpa [Function.comp_def, L] using hderiv.symm
  have haSlope : L (0, 1) = deriv (fun a ↦ f (q, a)) (alpha q) := by
    simpa [L] using
      (AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice hf)
  refine hcomp.congr_deriv ?_
  calc
    L (1, alpha') = L ((1, 0) + alpha' • (0, 1)) := by
      congr 1
      ext <;> simp
    _ = L (1, 0) + alpha' • L (0, 1) := by
      rw [map_add, map_smul]
    _ = deriv (fun t ↦ f (t, alpha q)) q +
        deriv (fun a ↦ f (q, a)) (alpha q) * alpha' := by
      rw [hqSlope, haSlope]
      simp only [smul_eq_mul]
      ring

theorem restartFourTangentRatePlusAlpha00_branch_certified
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
      Icc (-54083 : ℝ) (-54078 : ℝ) := by
  rw [restartFourTangentRatePlusAlphaDeriv_eq_diagonalKernelCells hq
    (restartFourCriticalAlpha_mem_interior hb hq) 0]
  exact restartFourTangentRateAlpha00_fromKernelCells_certified hb hq

theorem restartFourTangentRatePlusAlpha01_branch_certified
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
      Icc (-21202 / 1000 : ℝ) (-106 / 5 : ℝ) := by
  rw [restartFourTangentRatePlusAlphaDeriv_eq_offDiagonalKernelCells hq
    (restartFourCriticalAlpha_mem_interior hb hq)
    (g := (1 : Fin 2)) (h := (0 : Fin 2)) (by decide)]
  exact restartFourTangentRateAlpha01_fromKernelCells_certified hb hq

theorem restartFourTangentRatePlusAlpha10_branch_certified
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
      Icc (311465 : ℝ) (311470 : ℝ) := by
  rw [restartFourTangentRatePlusAlphaDeriv_eq_offDiagonalKernelCells hq
    (restartFourCriticalAlpha_mem_interior hb hq)
    (g := (0 : Fin 2)) (h := (1 : Fin 2)) (by decide)]
  exact restartFourTangentRateAlpha10_fromKernelCells_certified hb hq

theorem restartFourTangentRatePlusAlpha11_branch_certified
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
      Icc (2049 / 1000 : ℝ) (2051 / 1000 : ℝ) := by
  rw [restartFourTangentRatePlusAlphaDeriv_eq_diagonalKernelCells hq
    (restartFourCriticalAlpha_mem_interior hb hq) 1]
  exact restartFourTangentRateAlpha11_fromKernelCells_certified hb hq

/-! The same four bounds stated for the actual alpha-slice derivatives. -/

theorem restartFourDirectTangentRateAlpha00_branch_certified
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    deriv (fun a ↦ restartFourDirectTangentRate q a 0 0)
        (restartFourCriticalAlpha hb q) ∈
      Icc (-54083 : ℝ) (-54078 : ℝ) := by
  rw [restartFourDirectTangentRate_alphaDeriv_eq_plusArithmetic hq
    (restartFourCriticalAlpha_mem_interior hb hq) 0 0]
  exact restartFourTangentRatePlusAlpha00_branch_certified hb hq

theorem restartFourDirectTangentRateAlpha01_branch_certified
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    deriv (fun a ↦ restartFourDirectTangentRate q a 0 1)
        (restartFourCriticalAlpha hb q) ∈
      Icc (-21202 / 1000 : ℝ) (-106 / 5 : ℝ) := by
  rw [restartFourDirectTangentRate_alphaDeriv_eq_plusArithmetic hq
    (restartFourCriticalAlpha_mem_interior hb hq) 0 1]
  exact restartFourTangentRatePlusAlpha01_branch_certified hb hq

theorem restartFourDirectTangentRateAlpha10_branch_certified
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    deriv (fun a ↦ restartFourDirectTangentRate q a 1 0)
        (restartFourCriticalAlpha hb q) ∈
      Icc (311465 : ℝ) (311470 : ℝ) := by
  rw [restartFourDirectTangentRate_alphaDeriv_eq_plusArithmetic hq
    (restartFourCriticalAlpha_mem_interior hb hq) 1 0]
  exact restartFourTangentRatePlusAlpha10_branch_certified hb hq

theorem restartFourDirectTangentRateAlpha11_branch_certified
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    deriv (fun a ↦ restartFourDirectTangentRate q a 1 1)
        (restartFourCriticalAlpha hb q) ∈
      Icc (2049 / 1000 : ℝ) (2051 / 1000 : ℝ) := by
  rw [restartFourDirectTangentRate_alphaDeriv_eq_plusArithmetic hq
    (restartFourCriticalAlpha_mem_interior hb hq) 1 1]
  exact restartFourTangentRatePlusAlpha11_branch_certified hb hq

/-! Exact total-q chain rule.  Its two still-uncertified numerical inputs are
the fixed-alpha q partial and the derivative of the implicit alpha branch. -/

theorem restartFourDirectTangentRate_branch_hasDerivAt
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (h g : Fin 2) :
    HasDerivAt
      (fun t ↦ restartFourDirectTangentRate t
        (restartFourCriticalAlpha hb t) h g)
      (deriv (fun t ↦ restartFourDirectTangentRate t
          (restartFourCriticalAlpha hb q) h g) q +
        deriv (fun a ↦ restartFourDirectTangentRate q a h g)
            (restartFourCriticalAlpha hb q) *
      deriv (restartFourCriticalAlpha hb) q) q := by
  apply restartFourAnalyticAt_hasDerivAt_comp_graph
    (f := fun qa ↦ restartFourDirectTangentRate qa.1 qa.2 h g)
    (alpha := restartFourCriticalAlpha hb)
    (alpha' := deriv (restartFourCriticalAlpha hb) q)
  · exact restartFourDirectTangentRate_analyticOnNhd h g
      (q, restartFourCriticalAlpha hb q)
      ⟨hq, (restartFourCriticalAlpha_spec hb hq).1⟩
  · exact (restartFourCriticalAlpha_analyticOnNhd hb q hq).differentiableAt.hasDerivAt

theorem restartFourDirectTangentRate_branch_deriv_eq
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (h g : Fin 2) :
    deriv
        (fun t ↦ restartFourDirectTangentRate t
          (restartFourCriticalAlpha hb t) h g) q =
      deriv (fun t ↦ restartFourDirectTangentRate t
          (restartFourCriticalAlpha hb q) h g) q +
        deriv (fun a ↦ restartFourDirectTangentRate q a h g)
            (restartFourCriticalAlpha hb q) *
          deriv (restartFourCriticalAlpha hb) q := by
  exact (restartFourDirectTangentRate_branch_hasDerivAt hb hq h g).deriv

end

end ProofProject
