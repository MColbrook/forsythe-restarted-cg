module

public import ProofProject.RestartFourSpectralAlphaBranchBounds
public import ProofProject.RestartFourSpectralRateBounds

@[expose] public section


/-!
# Tight alpha partial of the restart-four critical residual

The residual alpha derivative is assembled from already-certified tangent
values and tangent alpha partials.  Only tight enclosures for the two normal
values and their alpha partials are certified here.
-/

namespace ProofProject

noncomputable section

open Filter Set

def restartFourCriticalResidualAlphaRateCellsArithmetic
    (n0 n1 dn0 dn1 t00 t01 t10 t11 dt00 dt01 dt10 dt11 : ℝ) : ℝ :=
  dn1 * (t00 - t10) + n1 * (dt00 - dt10) -
    dn0 * (t01 - t11) - n0 * (dt01 - dt11)

macro "restart_four_critical_alpha_partial_normal_certificate" : tactic =>
  `(tactic| simp only [restartFourDirectNormalPlusArithmetic,
      restartFourDirectNormalPlusAlphaDeriv,
      restartFourPArithmeticDeriv, restartFourQArithmeticDeriv,
      restartFourPArithmeticValue, restartFourQArithmeticValue,
      restartFourC] <;>
    (set_option leancert.trust "kernel" in checked_multivariate_mem))

private theorem restartFourCriticalAlphaPartial_normal0_raw :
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
  restart_four_critical_alpha_partial_normal_certificate

private theorem restartFourCriticalAlphaPartial_dnormal0_raw :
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
  restart_four_critical_alpha_partial_normal_certificate

private theorem restartFourCriticalAlphaPartial_normal1_raw :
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
  restart_four_critical_alpha_partial_normal_certificate

private theorem restartFourCriticalAlphaPartial_dnormal1_raw :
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
  restart_four_critical_alpha_partial_normal_certificate

private theorem restartFourCriticalResidualAlphaRateCells_raw :
    ∀ n0 ∈ Icc (-6646576 / 10000 : ℝ) (-6646568 / 10000 : ℝ),
    ∀ n1 ∈ Icc (770324 / 10000000 : ℝ) (770326 / 10000000 : ℝ),
    ∀ dn0 ∈ Icc (5599348 / 10000 : ℝ) (5599367 / 10000 : ℝ),
    ∀ dn1 ∈ Icc (198205 / 1000000 : ℝ) (198207 / 1000000 : ℝ),
    ∀ t00 ∈ Icc
      (-202764660495 / 1000000 : ℝ) (-202763831289 / 1000000 : ℝ),
    ∀ t01 ∈ Icc (30252175 / 1000000 : ℝ) (30252303 / 1000000 : ℝ),
    ∀ t10 ∈ Icc
      (245367066403 / 1000000 : ℝ) (245367385328 / 1000000 : ℝ),
    ∀ t11 ∈ Icc (-21750664 / 1000000 : ℝ) (-21623093 / 1000000 : ℝ),
    ∀ dt00 ∈ Icc (-54083 : ℝ) (-54078 : ℝ),
    ∀ dt01 ∈ Icc (-21202 / 1000 : ℝ) (-106 / 5 : ℝ),
    ∀ dt10 ∈ Icc (311465 : ℝ) (311470 : ℝ),
    ∀ dt11 ∈ Icc (2049 / 1000 : ℝ) (2051 / 1000 : ℝ),
    restartFourCriticalResidualAlphaRateCellsArithmetic
      n0 n1 dn0 dn1 t00 t01 t10 t11 dt00 dt01 dt10 dt11 ∈
      Icc (-161557 : ℝ) (-161479 : ℝ) := by
  simp only [restartFourCriticalResidualAlphaRateCellsArithmetic]
  set_option leancert.trust "kernel" in checked_multivariate_mem

theorem restartFourCriticalResidual_alphaDeriv_eq_rateCells
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    deriv (fun a ↦ restartFourCriticalResidual q a)
        (restartFourCriticalAlpha hb q) =
      restartFourCriticalResidualAlphaRateCellsArithmetic
        (restartFourDirectNormal q (restartFourCriticalAlpha hb q) 0)
        (restartFourDirectNormal q (restartFourCriticalAlpha hb q) 1)
        (deriv (fun a ↦ restartFourDirectNormal q a 0)
          (restartFourCriticalAlpha hb q))
        (deriv (fun a ↦ restartFourDirectNormal q a 1)
          (restartFourCriticalAlpha hb q))
        (restartFourDirectTangentRate q (restartFourCriticalAlpha hb q) 0 0)
        (restartFourDirectTangentRate q (restartFourCriticalAlpha hb q) 0 1)
        (restartFourDirectTangentRate q (restartFourCriticalAlpha hb q) 1 0)
        (restartFourDirectTangentRate q (restartFourCriticalAlpha hb q) 1 1)
        (deriv (fun a ↦ restartFourDirectTangentRate q a 0 0)
          (restartFourCriticalAlpha hb q))
        (deriv (fun a ↦ restartFourDirectTangentRate q a 0 1)
          (restartFourCriticalAlpha hb q))
        (deriv (fun a ↦ restartFourDirectTangentRate q a 1 0)
          (restartFourCriticalAlpha hb q))
        (deriv (fun a ↦ restartFourDirectTangentRate q a 1 1)
          (restartFourCriticalAlpha hb q)) := by
  let a := restartFourCriticalAlpha hb q
  have ha : a ∈ restartFourAlphaInterval := by
    simpa [a] using (restartFourCriticalAlpha_spec hb hq).1
  have hp : AnalyticAt ℝ (fun t : ℝ ↦ (q, t)) a :=
    analyticAt_const.prod analyticAt_id
  have hnormal (g : Fin 2) : HasDerivAt
      (fun t ↦ restartFourDirectNormal q t g)
      (deriv (fun t ↦ restartFourDirectNormal q t g) a) a := by
    have hf := restartFourDirectNormal_analyticOnNhd g (q, a) ⟨hq, ha⟩
    have hcomp : AnalyticAt ℝ
        ((fun qa : ℝ × ℝ ↦ restartFourDirectNormal qa.1 qa.2 g) ∘
          (fun t : ℝ ↦ (q, t))) a :=
      AnalyticAt.comp (g := fun qa : ℝ × ℝ ↦
        restartFourDirectNormal qa.1 qa.2 g)
        (f := fun t : ℝ ↦ (q, t)) hf hp
    change AnalyticAt ℝ (fun t : ℝ ↦ restartFourDirectNormal q t g) a at hcomp
    exact hcomp.differentiableAt.hasDerivAt
  have htangent (h g : Fin 2) : HasDerivAt
      (fun t ↦ restartFourDirectTangentRate q t h g)
      (deriv (fun t ↦ restartFourDirectTangentRate q t h g) a) a := by
    have hf := restartFourDirectTangentRate_analyticOnNhd h g (q, a) ⟨hq, ha⟩
    have hcomp : AnalyticAt ℝ
        ((fun qa : ℝ × ℝ ↦ restartFourDirectTangentRate qa.1 qa.2 h g) ∘
          (fun t : ℝ ↦ (q, t))) a :=
      AnalyticAt.comp (g := fun qa : ℝ × ℝ ↦
        restartFourDirectTangentRate qa.1 qa.2 h g)
        (f := fun t : ℝ ↦ (q, t)) hf hp
    change AnalyticAt ℝ
      (fun t : ℝ ↦ restartFourDirectTangentRate q t h g) a at hcomp
    exact hcomp.differentiableAt.hasDerivAt
  have hres :=
    (((hnormal 1).mul (htangent 0 0)).sub
      ((hnormal 0).mul (htangent 0 1))).sub
    (((hnormal 1).mul (htangent 1 0)).sub
      ((hnormal 0).mul (htangent 1 1)))
  have hactual : HasDerivAt (fun t ↦ restartFourCriticalResidual q t) _ a :=
    hres.congr_of_eventuallyEq (by
    filter_upwards [] with t
    simp [restartFourCriticalResidual,
      restartFourCriticalDirectionalRate, restartFourCriticalDirection,
      Fin.sum_univ_two]
    ring)
  change deriv (fun t ↦ restartFourCriticalResidual q t) a = _
  rw [hactual.deriv]
  simp only [restartFourCriticalResidualAlphaRateCellsArithmetic, a]
  ring

theorem restartFourCriticalResidual_alphaDeriv_tightBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    deriv (fun a ↦ restartFourCriticalResidual q a)
        (restartFourCriticalAlpha hb q) ∈
      Icc (-161557 : ℝ) (-161479 : ℝ) := by
  let a := restartFourCriticalAlpha hb q
  have ha0 : a ∈ restartFourAlphaInterval := by
    simpa [a] using (restartFourCriticalAlpha_spec hb hq).1
  have hai := restartFourCriticalAlpha_mem_interior hb hq
  have hq' : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ) := by
    simpa [restartFourQInterval] using hq
  have ha : a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ) := by
    simpa [restartFourAlphaInterval] using ha0
  have hx0 := restartFourCritical_externalZero_mem hq
  have hx1 := restartFourCritical_externalOne_mem hq
  have hn0 : restartFourDirectNormal q a 0 ∈
      Icc (-6646576 / 10000 : ℝ) (-6646568 / 10000 : ℝ) := by
    rw [restartFourDirectNormal_eq_plusArithmetic hq ha0]
    exact restartFourCriticalAlphaPartial_normal0_raw q hq' a ha _ hx0
  have hn1 : restartFourDirectNormal q a 1 ∈
      Icc (770324 / 10000000 : ℝ) (770326 / 10000000 : ℝ) := by
    rw [restartFourDirectNormal_eq_plusArithmetic hq ha0]
    exact restartFourCriticalAlphaPartial_normal1_raw q hq' a ha _ hx1
  have hdn0 : deriv (fun t ↦ restartFourDirectNormal q t 0) a ∈
      Icc (5599348 / 10000 : ℝ) (5599367 / 10000 : ℝ) := by
    rw [restartFourDirectNormal_alphaDeriv_eq_plusArithmetic hq hai]
    exact restartFourCriticalAlphaPartial_dnormal0_raw q hq' a ha _ hx0
  have hdn1 : deriv (fun t ↦ restartFourDirectNormal q t 1) a ∈
      Icc (198205 / 1000000 : ℝ) (198207 / 1000000 : ℝ) := by
    rw [restartFourDirectNormal_alphaDeriv_eq_plusArithmetic hq hai]
    exact restartFourCriticalAlphaPartial_dnormal1_raw q hq' a ha _ hx1
  have ht00 : restartFourDirectTangentRate q a 0 0 ∈
      Icc (-202764660495 / 1000000 : ℝ)
        (-202763831289 / 1000000 : ℝ) := by
    simpa [a] using restartFourDirectTangentRate00_tightBounds hb hq
  have ht01 : restartFourDirectTangentRate q a 0 1 ∈
      Icc (30252175 / 1000000 : ℝ) (30252303 / 1000000 : ℝ) := by
    simpa [a] using restartFourDirectTangentRate01_tightBounds hb hq
  have ht10 : restartFourDirectTangentRate q a 1 0 ∈
      Icc (245367066403 / 1000000 : ℝ)
        (245367385328 / 1000000 : ℝ) := by
    simpa [a] using restartFourDirectTangentRate10_tightBounds hb hq
  have ht11 : restartFourDirectTangentRate q a 1 1 ∈
      Icc (-21750664 / 1000000 : ℝ) (-21623093 / 1000000 : ℝ) := by
    simpa [a] using restartFourDirectTangentRate11_tightBounds hb hq
  have hdt00 : deriv (fun t ↦ restartFourDirectTangentRate q t 0 0) a ∈
      Icc (-54083 : ℝ) (-54078 : ℝ) := by
    simpa [a] using restartFourDirectTangentRateAlpha00_branch_certified hb hq
  have hdt01 : deriv (fun t ↦ restartFourDirectTangentRate q t 0 1) a ∈
      Icc (-21202 / 1000 : ℝ) (-106 / 5 : ℝ) := by
    simpa [a] using restartFourDirectTangentRateAlpha01_branch_certified hb hq
  have hdt10 : deriv (fun t ↦ restartFourDirectTangentRate q t 1 0) a ∈
      Icc (311465 : ℝ) (311470 : ℝ) := by
    simpa [a] using restartFourDirectTangentRateAlpha10_branch_certified hb hq
  have hdt11 : deriv (fun t ↦ restartFourDirectTangentRate q t 1 1) a ∈
      Icc (2049 / 1000 : ℝ) (2051 / 1000 : ℝ) := by
    simpa [a] using restartFourDirectTangentRateAlpha11_branch_certified hb hq
  rw [restartFourCriticalResidual_alphaDeriv_eq_rateCells hb hq]
  exact restartFourCriticalResidualAlphaRateCells_raw
    _ hn0 _ hn1 _ hdn0 _ hdn1
    _ ht00 _ ht01 _ ht10 _ ht11
    _ hdt00 _ hdt01 _ hdt10 _ hdt11

end

end ProofProject
