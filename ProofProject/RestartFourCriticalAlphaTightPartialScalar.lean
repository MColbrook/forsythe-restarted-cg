module

public import ProofProject.RestartFourCriticalAlphaPartialBounds
public import ProofProject.RestartFourCriticalAlphaTightNormalAlphaPartials
public import ProofProject.RestartFourCriticalAlphaTightTangentValues
public import ProofProject.RestartFourCriticalAlphaTightRateBranchBounds

@[expose] public section


namespace ProofProject
noncomputable section
open Set

theorem restartFourCriticalResidualAlphaRateCells_transported_raw :
    ∀ n0 ∈ Icc (-66465721 / 100000 : ℝ) (-66465720 / 100000 : ℝ),
    ∀ n1 ∈ Icc (770325 / 10000000 : ℝ) (770326 / 10000000 : ℝ),
    ∀ dn0 ∈ Icc (55993575 / 100000 : ℝ) (55993576 / 100000 : ℝ),
    ∀ dn1 ∈ Icc (1982059 / 10000000 : ℝ) (1982060 / 10000000 : ℝ),
    ∀ t00 ∈ Icc (-2027641 / 10 : ℝ) (-2027640 / 10 : ℝ),
    ∀ t01 ∈ Icc (302522 / 10000 : ℝ) (302523 / 10000 : ℝ),
    ∀ t10 ∈ Icc (2453671 / 10 : ℝ) (2453674 / 10 : ℝ),
    ∀ t11 ∈ Icc (-216854 / 10000 : ℝ) (-216853 / 10000 : ℝ),
    ∀ dt00 ∈ Icc (-54080.8 : ℝ) (-54080.4 : ℝ),
    ∀ dt01 ∈ Icc (-21.20067 : ℝ) (-21.20063 : ℝ),
    ∀ dt10 ∈ Icc (311467.5 : ℝ) (311467.9 : ℝ),
    ∀ dt11 ∈ Icc (2.04988 : ℝ) (2.04992 : ℝ),
    restartFourCriticalResidualAlphaRateCellsArithmetic
      n0 n1 dn0 dn1 t00 t01 t10 t11 dt00 dt01 dt10 dt11 ∈
        Icc (-161517 : ℝ) (-161516.5 : ℝ) := by
  simp only [restartFourCriticalResidualAlphaRateCellsArithmetic]
  set_option leancert.trust "kernel" in checked_multivariate_mem

theorem restartFourCriticalResidual_alphaDeriv_transportedTightBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    deriv (fun a ↦ restartFourCriticalResidual q a)
        (restartFourCriticalAlpha hb q) ∈
      Icc (-161517 : ℝ) (-161516.5 : ℝ) := by
  let a := restartFourCriticalAlpha hb q
  have ha0 : a ∈ restartFourAlphaInterval := by
    simpa [a] using (restartFourCriticalAlpha_spec hb hq).1
  have hai := restartFourCriticalAlpha_mem_interior hb hq
  have hq' : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ) := by
    simpa [restartFourQInterval] using hq
  have ha := restartFourCriticalAlpha_mem_transported hb hq
  have hh0 := restartFourCritical_removedZero_mem hq
  have hh1 := restartFourCritical_removedOne_mem hq
  have hx0 := restartFourCritical_externalZero_mem hq
  have hx1 := restartFourCritical_externalOne_mem hq
  have hn0 : restartFourDirectNormal q a 0 ∈
      Icc (-66465721 / 100000 : ℝ) (-66465720 / 100000 : ℝ) := by
    rw [restartFourDirectNormal_eq_plusArithmetic hq ha0]
    exact restartFourCriticalAlphaQTightNormalValue0_raw q hq' a ha _ hx0
  have hn1 : restartFourDirectNormal q a 1 ∈
      Icc (770325 / 10000000 : ℝ) (770326 / 10000000 : ℝ) := by
    rw [restartFourDirectNormal_eq_plusArithmetic hq ha0]
    exact restartFourCriticalAlphaQTightNormalValue1_raw q hq' a ha _ hx1
  have hdn0 : deriv (fun t ↦ restartFourDirectNormal q t 0) a ∈
      Icc (55993575 / 100000 : ℝ) (55993576 / 100000 : ℝ) := by
    rw [restartFourDirectNormal_alphaDeriv_eq_plusArithmetic hq hai]
    exact restartFourCriticalAlphaTightNormalAlphaPartial0_raw q hq' a ha _ hx0
  have hdn1 : deriv (fun t ↦ restartFourDirectNormal q t 1) a ∈
      Icc (1982059 / 10000000 : ℝ) (1982060 / 10000000 : ℝ) := by
    rw [restartFourDirectNormal_alphaDeriv_eq_plusArithmetic hq hai]
    exact restartFourCriticalAlphaTightNormalAlphaPartial1_raw q hq' a ha _ hx1
  have ht00 : restartFourDirectTangentRate q a 0 0 ∈
      Icc (-2027641 / 10 : ℝ) (-2027640 / 10 : ℝ) := by
    rw [restartFourDirectTangentRate_eq_plusArithmetic hq ha0]
    exact restartFourCriticalAlphaTightTangentValue00_raw
      hq' ha hh0 hh1 hx0
  have ht01 : restartFourDirectTangentRate q a 0 1 ∈
      Icc (302522 / 10000 : ℝ) (302523 / 10000 : ℝ) := by
    rw [restartFourDirectTangentRate_eq_plusArithmetic hq ha0]
    exact restartFourCriticalAlphaTightTangentValue01_raw
      hq' ha hh0 hh1 hx0 hx1
  have ht10 : restartFourDirectTangentRate q a 1 0 ∈
      Icc (2453671 / 10 : ℝ) (2453674 / 10 : ℝ) := by
    rw [restartFourDirectTangentRate_eq_plusArithmetic hq ha0]
    exact restartFourCriticalAlphaTightTangentValue10_raw
      hq' ha hh0 hh1 hx0 hx1
  have ht11 : restartFourDirectTangentRate q a 1 1 ∈
      Icc (-216854 / 10000 : ℝ) (-216853 / 10000 : ℝ) := by
    rw [restartFourDirectTangentRate_eq_plusArithmetic hq ha0]
    exact restartFourCriticalAlphaTightTangentValue11_raw
      hq' ha hh0 hh1 hx1
  have hdt00 := restartFourDirectTangentRateAlpha00_tightBounds hb hq
  have hdt01 := restartFourDirectTangentRateAlpha01_tightBounds hb hq
  have hdt10 := restartFourDirectTangentRateAlpha10_tightBounds hb hq
  have hdt11 := restartFourDirectTangentRateAlpha11_tightBounds hb hq
  rw [restartFourCriticalResidual_alphaDeriv_eq_rateCells hb hq]
  exact restartFourCriticalResidualAlphaRateCells_transported_raw
    _ hn0 _ hn1 _ hdn0 _ hdn1
    _ ht00 _ ht01 _ ht10 _ ht11
    _ hdt00 _ hdt01 _ hdt10 _ hdt11

end
end ProofProject
