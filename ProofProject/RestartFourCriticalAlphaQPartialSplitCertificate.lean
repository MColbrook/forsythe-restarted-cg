module

public import ProofProject.RestartFourCriticalAlphaQTangentDifference1
public import ProofProject.RestartFourCriticalAlphaQDifferenceBridge
public import ProofProject.RestartFourCriticalAlphaRateBridge
public import ProofProject.RestartFourSpectralRateBounds

@[expose] public section


namespace ProofProject

noncomputable section

open Set

private theorem restartFourCriticalResidualQDifferenceCells_coarse_raw :
    ∀ n0 ∈ Icc (-664658 / 1000 : ℝ) (-664656 / 1000 : ℝ),
    ∀ n1 ∈ Icc (77 / 1000 : ℝ) (78 / 1000 : ℝ),
    ∀ dn0 ∈ Icc (184436 / 1000000 : ℝ) (184440 / 1000000 : ℝ),
    ∀ dn1 ∈ Icc (358724 / 10000000 : ℝ) (358727 / 10000000 : ℝ),
    ∀ tdiff0 ∈ Icc (-448133 : ℝ) (-448130 : ℝ),
    ∀ tdiff1 ∈ Icc (518 / 10 : ℝ) (521 / 10 : ℝ),
    ∀ dtdiff0 ∈ Icc (3880 : ℝ) (4150 : ℝ),
    ∀ dtdiff1 ∈ Icc (-110 : ℝ) (-50 : ℝ),
    restartFourCriticalResidualQDifferenceCellsArithmetic
        n0 n1 dn0 dn1 tdiff0 tdiff1 dtdiff0 dtdiff1 ∈
      Icc (-90000 : ℝ) (-48000 : ℝ) := by
  simp only [restartFourCriticalResidualQDifferenceCellsArithmetic,
    RestartFourScalarJet.sub, RestartFourScalarJet.mul]
  set_option leancert.trust "kernel" in checked_multivariate_mem

theorem restartFourCriticalResidual_fixedAlphaQ_coarseBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    deriv (fun t ↦ restartFourCriticalResidual t
        (restartFourCriticalAlpha hb q)) q ∈
      Icc (-90000 : ℝ) (-48000 : ℝ) := by
  let a := restartFourCriticalAlpha hb q
  let h0 := restartFourMinusRootBranch q 2
  let h1 := restartFourMinusRootBranch q 5
  let x0 := restartFourExternalScalar q 0
  let x1 := restartFourExternalScalar q 1
  have ha0 : a ∈ restartFourAlphaInterval := by
    simpa [a] using (restartFourCriticalAlpha_spec hb hq).1
  have hq' : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ) := by
    simpa [restartFourQInterval] using hq
  have ha : a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ) := by
    simpa [restartFourAlphaInterval] using ha0
  have hh0 : h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ) := by
    simpa [h0] using restartFourCritical_removedZero_mem hq
  have hh1 : h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ) := by
    simpa [h1] using restartFourCritical_removedOne_mem hq
  have hx0 : x0 ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ) := by
    simpa [x0] using restartFourCritical_externalZero_mem hq
  have hx1 : x1 ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ) := by
    simpa [x1] using restartFourCritical_externalOne_mem hq
  have ht00 := restartFourDirectTangentRate00_tightBounds hb hq
  have ht01 := restartFourDirectTangentRate01_tightBounds hb hq
  have ht10 := restartFourDirectTangentRate10_tightBounds hb hq
  have ht11 := restartFourDirectTangentRate11_tightBounds hb hq
  have htdiff0 :
      restartFourTangentRatePlusArithmetic q a h0 h1 x0 x0
          (restartFourDeltaPlusArithmetic h0 h1 x0) -
        restartFourTangentRatePlusArithmetic q a h0 h1 x0 x1
          (restartFourDeltaPlusArithmetic h0 h1 x1) ∈
        Icc (-448133 : ℝ) (-448130 : ℝ) := by
    rw [← restartFourDirectTangentRate_eq_plusArithmetic hq ha0 0 0,
      ← restartFourDirectTangentRate_eq_plusArithmetic hq ha0 1 0]
    constructor <;> linarith [ht00.1, ht00.2, ht10.1, ht10.2]
  have htdiff1 :
      restartFourTangentRatePlusArithmetic q a h0 h1 x1 x0
          (restartFourDeltaPlusArithmetic h0 h1 x0) -
        restartFourTangentRatePlusArithmetic q a h0 h1 x1 x1
          (restartFourDeltaPlusArithmetic h0 h1 x1) ∈
        Icc (518 / 10 : ℝ) (521 / 10 : ℝ) := by
    rw [← restartFourDirectTangentRate_eq_plusArithmetic hq ha0 0 1,
      ← restartFourDirectTangentRate_eq_plusArithmetic hq ha0 1 1]
    constructor <;> linarith [ht01.1, ht01.2, ht11.1, ht11.2]
  rw [restartFourCriticalResidual_fixedAlphaQ_deriv_eq hq ha0]
  rw [restartFourCriticalResidualFixedAlphaQDeriv_eq_differenceCells]
  apply restartFourCriticalResidualQDifferenceCells_coarse_raw
  · exact restartFourCritical_alphaDeriv_normal0_raw q hq' a ha x0 hx0
  · exact restartFourCritical_alphaDeriv_normal1_raw q hq' a ha x1 hx1
  · exact restartFourCriticalAlphaQNormal0_raw q hq' a ha x0 hx0
  · exact restartFourCriticalAlphaQNormal1_raw q hq' a ha x1 hx1
  · exact htdiff0
  · exact htdiff1
  · exact restartFourCriticalAlphaQTangentDifference0_raw
      q hq' a ha h0 hh0 h1 hh1 x0 hx0 x1 hx1
  · exact restartFourCriticalAlphaQTangentDifference1_raw
      q hq' a ha h0 hh0 h1 hh1 x0 hx0 x1 hx1

end

end ProofProject
