module

public import ProofProject.RestartFourCriticalResidualTransfer

@[expose] public section


namespace ProofProject

noncomputable section

open Set

def restartFourTangentRateFromCellsArithmetic
    (q a h0 h1 x y dy n0 n1 : ℝ) : ℝ :=
  let d0 := restartFourDeltaQuotientArithmetic q h0 h1 0
  let d1 := restartFourDeltaQuotientArithmetic q h0 h1 1
  (-2 / restartFourC) *
    (dy * restartFourEndpointLinearArithmetic (n0 / d0) (n1 / d1) y +
      2 * restartFourVCArithmetic x)

def restartFourRateZeroFromCellsArithmetic
    (q a h0 h1 x0 x1 n00 n01 n10 n11 : ℝ) : ℝ :=
  let dx0 := restartFourDeltaPlusArithmetic h0 h1 x0
  restartFourDirectNormalPlusArithmetic q a x1 *
      restartFourTangentRateFromCellsArithmetic
        q a h0 h1 x0 x0 dx0 n00 n01 -
    restartFourDirectNormalPlusArithmetic q a x0 *
      restartFourTangentRateFromCellsArithmetic
        q a h0 h1 x1 x0 dx0 n10 n11

lemma restartFourDirectionalRatePlus_zero_eq_fromCellsArithmetic
    (q a h0 h1 x0 x1 : ℝ) :
    restartFourDirectionalRatePlusArithmetic q a h0 h1 x0 x1 x0
        (restartFourDeltaPlusArithmetic h0 h1 x0) =
      restartFourRateZeroFromCellsArithmetic q a h0 h1 x0 x1
        (restartFourNumeratorPlusArithmetic q a h0 h1 x0 0)
        (restartFourNumeratorPlusArithmetic q a h0 h1 x0 1)
        (restartFourNumeratorPlusArithmetic q a h0 h1 x1 0)
        (restartFourNumeratorPlusArithmetic q a h0 h1 x1 1) := by
  rfl

macro "restart_four_rate_cell_certificate" : tactic =>
  `(tactic| simp only [restartFourNumeratorPlusArithmetic,
      restartFourPScaledKernelArithmetic,
      restartFourQScaledKernelPlusArithmetic,
      restartFourDirectNormalPlusArithmetic,
      restartFourDeltaQuotientArithmetic,
      restartFourDeltaPlusArithmetic,
      restartFourVCArithmetic,
      restartFourPArithmeticValue,
      restartFourQArithmeticValue,
      restartFourReducedBase,
      restartFourC] <;>
    (set_option leancert.trust "kernel" in checked_multivariate_mem))

theorem restartFourCritical_rate_numerator00_raw :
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
    restartFourNumeratorPlusArithmetic q a h0 h1 x 0 ∈
      Icc (-2294536 : ℝ) (-2294505 : ℝ) := by
  restart_four_rate_cell_certificate

theorem restartFourCritical_rate_numerator01_raw :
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
    restartFourNumeratorPlusArithmetic q a h0 h1 x 1 ∈
      Icc (5152329 : ℝ) (5152339 : ℝ) := by
  restart_four_rate_cell_certificate

theorem restartFourCritical_rate_numerator10_raw :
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
    restartFourNumeratorPlusArithmetic q a h0 h1 x 0 ∈
      Icc (-158246 / 1000 : ℝ) (-158242 / 1000 : ℝ) := by
  restart_four_rate_cell_certificate

theorem restartFourCritical_rate_numerator11_raw :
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
    restartFourNumeratorPlusArithmetic q a h0 h1 x 1 ∈
      Icc (75136 / 1000 : ℝ) (75139 / 1000 : ℝ) := by
  restart_four_rate_cell_certificate

private theorem restartFourCritical_rate_fromCells_raw :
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
    ∀ n00 ∈ Icc (-2294536 : ℝ) (-2294505 : ℝ),
    ∀ n01 ∈ Icc (5152329 : ℝ) (5152339 : ℝ),
    ∀ n10 ∈ Icc (-158246 / 1000 : ℝ) (-158242 / 1000 : ℝ),
    ∀ n11 ∈ Icc (75136 / 1000 : ℝ) (75139 / 1000 : ℝ),
    (4000 : ℚ) ≤ restartFourRateZeroFromCellsArithmetic
      q a h0 h1 x0 x1 n00 n01 n10 n11 := by
  simp only [restartFourRateZeroFromCellsArithmetic,
    restartFourTangentRateFromCellsArithmetic,
    restartFourEndpointLinearArithmetic,
    restartFourDeltaQuotientArithmetic,
    restartFourDeltaPlusArithmetic,
    restartFourDirectNormalPlusArithmetic,
    restartFourVCArithmetic,
    restartFourPArithmeticValue,
    restartFourQArithmeticValue,
    restartFourC]
  checked_multivariate_bound (trust := kernel)

private theorem restartFourCritical_rate_fromCells_upper_raw :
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
    ∀ n00 ∈ Icc (-2294536 : ℝ) (-2294505 : ℝ),
    ∀ n01 ∈ Icc (5152329 : ℝ) (5152339 : ℝ),
    ∀ n10 ∈ Icc (-158246 / 1000 : ℝ) (-158242 / 1000 : ℝ),
    ∀ n11 ∈ Icc (75136 / 1000 : ℝ) (75139 / 1000 : ℝ),
    restartFourRateZeroFromCellsArithmetic
      q a h0 h1 x0 x1 n00 n01 n10 n11 ≤ (4600 : ℚ) := by
  simp only [restartFourRateZeroFromCellsArithmetic,
    restartFourTangentRateFromCellsArithmetic,
    restartFourEndpointLinearArithmetic,
    restartFourDeltaQuotientArithmetic,
    restartFourDeltaPlusArithmetic,
    restartFourDirectNormalPlusArithmetic,
    restartFourVCArithmetic,
    restartFourPArithmeticValue,
    restartFourQArithmeticValue,
    restartFourC]
  checked_multivariate_bound (trust := kernel)

theorem restartFourCritical_rateZero_plus_certified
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
    (4000 : ℚ) ≤ restartFourDirectionalRatePlusArithmetic
      q a h0 h1 x0 x1 x0 (restartFourDeltaPlusArithmetic h0 h1 x0) := by
  rw [restartFourDirectionalRatePlus_zero_eq_fromCellsArithmetic]
  exact restartFourCritical_rate_fromCells_raw
    q hq a ha h0 hh0 h1 hh1 x0 hx0 x1 hx1
    _ (restartFourCritical_rate_numerator00_raw q hq a ha h0 hh0 h1 hh1 x0 hx0)
    _ (restartFourCritical_rate_numerator01_raw q hq a ha h0 hh0 h1 hh1 x0 hx0)
    _ (restartFourCritical_rate_numerator10_raw q hq a ha h0 hh0 h1 hh1 x1 hx1)
    _ (restartFourCritical_rate_numerator11_raw q hq a ha h0 hh0 h1 hh1 x1 hx1)

theorem restartFourCritical_rateZero_plus_upper_certified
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
    restartFourDirectionalRatePlusArithmetic
      q a h0 h1 x0 x1 x0 (restartFourDeltaPlusArithmetic h0 h1 x0) ≤
        (4600 : ℚ) := by
  rw [restartFourDirectionalRatePlus_zero_eq_fromCellsArithmetic]
  exact restartFourCritical_rate_fromCells_upper_raw
    q hq a ha h0 hh0 h1 hh1 x0 hx0 x1 hx1
    _ (restartFourCritical_rate_numerator00_raw q hq a ha h0 hh0 h1 hh1 x0 hx0)
    _ (restartFourCritical_rate_numerator01_raw q hq a ha h0 hh0 h1 hh1 x0 hx0)
    _ (restartFourCritical_rate_numerator10_raw q hq a ha h0 hh0 h1 hh1 x1 hx1)
    _ (restartFourCritical_rate_numerator11_raw q hq a ha h0 hh0 h1 hh1 x1 hx1)

theorem restartFourCritical_rateZero_upper_certified
    (q : ℝ) (hq : q ∈ restartFourQInterval)
    (a : ℝ) (ha : a ∈ restartFourAlphaInterval) :
    restartFourCriticalDirectionalRate q a 0 ≤ 4600 := by
  rw [restartFourCriticalDirectionalRate_eq_plusArithmetic hq ha]
  have hq' : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ) := by
    simpa [restartFourQInterval] using hq
  have ha' : a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ) := by
    simpa [restartFourAlphaInterval] using ha
  have h := restartFourCritical_rateZero_plus_upper_certified hq' ha'
    (restartFourCritical_removedZero_mem hq)
    (restartFourCritical_removedOne_mem hq)
    (restartFourCritical_externalZero_mem hq)
    (restartFourCritical_externalOne_mem hq)
  simpa using h

theorem restartFourCritical_rateZero_certified
    (q : ℝ) (hq : q ∈ restartFourQInterval)
    (a : ℝ) (ha : a ∈ restartFourAlphaInterval) :
    0 < restartFourCriticalDirectionalRate q a 0 := by
  rw [restartFourCriticalDirectionalRate_eq_plusArithmetic hq ha]
  have hq' : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ) := by
    simpa [restartFourQInterval] using hq
  have ha' : a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ) := by
    simpa [restartFourAlphaInterval] using ha
  have h := restartFourCritical_rateZero_plus_certified hq' ha'
    (restartFourCritical_removedZero_mem hq)
    (restartFourCritical_removedOne_mem hq)
    (restartFourCritical_externalZero_mem hq)
    (restartFourCritical_externalOne_mem hq)
  norm_num at h ⊢
  linarith

end

end ProofProject
