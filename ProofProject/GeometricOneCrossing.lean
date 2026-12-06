module

public import ProofProject.RobustOneCrossing

@[expose] public section


/-!
# One crossing after a geometric barrier shift

For a positive near-identity scalar recurrence, a geometrically decaying
additive error can be removed by subtracting a slightly larger geometric
barrier.  The shifted normal then has an exact forward-invariant positive
half-line.  This is the sequence-theoretic form needed when all external
modes are stable: their error is geometric, while the intrinsic cross-normal
forcing is merely nonnegative and summable.
-/

namespace ProofProject

noncomputable section

open Filter Set

/-- A bounded centre parameter has finite total variation when its normal
recurrence has a multiplier tending to one, nonnegative forcing, and a
geometrically decaying additive error.

The forcing need not be geometric.  It never enters the error budget: after
subtracting the geometric barrier it is part of the exact one-crossing
recurrence. -/
theorem finiteVariation_of_geometric_error_nonnegative_forcing
    {alpha normal multiplier forcing xi coefficient error : ℕ → ℝ}
    {C B theta : ℝ}
    (hC : 0 ≤ C)
    (htheta0 : 0 ≤ theta) (htheta1 : theta < 1)
    (hbelow : BddBelow (Set.range alpha))
    (habove : BddAbove (Set.range alpha))
    (hrec : ∀ n,
      normal (n + 1) = multiplier n * normal n + forcing n + xi n)
    (hMultiplier : Tendsto multiplier atTop (nhds 1))
    (hForcing : ∀ n, 0 ≤ forcing n)
    (hXi : ∀ n, |xi n| ≤ C * theta ^ n)
    (hError : Summable (fun n ↦ |error n|))
    (hstep : ∀ n,
      alpha (n + 1) - alpha n = coefficient n * normal n + error n)
    (hCoefficientBound : ∀ n, |coefficient n| ≤ B)
    (hCoefficientSign : (∀ n, 0 ≤ coefficient n) ∨
      (∀ n, coefficient n ≤ 0)) :
    Summable (fun n ↦ |alpha (n + 1) - alpha n|) ∧
      ∃ a : ℝ, Tendsto alpha atTop (nhds a) := by
  let m : ℝ := (theta + 1) / 2
  have hmPos : 0 < m := by
    dsimp [m]
    linarith
  have hthetaM : theta < m := by
    dsimp [m]
    linarith
  have hmOne : m < 1 := by
    dsimp [m]
    linarith
  have hgap : 0 < m - theta := sub_pos.mpr hthetaM
  let D : ℝ := (C + 1) / (m - theta)
  have hDPos : 0 < D := by
    dsimp [D]
    positivity
  have hDgap : D * (m - theta) = C + 1 := by
    dsimp [D]
    field_simp
  have hMultiplierLate : ∀ᶠ n in atTop, m ≤ multiplier n :=
    ((tendsto_order.1 hMultiplier).1 m hmOne).mono fun _ h ↦ h.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp hMultiplierLate
  let barrier : ℕ → ℝ := fun n ↦ D * theta ^ n
  let shiftedNormal : ℕ → ℝ := fun n ↦ normal n - barrier n
  let shiftedForcing : ℕ → ℝ := fun n ↦
    forcing n + xi n + multiplier n * barrier n - barrier (n + 1)
  have hshiftedRec (n : ℕ) :
      shiftedNormal (n + 1) =
        multiplier n * shiftedNormal n + shiftedForcing n := by
    dsimp [shiftedNormal, shiftedForcing]
    rw [hrec n]
    ring
  have hshiftedForcing (n : ℕ) (hn : N ≤ n) :
      0 ≤ shiftedForcing n := by
    have hthetaPow : 0 ≤ theta ^ n := pow_nonneg htheta0 n
    have hmult := hN n hn
    have hxiLower : -(C * theta ^ n) ≤ xi n := by
      exact (neg_le_neg (hXi n)).trans (neg_abs_le (xi n))
    have hmultBarrier :
        m * (D * theta ^ n) ≤ multiplier n * (D * theta ^ n) :=
      mul_le_mul_of_nonneg_right hmult
        (mul_nonneg hDPos.le hthetaPow)
    have hsurplus :
        0 ≤ (D * (m - theta) - C) * theta ^ n := by
      have : 0 ≤ D * (m - theta) - C := by
        rw [hDgap]
        norm_num
      exact mul_nonneg this hthetaPow
    dsimp [shiftedForcing, barrier]
    rw [pow_succ]
    nlinarith [hForcing n]
  have hshiftedOneSided :
      (∀ᶠ n in atTop, 0 ≤ shiftedNormal n) ∨
        (∀ᶠ n in atTop, shiftedNormal n ≤ 0) := by
    apply eventually_oneSided_of_oneSided_additive_recurrence
      (z := shiftedNormal) (multiplier := multiplier)
      (forcing := shiftedForcing) (xi := fun _ ↦ 0) (N := N)
    · intro n
      simpa using hshiftedRec n
    · intro n hn hz
      have hmNonneg : 0 ≤ multiplier n :=
        hmPos.le.trans (hN n hn)
      have hnextNonneg :
          0 ≤ multiplier n * shiftedNormal n + shiftedForcing n :=
        add_nonneg (mul_nonneg hmNonneg hz) (hshiftedForcing n hn)
      exact neg_nonpos.mpr hnextNonneg
  have hBarrierSummable : Summable barrier := by
    exact (summable_geometric_of_lt_one htheta0 htheta1).mul_left D
  have hCoefficientBarrier : Summable (fun n ↦
      |coefficient n * barrier n|) := by
    have hmajor : Summable (fun n ↦ B * barrier n) :=
      hBarrierSummable.mul_left B
    refine Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _) (fun n ↦ ?_)
      hmajor
    rw [abs_mul, abs_of_nonneg
      (mul_nonneg hDPos.le (pow_nonneg htheta0 n))]
    exact mul_le_mul_of_nonneg_right (hCoefficientBound n)
      (mul_nonneg hDPos.le (pow_nonneg htheta0 n))
  let totalError : ℕ → ℝ := fun n ↦
    coefficient n * barrier n + error n
  have hTotalError : Summable (fun n ↦ |totalError n|) := by
    refine Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _) (fun n ↦ ?_)
      (hCoefficientBarrier.add hError)
    exact abs_add_le _ _
  have hshiftedStep (n : ℕ) :
      alpha (n + 1) - alpha n =
        coefficient n * shiftedNormal n + totalError n := by
    dsimp [shiftedNormal, totalError]
    rw [hstep n]
    ring
  have hmainSign :
      (∀ᶠ n in atTop, 0 ≤ coefficient n * shiftedNormal n) ∨
        (∀ᶠ n in atTop, coefficient n * shiftedNormal n ≤ 0) := by
    rcases hCoefficientSign with hcoeffPos | hcoeffNeg <;>
      rcases hshiftedOneSided with hnormalPos | hnormalNeg
    · left
      filter_upwards [hnormalPos] with n hn
      exact mul_nonneg (hcoeffPos n) hn
    · right
      filter_upwards [hnormalNeg] with n hn
      exact mul_nonpos_of_nonneg_of_nonpos (hcoeffPos n) hn
    · right
      filter_upwards [hnormalPos] with n hn
      exact mul_nonpos_of_nonpos_of_nonneg (hcoeffNeg n) hn
    · left
      filter_upwards [hnormalNeg] with n hn
      exact mul_nonneg_of_nonpos_of_nonpos (hcoeffNeg n) hn
  have hvariation :=
    summable_abs_increment_of_bounded_summable_error_eventually_oriented
      hbelow habove hTotalError hshiftedStep hmainSign
  refine ⟨hvariation, ?_⟩
  have hdist : Summable (fun n ↦ dist (alpha n) (alpha (n + 1))) := by
    simpa [Real.dist_eq, abs_sub_comm] using hvariation
  exact cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hdist)

end

end ProofProject
