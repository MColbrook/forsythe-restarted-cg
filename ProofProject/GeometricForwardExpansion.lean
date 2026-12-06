module

public import ProofProject.GeometricOneCrossing

@[expose] public section


/-!
# One crossing from a fixed forward expansion

For the completion argument it is enough to know that, on the positive
half-line, the returned normal dominates one fixed multiple `m` of the
incoming normal, where the external error decays at a smaller geometric rate
`theta < m`.  This avoids choosing a moving multiplier or proving that a
quotient of two simultaneously vanishing normals tends to one.
-/

namespace ProofProject

noncomputable section

open Filter Set

/-- A fixed positive-half-line expansion, separated from the geometric error
rate, gives the same one-crossing conclusion as a near-identity affine
recurrence with nonnegative forcing.

The recurrence is stated using the actual returned normal.  No
division by the incoming normal is used, including at collisions. -/
theorem finiteVariation_of_geometric_error_forwardExpansion
    {alpha normal returned coefficient xi error : ℕ → ℝ}
    {C B theta m : ℝ}
    (hC : 0 ≤ C)
    (htheta0 : 0 ≤ theta) (htheta1 : theta < 1)
    (hthetaM : theta < m)
    (hbelow : BddBelow (Set.range alpha))
    (habove : BddAbove (Set.range alpha))
    (hrec : ∀ n, normal (n + 1) = returned n + xi n)
    (hforward : ∀ n, 0 ≤ normal n → m * normal n ≤ returned n)
    (hXi : ∀ n, |xi n| ≤ C * theta ^ n)
    (hError : Summable (fun n ↦ |error n|))
    (hstep : ∀ n,
      alpha (n + 1) - alpha n = coefficient n * normal n + error n)
    (hCoefficientBound : ∀ n, |coefficient n| ≤ B)
    (hCoefficientSign : (∀ n, 0 ≤ coefficient n) ∨
      (∀ n, coefficient n ≤ 0)) :
    Summable (fun n ↦ |alpha (n + 1) - alpha n|) ∧
      ∃ a : ℝ, Tendsto alpha atTop (nhds a) := by
  have hgap : 0 < m - theta := sub_pos.mpr hthetaM
  let D : ℝ := (C + 1) / (m - theta)
  have hDPos : 0 < D := by
    dsimp [D]
    positivity
  have hDgap : D * (m - theta) = C + 1 := by
    dsimp [D]
    field_simp
  let barrier : ℕ → ℝ := fun n ↦ D * theta ^ n
  let shiftedNormal : ℕ → ℝ := fun n ↦ normal n - barrier n
  have hforwardShifted (n : ℕ) (hz : 0 ≤ shiftedNormal n) :
      0 ≤ shiftedNormal (n + 1) := by
    have hthetaPow : 0 ≤ theta ^ n := pow_nonneg htheta0 n
    have hbarrierNonneg : 0 ≤ barrier n :=
      mul_nonneg hDPos.le hthetaPow
    have hnormalNonneg : 0 ≤ normal n := by
      dsimp [shiftedNormal] at hz
      linarith
    have hreturned := hforward n hnormalNonneg
    have hxiLower : -(C * theta ^ n) ≤ xi n := by
      exact (neg_le_neg (hXi n)).trans (neg_abs_le (xi n))
    have hsurplus :
        0 ≤ (D * (m - theta) - C) * theta ^ n := by
      have : 0 ≤ D * (m - theta) - C := by
        rw [hDgap]
        norm_num
      exact mul_nonneg this hthetaPow
    dsimp [shiftedNormal, barrier] at hz ⊢
    rw [hrec n, pow_succ]
    nlinarith
  have hshiftedOneSided :
      (∀ᶠ n in atTop, 0 ≤ shiftedNormal n) ∨
        (∀ᶠ n in atTop, shiftedNormal n ≤ 0) := by
    apply eventually_oneSided_of_oneSided_additive_recurrence
      (z := shiftedNormal) (multiplier := fun _ ↦ 0)
      (forcing := fun _ ↦ 0) (xi := fun n ↦ shiftedNormal (n + 1))
      (N := 0)
    · intro n
      simp
    · intro n _ hz
      simpa using hforwardShifted n hz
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
    dsimp [shiftedNormal, totalError, barrier]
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
