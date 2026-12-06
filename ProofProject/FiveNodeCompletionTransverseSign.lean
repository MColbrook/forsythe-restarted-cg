module

public import ProofProject.FiveNodeCompletionPivotSideRawClosure

@[expose] public section


/-!
# The sign consequence of the one-sided transverse recurrence

The adapted coordinate in transverse sign condition is

`q = sign (alpha - theta) * e`.

In the pivot-side alternatives, makes the returned recurrence
eventually nonincreasing. Since the transverse coordinate tends to zero,
this forces its tail to be nonnegative. This module treats that order
argument and the two elementary sign transfers. The
quantitative recurrence supplies the orbit-level hypothesis.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped Topology

/-- A real sequence which tends to zero and is eventually nonincreasing
approaches zero from above. -/
theorem eventually_nonneg_of_tendsto_zero_of_eventually_succ_le
    (q : ℕ → ℝ)
    (hq : Tendsto q atTop (nhds 0))
    (hdec : ∀ᶠ n in atTop, q (n + 1) ≤ q n) :
    ∀ᶠ n in atTop, 0 ≤ q n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hdec
  let f : ℕ → ℝ := fun n ↦ q (N + n)
  have hfAnti : Antitone f := by
    apply antitone_nat_of_succ_le
    intro n
    dsimp only [f]
    simpa only [Nat.add_assoc] using
      hN (N + n) (Nat.le_add_right N n)
  have hfZero : Tendsto f atTop (nhds 0) := by
    have hshift : Tendsto (fun n : ℕ ↦ N + n) atTop atTop := by
      apply (tendsto_add_atTop_nat N).congr'
      exact Filter.Eventually.of_forall fun n ↦ Nat.add_comm n N
    exact hq.comp hshift
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  change 0 ≤ f m
  apply le_of_tendsto' (hfZero.comp (tendsto_add_atTop_nat m))
  intro k
  simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
    hfAnti (Nat.le_add_right m k)

/-- Lower-gap sign transfer.  Here `alpha - theta > 0`, hence the adapted
coordinate is `q = e`; the interpolation coefficient has the positive
sign, so its product with `e` is favorable. -/
theorem fiveNode_transverse_product_nonneg_lower
    {D e q : ℝ} (hq : q = e) (hqnonneg : 0 ≤ q) (hD : 0 ≤ D) :
    0 ≤ D * e := by
  rw [hq] at hqnonneg
  exact mul_nonneg hD hqnonneg

/-- Upper-gap sign transfer.  Here `alpha - theta < 0`, hence the adapted
coordinate is `q = -e`; the interpolation coefficient has the negative
sign, and the product is again favorable. -/
theorem fiveNode_transverse_product_nonneg_upper
    {D e q : ℝ} (hq : q = -e) (hqnonneg : 0 ≤ q) (hD : D ≤ 0) :
    0 ≤ D * e := by
  have he : e ≤ 0 := by linarith
  exact mul_nonneg_of_nonpos_of_nonpos hD he

/-- Direct lower-gap package from the recurrence. -/
theorem eventually_fiveNode_transverse_product_nonneg_lower
    (e : ℕ → ℝ) {D : ℝ}
    (he : Tendsto e atTop (nhds 0))
    (hdec : ∀ᶠ n in atTop, e (n + 1) ≤ e n)
    (hD : 0 ≤ D) :
    ∀ᶠ n in atTop, 0 ≤ D * e n := by
  filter_upwards
    [eventually_nonneg_of_tendsto_zero_of_eventually_succ_le e he hdec]
      with n hn
  exact mul_nonneg hD hn

/-- Direct upper-gap package from the recurrence, written in the
source coordinate `q = -e`. -/
theorem eventually_fiveNode_transverse_product_nonneg_upper
    (e : ℕ → ℝ) {D : ℝ}
    (he : Tendsto e atTop (nhds 0))
    (hdec : ∀ᶠ n in atTop, -e (n + 1) ≤ -e n)
    (hD : D ≤ 0) :
    ∀ᶠ n in atTop, 0 ≤ D * e n := by
  have hneg : Tendsto (fun n ↦ -e n) atTop (nhds 0) := by
    simpa using he.neg
  filter_upwards
    [eventually_nonneg_of_tendsto_zero_of_eventually_succ_le
      (fun n ↦ -e n) hneg hdec] with n hn
  have hen : e n ≤ 0 := by linarith
  exact mul_nonneg_of_nonpos_of_nonpos hD hen

end

end ProofProject
