module

public import ProofProject.SixNodeExternalFiniteMassJointQuantitativeTube
public import ProofProject.SixNodeExternalFiniteMassOrientedBarrier

@[expose] public section


/-!
# Eventual six-node returned-normal barrier

This specializes the compact quantitative tube and
stable-mode absorption. It concludes an eventual sign for the finite-external returned endpoint normal; no Taylor remainder or recurrence
package is introduced.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A stable quantity that is little-oh of a nonnegative neutral quantity
is eventually dominated after multiplication by any fixed `L ≥ 0` and
`k0 > 0`. -/
theorem eventually_mul_stable_le_mul_neutral_of_littleO
    {stable neutral : ℕ → ℝ} {k0 L : ℝ}
    (hk0 : 0 < k0) (hL : 0 ≤ L)
    (hneutral : ∀ n, 0 ≤ neutral n)
    (hlittle : ∀ epsilon : ℝ, 0 < epsilon →
      ∀ᶠ n in atTop, stable n ≤ epsilon * neutral n) :
    ∀ᶠ n in atTop, L * stable n ≤ k0 * neutral n := by
  rcases hL.eq_or_lt with hLzero | hLpos
  · filter_upwards [] with n
    rw [← hLzero]
    simpa using mul_nonneg hk0.le (hneutral n)
  · have hepsilon : 0 < k0 / L := div_pos hk0 hLpos
    filter_upwards [hlittle (k0 / L) hepsilon] with n hn
    calc
      L * stable n ≤ L * ((k0 / L) * neutral n) :=
        mul_le_mul_of_nonneg_left hn hL
      _ = k0 * neutral n := by field_simp

/-- Compact-tube and stable-absorption hypotheses imply eventual
nonnegativity of the finite-external returned endpoint normal.
The endpoint sequence may be the moving lower or upper root. For the lower
root choose as `selected` all neutral modes with `eta k > t`; for the upper
root choose those with `eta k < t`. -/
theorem eventually_nonneg_sixNodeExternalReturnedNormalJointEval
    {lam : Fin 6 → ℝ} (eta : κ → ℝ)
    (hlam : Function.Injective lam) (selected : Finset κ)
    {K : Set (SixNodeExternalReturnPoint κ)} {delta k0 L : ℝ}
    (hk0 : 0 < k0) (hL : 0 ≤ L)
    (htubeRegular : ∀ p ∈ Metric.cthickening delta K,
      SixNodeExternalReturnedJointRegular lam eta p)
    (htubeSelected : ∀ p ∈ Metric.cthickening delta K,
      ∀ k ∈ selected,
        k0 ≤ (fderiv ℝ
          (sixNodeExternalReturnedNormalJointEval lam eta) p)
            (sixNodeExternalJointDirection k))
    (htubeAll : ∀ p ∈ Metric.cthickening delta K, ∀ k : κ,
      -L ≤ (fderiv ℝ
        (sixNodeExternalReturnedNormalJointEval lam eta) p)
          (sixNodeExternalJointDirection k))
    (w : ℕ → Fin 6 → ℝ) (t : ℕ → ℝ) (E : ℕ → κ → ℝ)
    (hE : ∀ n k, 0 ≤ E n k)
    (hboxTube : ∀ᶠ n in atTop, ∀ Z : κ → ℝ,
      (∀ k, Z k ∈ Icc 0 (E n k)) →
        ((w n, t n), Z) ∈ Metric.cthickening delta K)
    (hzero : ∀ᶠ n in atTop,
      0 ≤ sixNodeExternalReturnedNormalJointEval
        lam eta ((w n, t n), 0))
    (hlittle : ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ n in atTop,
      (∑ k, if k ∈ selected then 0 else E n k) ≤
        epsilon * (∑ k, if k ∈ selected then E n k else 0)) :
    ∀ᶠ n in atTop,
      0 ≤ sixNodeExternalReturnedNormalJointEval
        lam eta ((w n, t n), E n) := by
  let stable : ℕ → ℝ := fun n ↦
    ∑ k, if k ∈ selected then 0 else E n k
  let neutral : ℕ → ℝ := fun n ↦
    ∑ k, if k ∈ selected then E n k else 0
  have hneutralNonneg (n : ℕ) : 0 ≤ neutral n := by
    exact Finset.sum_nonneg fun k _ ↦ by
      by_cases hk : k ∈ selected <;> simp [hk, hE n k]
  have habsorb : ∀ᶠ n in atTop,
      L * stable n ≤ k0 * neutral n :=
    eventually_mul_stable_le_mul_neutral_of_littleO
      hk0 hL hneutralNonneg (by simpa [stable, neutral] using hlittle)
  filter_upwards [hboxTube, hzero, habsorb] with n hbox hzeroN habsorbN
  apply sixNodeExternalReturnedNormalJointEval_nonneg_of_neutral_dominates_stable
    eta hlam selected (w n) (t n) (E n) (k0 := k0) (L := L)
      (hE n) hzeroN
  · intro Z hZ
    exact htubeRegular _ (hbox Z hZ)
  · intro Z hZ k hk
    exact htubeSelected _ (hbox Z hZ) k hk
  · intro Z hZ k hk
    exact htubeAll _ (hbox Z hZ) k
  · simpa [stable, neutral] using habsorbN

end

end ProofProject
