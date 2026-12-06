module

public import ProofProject.TwoStepExternalGeometric

@[expose] public section


/-!
# Combining finitely many geometric tails

The asymptotic four-node argument needs one error envelope, rather than one
rate for each discarded spectral coordinate.  This file performs that finite
combination once and keeps all later perturbation estimates scalar.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

theorem pow_add_le_larger_pow
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (m n : ℕ) :
    a ^ (m + n) ≤ b ^ n := by
  rw [pow_add]
  calc
    a ^ m * a ^ n ≤ 1 * b ^ n := by
      exact mul_le_mul (pow_le_one₀ ha (hab.trans hb))
        (pow_le_pow_left₀ ha hab n) (pow_nonneg ha n) zero_le_one
    _ = b ^ n := one_mul _

theorem finite_sum_geometric_bound
    {ι : Type*} {w : ι → ℕ → ℝ} {T : Finset ι}
    (hw : ∀ i n, 0 ≤ w i n)
    (hcoord : ∀ i ∈ T, ∃ (theta C : ℝ) (N : ℕ),
      0 < theta ∧ theta < 1 ∧ 0 ≤ C ∧
        ∀ j : ℕ, w i (N + j) ≤ C * theta ^ j) :
    ∃ (theta C : ℝ) (N : ℕ),
      0 < theta ∧ theta < 1 ∧ 0 ≤ C ∧
        ∀ j : ℕ, ∑ i ∈ T, w i (N + j) ≤ C * theta ^ j := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      exact ⟨1 / 2, 0, 0, by norm_num, by norm_num, le_rfl, by simp⟩
  | @insert a T ha ih =>
      obtain ⟨thetaA, CA, NA, hthetaA0, hthetaA1, hCA, hboundA⟩ :=
        hcoord a (Finset.mem_insert_self a T)
      obtain ⟨thetaT, CT, NT, hthetaT0, hthetaT1, hCT, hboundT⟩ := ih (by
        intro i hi
        exact hcoord i (Finset.mem_insert_of_mem hi))
      let theta := max thetaA thetaT
      have htheta0 : 0 < theta := hthetaA0.trans_le (le_max_left _ _)
      have htheta1 : theta < 1 := max_lt hthetaA1 hthetaT1
      refine ⟨theta, CA + CT, NA + NT, htheta0, htheta1,
        add_nonneg hCA hCT, fun j ↦ ?_⟩
      rw [Finset.sum_insert ha]
      have hindexA : NA + (NT + j) = NA + NT + j := by omega
      have hindexT : NT + (NA + j) = NA + NT + j := by omega
      have hpowA : thetaA ^ (NT + j) ≤ theta ^ j :=
        pow_add_le_larger_pow hthetaA0.le (le_max_left _ _) htheta1.le NT j
      have hpowT : thetaT ^ (NA + j) ≤ theta ^ j :=
        pow_add_le_larger_pow hthetaT0.le (le_max_right _ _) htheta1.le NA j
      have haBound : w a (NA + NT + j) ≤ CA * theta ^ j := by
        rw [← hindexA]
        exact (hboundA (NT + j)).trans (mul_le_mul_of_nonneg_left hpowA hCA)
      have hTBound : ∑ i ∈ T, w i (NA + NT + j) ≤ CT * theta ^ j := by
        rw [← hindexT]
        exact (hboundT (NA + j)).trans (mul_le_mul_of_nonneg_left hpowT hCT)
      calc
        w a (NA + NT + j) + ∑ i ∈ T, w i (NA + NT + j) ≤
            CA * theta ^ j + CT * theta ^ j := add_le_add haBound hTBound
        _ = (CA + CT) * theta ^ j := by ring

end

end ProofProject
