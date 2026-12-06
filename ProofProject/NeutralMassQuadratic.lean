module

public import Mathlib

@[expose] public section


/-!
# Quadratic size of a persistent neutral mass

This is the scalar first-passage argument in the persistent-support argument. A positive summable
mass whose logarithmic multiplier changes by `O(X_n)` and whose mass
dissipates the decreasing defect `X_n` must itself be `O(X_n^2)`.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped Topology BigOperators

/-- Abstract. The conclusion is pointwise on the tail, with an
explicit harmless constant. -/
theorem neutral_mass_le_defect_sq
    {X E : ℕ → ℝ} {C c : ℝ} {N : ℕ}
    (hC : 0 < C) (hc : 0 < c)
    (hXnonneg : ∀ n, 0 ≤ X n)
    (hXanti : Antitone X)
    (hEpos : ∀ n, 0 < E n)
    (hEzero : Tendsto E atTop (𝓝 0))
    (hlog : ∀ n, N ≤ n →
      |Real.log (E (n + 1)) - Real.log (E n)| ≤ C * X n)
    (hdiss : ∀ n, N ≤ n → c * E n ≤ X n - X (n + 1)) :
    ∀ n, N ≤ n →
      E n ≤ (Real.exp 1 * C / c) * X n ^ 2 := by
  intro n hn
  let threshold := E n / Real.exp 1
  have hthreshold : 0 < threshold :=
    div_pos (hEpos n) (Real.exp_pos 1)
  have hex : ∃ j : ℕ, E (n + j) ≤ threshold := by
    have hevent : ∀ᶠ k in atTop, E k < threshold :=
      hEzero.eventually (eventually_lt_nhds hthreshold)
    obtain ⟨K, hK⟩ := eventually_atTop.mp hevent
    refine ⟨max K n - n, ?_⟩
    rw [Nat.add_sub_of_le (le_max_right K n)]
    exact (hK (max K n) (le_max_left K n)).le
  let m := Nat.find hex
  have hmSpec : E (n + m) ≤ threshold := Nat.find_spec hex
  have hexpOne : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 zero_lt_one
  have hmpos : 0 < m := by
    by_contra hmnot
    have hmzero : m = 0 := Nat.eq_zero_of_not_pos hmnot
    rw [hmzero, Nat.add_zero] at hmSpec
    dsimp [threshold] at hmSpec
    have hmul := (le_div_iff₀ (Real.exp_pos 1)).mp hmSpec
    nlinarith [hEpos n]
  have hbefore (j : ℕ) (hj : j < m) : threshold ≤ E (n + j) := by
    exact (lt_of_not_ge (Nat.find_min hex hj)).le
  have hXle (j : ℕ) : X (n + j) ≤ X n :=
    hXanti (Nat.le_add_right n j)
  have hlogTerm (j : ℕ) (hj : j < m) :
      Real.log (E (n + j)) - Real.log (E (n + j + 1)) ≤ C * X n := by
    have hbound := hlog (n + j) (hn.trans (Nat.le_add_right n j))
    have habs : Real.log (E (n + j)) - Real.log (E (n + j + 1)) ≤
        |Real.log (E (n + j + 1)) - Real.log (E (n + j))| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    exact habs.trans <|
      (hbound.trans (mul_le_mul_of_nonneg_left (hXle j) hC.le))
  have hlogSum :
      Real.log (E n) - Real.log (E (n + m)) ≤ (m : ℝ) * (C * X n) := by
    calc
      Real.log (E n) - Real.log (E (n + m)) =
          ∑ j ∈ Finset.range m,
            (Real.log (E (n + j)) - Real.log (E (n + j + 1))) := by
        have htel :=
          Finset.sum_range_sub (fun j ↦ Real.log (E (n + j))) m
        have htel' :
            (∑ j ∈ Finset.range m,
                (Real.log (E (n + j + 1)) - Real.log (E (n + j)))) =
              Real.log (E (n + m)) - Real.log (E n) := by
          simpa [Nat.add_assoc] using htel
        have hneg :
            (∑ j ∈ Finset.range m,
                (Real.log (E (n + j)) - Real.log (E (n + j + 1)))) =
              -(∑ j ∈ Finset.range m,
                (Real.log (E (n + j + 1)) - Real.log (E (n + j)))) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro j _
          ring
        rw [hneg, htel']
        simp
      _ ≤ ∑ _j ∈ Finset.range m, C * X n := by
        apply Finset.sum_le_sum
        intro j hj
        exact hlogTerm j (Finset.mem_range.mp hj)
      _ = (m : ℝ) * (C * X n) := by simp
  have hlogCross : 1 ≤ Real.log (E n) - Real.log (E (n + m)) := by
    have hlogLe : Real.log (E (n + m)) ≤ Real.log threshold :=
      Real.log_le_log (hEpos (n + m)) hmSpec
    have hthresholdLog : Real.log threshold = Real.log (E n) - 1 := by
      dsimp [threshold]
      rw [Real.log_div (hEpos n).ne' (Real.exp_pos 1).ne', Real.log_exp]
    rw [hthresholdLog] at hlogLe
    linarith
  have hcount : 1 ≤ (m : ℝ) * (C * X n) := hlogCross.trans hlogSum
  have hdissTerm (j : ℕ) (hj : j < m) :
      c * threshold ≤ X (n + j) - X (n + j + 1) := by
    exact (mul_le_mul_of_nonneg_left (hbefore j hj) hc.le).trans
      (hdiss (n + j) (hn.trans (Nat.le_add_right n j)))
  have hdissSum : (m : ℝ) * (c * threshold) ≤ X n := by
    have hsum :
        ∑ _j ∈ Finset.range m, c * threshold ≤
          ∑ j ∈ Finset.range m, (X (n + j) - X (n + j + 1)) := by
      apply Finset.sum_le_sum
      intro j hj
      exact hdissTerm j (Finset.mem_range.mp hj)
    have htel :
        ∑ j ∈ Finset.range m, (X (n + j) - X (n + j + 1)) =
          X n - X (n + m) := by
      have hraw := Finset.sum_range_sub (fun j ↦ X (n + j)) m
      have hraw' :
          (∑ j ∈ Finset.range m, (X (n + j + 1) - X (n + j))) =
            X (n + m) - X n := by
        simpa [Nat.add_assoc] using hraw
      have hneg :
          (∑ j ∈ Finset.range m, (X (n + j) - X (n + j + 1))) =
            -(∑ j ∈ Finset.range m, (X (n + j + 1) - X (n + j))) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hneg, hraw']
      simp
    rw [htel] at hsum
    calc
      (m : ℝ) * (c * threshold) =
          ∑ _j ∈ Finset.range m, c * threshold := by simp
      _ ≤ X n - X (n + m) := hsum
      _ ≤ X n := by linarith [hXnonneg (n + m)]
  have hmE : (m : ℝ) * E n ≤ (Real.exp 1 / c) * X n := by
    dsimp [threshold] at hdissSum
    have hexpPos := Real.exp_pos 1
    have hcne := hc.ne'
    calc
      (m : ℝ) * E n = (Real.exp 1 / c) *
          ((m : ℝ) * (c * (E n / Real.exp 1))) := by
        field_simp [hcne, hexpPos.ne']
      _ ≤ (Real.exp 1 / c) * X n :=
        mul_le_mul_of_nonneg_left hdissSum (div_nonneg hexpPos.le hc.le)
  have hEnCount : E n ≤ ((m : ℝ) * (C * X n)) * E n := by
    calc
      E n = 1 * E n := by ring
      _ ≤ ((m : ℝ) * (C * X n)) * E n :=
        mul_le_mul_of_nonneg_right hcount (hEpos n).le
  calc
    E n ≤ ((m : ℝ) * (C * X n)) * E n := hEnCount
    _ = (C * X n) * ((m : ℝ) * E n) := by ring
    _ ≤ (C * X n) * ((Real.exp 1 / c) * X n) :=
      mul_le_mul_of_nonneg_left hmE (mul_nonneg hC.le (hXnonneg n))
    _ = (Real.exp 1 * C / c) * X n ^ 2 := by ring

end

end ProofProject
