module

public import RestartedCG.DiscreteTubeGronwallStatement

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

theorem discreteTubeGronwall : DiscreteTubeGronwall := by
  intro d h n a D K T r ha hD hK hT h0 hh hSum hRadius hstep
  let S (m : ℕ) := ∑ i ∈ Finset.range m, h i
  have hS0 (m : ℕ) (hm : m ≤ n) : 0 ≤ S m :=
    Finset.sum_nonneg fun i hi ↦ hh i ((Finset.mem_range.1 hi).trans_le hm)
  have hST (m : ℕ) (hm : m ≤ n) : S m ≤ T :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
      (fun i hi _ ↦ hh i (Finset.mem_range.1 hi))).trans hSum
  have hUpper (m : ℕ) (hm : m ≤ n) :
      (a + D * S m) * Real.exp (K * S m) ≤ (a + D * T) * Real.exp (K * T) := by
    refine mul_le_mul
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hST m hm) hD))
      (Real.exp_le_exp_of_le (mul_le_mul_of_nonneg_left (hST m hm) hK))
      (Real.exp_pos _).le (add_nonneg ha (mul_nonneg hD hT))
  have hError (m : ℕ) (hm : m ≤ n) : d m ≤ (a + D * S m) * Real.exp (K * S m) := by
    induction m with
    | zero => simpa [S] using h0
    | succ m ih =>
      have hmn : m < n := hm
      have hh0 := hh m hmn
      have hPrevious := ih hmn.le
      have hWithin : d m ≤ r := (hPrevious.trans (hUpper m hmn.le)).trans hRadius
      have hOne : 0 ≤ 1 + K * h m := by
        linarith [mul_nonneg hK hh0]
      have hTotal : 1 ≤ Real.exp (K * (S m + h m)) :=
        Real.one_le_exp (mul_nonneg hK (add_nonneg (hS0 m hmn.le) hh0))
      have hPositive : 0 ≤ (a + D * S m) * Real.exp (K * S m) :=
        mul_nonneg (add_nonneg ha (mul_nonneg hD (hS0 m hmn.le))) (Real.exp_pos _).le
      calc
        d (m + 1) ≤ (1 + K * h m) * d m + D * h m := hstep m hmn hWithin
        _ ≤ (1 + K * h m) * ((a + D * S m) * Real.exp (K * S m)) + D * h m :=
          add_le_add (mul_le_mul_of_nonneg_left hPrevious hOne) le_rfl
        _ ≤ Real.exp (K * h m) * ((a + D * S m) * Real.exp (K * S m)) +
              (D * h m) * Real.exp (K * (S m + h m)) :=
          add_le_add
            (mul_le_mul_of_nonneg_right (by simpa only [add_comm] using Real.add_one_le_exp (K * h m))
              hPositive)
            (by simpa only [mul_one] using
              mul_le_mul_of_nonneg_left hTotal (mul_nonneg hD hh0))
        _ = (a + D * S (m + 1)) * Real.exp (K * S (m + 1)) := by
          rw [show S (m + 1) = S m + h m from Finset.sum_range_succ h m,
            mul_add K, Real.exp_add]
          ring
  intro i hi
  have hb := (hError i hi).trans (hUpper i hi)
  exact ⟨hb, hb.trans hRadius⟩

end ForsytheCG
