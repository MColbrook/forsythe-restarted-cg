module

public import RestartedCG.DiscreteFlowErrorStatement

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

theorem discreteFlowErrorBound : DiscreteFlowErrorBound := by
  intro d h K C R T n hK hC hR hT hd hh hstep hsum
  let S : ℕ → ℝ := fun m ↦ ∑ i ∈ Finset.range m, h i
  have hS0 (m : ℕ) (hm : m ≤ n) : 0 ≤ S m := by
    exact Finset.sum_nonneg fun i hi ↦ (hh i ((Finset.mem_range.mp hi).trans_le hm)).1
  have hSsucc (m : ℕ) : S (m + 1) = S m + h m := Finset.sum_range_succ h m
  have hbound (m : ℕ) (hm : m ≤ n) : d m ≤ C * R * S m * Real.exp (K * S m) := by
    induction m with
    | zero => simp [S, hd]
    | succ m ih =>
      have hmn : m < n := hm
      obtain ⟨hh0, hhR⟩ := hh m hmn
      have hKh : 0 ≤ K * h m := mul_nonneg hK hh0
      have hK1 : 0 ≤ 1 + K * h m := by linarith
      have hCS : 0 ≤ C * R * S m :=
        mul_nonneg (mul_nonneg hC hR) (hS0 m hmn.le)
      have hsquare : C * (h m) ^ 2 ≤ C * R * h m := by
        have := mul_le_mul_of_nonneg_right hhR hh0
        nlinarith only [mul_le_mul_of_nonneg_left this hC]
      have hExp : 1 ≤ Real.exp (K * (S m + h m)) :=
        Real.one_le_exp (mul_nonneg hK (add_nonneg (hS0 m hmn.le) hh0))
      calc
        d (m + 1) ≤ (1 + K * h m) * d m + C * (h m) ^ 2 := hstep m hmn
        _ ≤ (1 + K * h m) * (C * R * S m * Real.exp (K * S m)) +
            C * R * h m :=
          add_le_add (mul_le_mul_of_nonneg_left (ih hmn.le) hK1) hsquare
        _ ≤ Real.exp (K * h m) * (C * R * S m * Real.exp (K * S m)) +
            (C * R * h m) * Real.exp (K * (S m + h m)) :=
          add_le_add
            (mul_le_mul_of_nonneg_right (by simpa only [add_comm] using Real.add_one_le_exp (K * h m))
              (mul_nonneg hCS (Real.exp_pos _).le))
            (by
              simpa only [mul_one] using
                mul_le_mul_of_nonneg_left hExp (mul_nonneg (mul_nonneg hC hR) hh0))
        _ = C * R * S (m + 1) * Real.exp (K * S (m + 1)) := by
          rw [hSsucc, mul_add K, Real.exp_add]
          ring
  have hsle : S n ≤ T := hsum
  exact (hbound n le_rfl).trans <| mul_le_mul
    (mul_le_mul_of_nonneg_left hsle (mul_nonneg hC hR))
    (Real.exp_le_exp_of_le (mul_le_mul_of_nonneg_left hsle hK))
    (Real.exp_pos _).le (mul_nonneg (mul_nonneg hC hR) hT)

end ForsytheCG
