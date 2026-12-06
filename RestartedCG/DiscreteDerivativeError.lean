module

public import RestartedCG.DiscreteDerivativeErrorStatement
public import RestartedCG.DiscreteFlowError

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

theorem discreteDerivativeErrorBound : DiscreteDerivativeErrorBound.{u} := by
  intro A _ _ d h X Y D E K J C₀ C₁ R T n hK hJ hC₀ hC₁ hR hT hd hX₀ hY₀
    hd₀ hh hstep hcompose hnorm hdefect hsum
  let M := Real.exp (K * T)
  let S (m : ℕ) := ∑ i ∈ Finset.range m, h i
  have hPartial (m : ℕ) (hm : m ≤ n) : S m ≤ T := by
    apply le_trans _ hsum
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
      (fun i hi _ ↦ (hh i (Finset.mem_range.1 hi)).1)
  have hY (m : ℕ) (hm : m ≤ n) : ‖Y m‖ ≤ Real.exp (K * S m) := by
    induction m with
    | zero => simp [hY₀, S]
    | succ m ih =>
      have hmn : m < n := hm
      rw [(hcompose m hmn).2]
      calc
        ‖E m * Y m‖ ≤ ‖E m‖ * ‖Y m‖ := norm_mul_le _ _
        _ ≤ (1 + K * h m) * Real.exp (K * S m) :=
          mul_le_mul (hnorm m hmn).2 (ih hmn.le) (norm_nonneg _)
            (by have := mul_nonneg hK (hh m hmn).1; linarith)
        _ ≤ Real.exp (K * h m) * Real.exp (K * S m) :=
          mul_le_mul_of_nonneg_right (by simpa only [add_comm] using (Real.add_one_le_exp (K * h m)))
            (Real.exp_pos _).le
        _ = Real.exp (K * S (m + 1)) := by
          simp only [S, Finset.sum_range_succ, mul_add, Real.exp_add, mul_comm]
  have hYM (m : ℕ) (hm : m ≤ n) : ‖Y m‖ ≤ M :=
    (hY m hm).trans (Real.exp_le_exp_of_le (mul_le_mul_of_nonneg_left (hPartial m hm) hK))
  let q (m : ℕ) := d m + ‖X m - Y m‖
  have hM : 0 ≤ M := (Real.exp_pos _).le
  have hMQ : 0 ≤ M * J := mul_nonneg hM hJ
  have hQ₀ : q 0 = 0 := by simp [q, hd, hX₀, hY₀]
  have hQ (m : ℕ) (hm : m < n) :
      q (m + 1) ≤ (1 + (K + M * J) * h m) * q m + (C₀ + M * C₁) * (h m) ^ 2 := by
    have hh₀ := (hh m hm).1
    have hDef₀ : 0 ≤ C₁ * (h m) ^ 2 + J * h m * d m :=
      add_nonneg (mul_nonneg hC₁ (sq_nonneg _))
        (mul_nonneg (mul_nonneg hJ hh₀) (hd₀ m hm))
    have hDerivative :
        ‖X (m + 1) - Y (m + 1)‖ ≤
        (1 + K * h m) * ‖X m - Y m‖ + M * (C₁ * (h m) ^ 2 + J * h m * d m) := by
      obtain ⟨hXm, hYm⟩ := hcompose m hm
      rw [hXm, hYm]
      calc
        ‖D m * X m - E m * Y m‖ =
          ‖D m * (X m - Y m) + (D m - E m) * Y m‖ := by
            rw [mul_sub, sub_mul]
            congr 1
            abel
        _ ≤ ‖D m * (X m - Y m)‖ + ‖(D m - E m) * Y m‖ := norm_add_le _ _
        _ ≤ (1 + K * h m) * ‖X m - Y m‖ +
              M * (C₁ * (h m) ^ 2 + J * h m * d m) := by
            refine add_le_add ((norm_mul_le _ _).trans ?_) ((norm_mul_le _ _).trans ?_)
            · exact mul_le_mul_of_nonneg_right (hnorm m hm).1 (norm_nonneg _)
            · rw [mul_comm M]
              exact mul_le_mul (hdefect m hm) (hYM m hm.le) (norm_nonneg _) hDef₀
    have hRest : 0 ≤ (M * J * h m) * ‖X m - Y m‖ :=
      mul_nonneg (mul_nonneg hMQ hh₀) (norm_nonneg _)
    dsimp [q]
    nlinarith only [add_le_add (hstep m hm) hDerivative, hRest]
  exact discreteFlowErrorBound q h (K + M * J) (C₀ + M * C₁) R T n
    (add_nonneg hK hMQ) (add_nonneg hC₀ (mul_nonneg hM hC₁)) hR hT hQ₀ hh hQ hsum

end ForsytheCG
