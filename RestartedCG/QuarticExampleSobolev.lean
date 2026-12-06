module

public import RestartedCG.QuarticExampleSobolevStatement

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

theorem prescribedFourierInverseWeights : PrescribedFourierInverseWeights := by
  let w (k : ℤ) : ℝ := (1 + (k : ℝ) ^ 2)⁻¹
  let p (n : ℕ) : ℝ := (1 + ((n : ℝ) + 1) ^ 2)⁻¹
  let b (n : ℕ) : ℝ := 2 / ((n : ℝ) + 1) - 2 / ((n : ℝ) + 2)
  have hb (n : ℕ) : p n ≤ b n := by
    dsimp only [p, b]
    have h₁ : 0 < (n : ℝ) + 1 := by positivity
    have h₂ : 0 < (n : ℝ) + 2 := by positivity
    have h₃ : 0 < 1 + ((n : ℝ) + 1) ^ 2 := by positivity
    have heq : 2 / ((n : ℝ) + 1) - 2 / ((n : ℝ) + 2) =
        2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      field_simp [h₁.ne', h₂.ne'] <;> ring
    rw [heq, inv_eq_one_div, div_le_div_iff₀ h₃ (mul_pos h₁ h₂)]
    nlinarith only [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
  have hp : ∀ n, 0 ≤ p n := fun _ ↦ by dsimp only [p]; positivity
  have htel (N : ℕ) : (∑ i ∈ Finset.range N, b i) = 2 - 2 / ((N : ℝ) + 1) := by
    induction N with
    | zero => norm_num
    | succ N hN =>
      rw [Finset.sum_range_succ, hN]
      dsimp only [b]
      push_cast
      ring
  have hsum (N : ℕ) : ∑ n ∈ Finset.range N, p n ≤ 2 := by
    calc
      _ ≤ ∑ n ∈ Finset.range N, b n := Finset.sum_le_sum fun n _ ↦ hb n
      _ ≤ _ := by
        rw [htel]
        exact sub_le_self _ (by positivity)
  have hps := summable_of_sum_range_le hp hsum
  have hpt := Real.tsum_le_of_sum_range_le hp hsum
  have hpos (n : ℕ) : w ((n : ℤ) + 1) = p n := by simp [w, p]
  have hneg (n : ℕ) : w (-((n : ℤ) + 1)) = p n := by simp [w, p] <;> ring
  have hplus : Summable (fun n : ℕ ↦ w (n : ℤ)) :=
    (summable_nat_add_iff 1).mp (by simpa [hpos] using hps)
  have hminus : Summable (fun n : ℕ ↦ w (-((n : ℤ) + 1))) := by
    simpa only [hneg] using hps
  change Summable w ∧ (∑' k, w k) < 2 * Real.pi
  refine ⟨hplus.of_nat_of_neg_add_one hminus, ?_⟩
  rw [tsum_of_nat_of_neg_add_one hplus hminus, hplus.tsum_eq_zero_add]
  have hw0 : w 0 = 1 := by simp [w]
  simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, hpos, hneg, hw0]
  linarith only [hpt, Real.pi_gt_three]

theorem prescribedFourierSobolevBound : PrescribedFourierSobolevBound := by
  intro E _ _ _ x hx phase hphase
  let W (k : ℤ) := 1 + (k : ℝ) ^ 2
  let f (k : ℤ) := Real.sqrt (W k) * ‖x k‖
  let g (k : ℤ) := (Real.sqrt (W k))⁻¹
  have hW (k : ℤ) : 0 < W k := by dsimp only [W]; positivity
  have hf (k : ℤ) : f k ^ (2 : ℝ) = W k * ‖x k‖ ^ 2 := by
    dsimp only [f]
    rw [Real.rpow_two, mul_pow, Real.sq_sqrt (hW k).le]
  have hg (k : ℤ) : g k ^ (2 : ℝ) = (W k)⁻¹ := by
    dsimp only [g]
    rw [Real.rpow_two, inv_pow, Real.sq_sqrt (hW k).le]
  have hfg (k : ℤ) : f k * g k = ‖x k‖ := by
    dsimp only [f, g]
    rw [mul_right_comm, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hW k)).ne', one_mul]
  have hfh : Summable (fun k : ℤ ↦ f k ^ (2 : ℝ)) := by simpa only [hf] using hx
  have hgh : Summable (fun k : ℤ ↦ g k ^ (2 : ℝ)) := by
    simpa only [hg] using prescribedFourierInverseWeights.1
  have h₂ : Real.HolderConjugate (2 : ℝ) 2 := by
    constructor <;> norm_num
  obtain ⟨hs, hb⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg h₂
    (fun k ↦ by dsimp only [f]; positivity) (fun k ↦ by dsimp only [g]; positivity) hfh hgh
  have hnorm (k : ℤ) : ‖phase k • x k‖ = ‖x k‖ := by rw [norm_smul, hphase, one_mul]
  have hsum : Summable (fun k ↦ ‖phase k • x k‖) := by simpa only [hfg, hnorm] using hs
  refine ⟨hsum.of_norm, (norm_tsum_le_tsum_norm hsum).trans ?_⟩
  simp only [hfg, hf, hg, ← Real.sqrt_eq_rpow] at hb
  simp only [hnorm]
  refine hb.trans ?_
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), mul_comm (Real.sqrt (2 * Real.pi))]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt prescribedFourierInverseWeights.2.le)
    (Real.sqrt_nonneg _)

end ForsytheCG