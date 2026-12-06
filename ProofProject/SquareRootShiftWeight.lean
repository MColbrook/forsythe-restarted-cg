module

public import ProofProject.ThreeHalvesDichotomyGreenEstimates

@[expose] public section


/-!
# Elementary properties of the shifted square-root weight
-/

namespace ProofProject

noncomputable section

open Filter

theorem sqrtShiftWeight_pos (N n : ℕ) (hN : 1 ≤ N) :
    0 < sqrtShiftWeight N n := by
  apply Real.sqrt_pos.2
  exact_mod_cast hN.trans (Nat.le_add_right N n)

theorem sqrtShiftWeight_ne (N : ℕ) (hN : 1 ≤ N) :
    ∀ n, sqrtShiftWeight N n ≠ 0 :=
  fun n ↦ (sqrtShiftWeight_pos N n hN).ne'

theorem inv_sqrtShiftWeight_nonneg (N n : ℕ) :
    0 ≤ (sqrtShiftWeight N n)⁻¹ := by
  exact inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem inv_sqrtShiftWeight_le_inv_sqrt (N n : ℕ) (hN : 1 ≤ N) :
    (sqrtShiftWeight N n)⁻¹ ≤ (Real.sqrt (N : ℝ))⁻¹ := by
  apply (inv_le_inv₀ (sqrtShiftWeight_pos N n hN)
    (Real.sqrt_pos.2 (by exact_mod_cast hN))).2
  apply Real.sqrt_le_sqrt
  exact_mod_cast Nat.le_add_right N n

theorem tendsto_sqrtShiftWeight (N : ℕ) :
    Tendsto (sqrtShiftWeight N) atTop atTop := by
  have hshift : Tendsto (fun n : ℕ ↦ (n : ℝ) + N) atTop atTop :=
    tendsto_atTop_add_const_right atTop (N : ℝ)
      tendsto_natCast_atTop_atTop
  have hfun :
      (Real.sqrt ∘ fun n : ℕ ↦ (n : ℝ) + N) = sqrtShiftWeight N := by
    funext n
    simp only [sqrtShiftWeight, Function.comp_apply, Nat.cast_add, add_comm]
  rw [← hfun]
  exact Real.tendsto_sqrt_atTop.comp hshift

@[simp]
theorem sqrtShiftWeight_sq (N n : ℕ) :
    (sqrtShiftWeight N n) ^ 2 = ((N + n : ℕ) : ℝ) := by
  exact Real.sq_sqrt (by positivity)

end

end ProofProject
