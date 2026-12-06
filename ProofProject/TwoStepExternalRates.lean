module

public import ProofProject.FourNodeFaceConvergence

@[expose] public section


/-!
# Quantitative two-block behavior of external restart-two modes
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem twoStepOrbit_weight_twoBlock_recurrence
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
    (k : ℕ) (i : ι) :
    spectralWeight (y (k + 2)) i =
      (twoBlockProduct lam (spectralWeight (y k))
          (spectralWeight (y (k + 1))) (lam i)) ^ 2 /
        (twoStepOrbitEnergy lam y k * twoStepOrbitEnergy lam y (k + 1)) *
          spectralWeight (y k) i := by
  have hr := twoStep_two_block_recurrence (hblock k) (hblock (k + 1)) i
  have hH : 0 ≤ twoStepOrbitEnergy lam y k * twoStepOrbitEnergy lam y (k + 1) :=
    (mul_pos (twoStepOrbit_energy_pos hblock k)
      (twoStepOrbit_energy_pos hblock (k + 1))).le
  have hH' : 0 ≤
      twoMonicEnergy lam (spectralWeight (y k)) *
        twoMonicEnergy lam (spectralWeight (y (k + 1))) := by
    simpa [twoStepOrbitEnergy] using hH
  rw [spectralWeight, hr, div_pow, Real.sq_sqrt hH']
  dsimp [spectralWeight, twoStepOrbitEnergy]
  ring

theorem twoStepOrbit_zero_absorbing
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
    {k : ℕ} {i : ι} (hzero : y k i = 0) :
    ∀ m, k ≤ m → y m i = 0 := by
  intro m hkm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction j with
  | zero => simpa using hzero
  | succ j ih =>
      have hb := hblock (k + j)
      dsimp [IsTwoStepSpectralBlock] at hb
      rw [show k + (j + 1) = k + j + 1 by omega, hb.2.2.2.2 i,
        ih (by omega), mul_zero, zero_div]

theorem spectralWeight_pos_of_not_eventually_zero
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
    {i : ι} (hnever : ∀ k, y k i ≠ 0) (k : ℕ) :
    0 < spectralWeight (y k) i := by
  exact sq_pos_of_ne_zero (hnever k)

theorem geometric_bound_of_eventually_multiplicative_ratio
    {w r : ℕ → ℝ} {theta : ℝ}
    (hw : ∀ n, 0 ≤ w n)
    (hrec : ∀ n, w (n + 1) = r n * w n)
    (htheta0 : 0 ≤ theta) (htheta1 : theta < 1)
    (hr : ∀ᶠ n in atTop, r n ≤ theta) :
    ∃ N : ℕ, ∀ j : ℕ, w (N + j) ≤ w N * theta ^ j := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hr
  refine ⟨N, fun j ↦ ?_⟩
  induction j with
  | zero => simp
  | succ j ih =>
      rw [show N + (j + 1) = (N + j) + 1 by omega, hrec]
      calc
        r (N + j) * w (N + j) ≤ theta * w (N + j) :=
          mul_le_mul_of_nonneg_right (hN (N + j) (by omega)) (hw _)
        _ ≤ theta * (w N * theta ^ j) :=
          mul_le_mul_of_nonneg_left ih htheta0
        _ = w N * theta ^ (j + 1) := by rw [pow_succ]; ring

theorem eventually_zero_of_multiplier_limit_gt_one
    {w r : ℕ → ℝ} {rho : ℝ}
    (hw : ∀ n, 0 ≤ w n)
    (hrec : ∀ n, w (n + 1) = r n * w n)
    (hr : Tendsto r atTop (nhds rho))
    (hwzero : Tendsto w atTop (nhds 0))
    (hrho : 1 < rho) :
    ∃ N, ∀ n, N ≤ n → w n = 0 := by
  let m := (rho + 1) / 2
  have hm1 : 1 < m := by dsimp [m]; linarith
  have hmrho : m < rho := by dsimp [m]; linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hr.eventually (eventually_gt_nhds hmrho))
  by_cases hwN : w N = 0
  · refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction j with
    | zero => simpa using hwN
    | succ j ih => simp [show N + (j + 1) = (N + j) + 1 by omega, hrec, ih]
  · have hwNpos : 0 < w N := lt_of_le_of_ne (hw N) (Ne.symm hwN)
    have hlower (j : ℕ) : w N ≤ w (N + j) := by
      induction j with
      | zero => simp
      | succ j ih =>
          rw [show N + (j + 1) = (N + j) + 1 by omega, hrec]
          have hrj : m < r (N + j) := hN (N + j) (by omega)
          have hwpos : 0 < w (N + j) := hwNpos.trans_le ih
          calc
            w N ≤ w (N + j) := ih
            _ ≤ m * w (N + j) := by nlinarith
            _ ≤ r (N + j) * w (N + j) :=
              mul_le_mul_of_nonneg_right hrj.le (hw _)
    have hlate := hwzero.eventually (Metric.ball_mem_nhds 0 (half_pos hwNpos))
    obtain ⟨K, hK⟩ := eventually_atTop.mp hlate
    have hdist := hK (max K N) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_lt] at hdist
    have hlo := hlower (max K N - N)
    rw [Nat.add_sub_of_le (le_max_right K N)] at hlo
    linarith

end

end ProofProject
