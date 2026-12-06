module

public import Mathlib.Analysis.PSeries

@[expose] public section


/-!
# The shifted harmonic time mesh

The nonautonomous maps in the shadowing argument use harmonic step sizes.
We record their exact increment, monotonicity, divergence, and vanishing mesh
once, independently of the dynamical construction.
-/

namespace ProofProject

noncomputable section

open Filter

/-- Harmonic time elapsed after `n` steps beyond a fixed initial offset `N`.
With this convention the next step has size `1 / (N + n + 1)`. -/
def harmonicMeshTime (N n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (N + n), (1 / (i + 1) : ℝ)) -
    ∑ i ∈ Finset.range N, (1 / (i + 1) : ℝ)

@[simp] theorem harmonicMeshTime_zero (N : ℕ) :
    harmonicMeshTime N 0 = 0 := by
  simp [harmonicMeshTime]

theorem harmonicMeshTime_succ_sub (N n : ℕ) :
    harmonicMeshTime N (n + 1) - harmonicMeshTime N n =
      1 / ((N + n + 1 : ℕ) : ℝ) := by
  have hindex : N + (n + 1) = (N + n) + 1 := by omega
  unfold harmonicMeshTime
  rw [hindex, Finset.sum_range_succ]
  push_cast
  ring

theorem harmonicMeshTime_succ (N n : ℕ) :
    harmonicMeshTime N (n + 1) =
      harmonicMeshTime N n + 1 / ((N + n + 1 : ℕ) : ℝ) := by
  linarith [harmonicMeshTime_succ_sub N n]

theorem harmonicMeshTime_monotone (N : ℕ) :
    Monotone (harmonicMeshTime N) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [harmonicMeshTime_succ]
  exact le_add_of_nonneg_right (by positivity)

theorem harmonicMeshTime_tendsto_atTop (N : ℕ) :
    Tendsto (harmonicMeshTime N) atTop atTop := by
  have hshift : Tendsto
      (fun n ↦ ∑ i ∈ Finset.range (n + N), (1 / (i + 1) : ℝ))
      atTop atTop :=
    Real.tendsto_sum_range_one_div_nat_succ_atTop.comp
      (Filter.tendsto_add_atTop_nat N)
  have hsub := tendsto_atTop_add_const_right atTop
    (-(∑ i ∈ Finset.range N, (1 / (i + 1) : ℝ))) hshift
  apply hsub.congr'
  exact Filter.Eventually.of_forall fun n ↦ by
    simp only [harmonicMeshTime, sub_eq_add_neg, Nat.add_comm]

theorem harmonicMeshTime_mesh_tendsto_zero (N : ℕ) :
    Tendsto
      (fun n ↦ harmonicMeshTime N (n + 1) - harmonicMeshTime N n)
      atTop (nhds 0) := by
  rw [show (fun n ↦ harmonicMeshTime N (n + 1) - harmonicMeshTime N n) =
      fun n ↦ 1 / ((N + n + 1 : ℕ) : ℝ) by
    funext n
    exact harmonicMeshTime_succ_sub N n]
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    (Filter.tendsto_add_atTop_nat N)
  apply h.congr'
  exact Filter.Eventually.of_forall fun n ↦ by
    change 1 / (((n + N : ℕ) : ℝ) + 1) =
      1 / ((N + n + 1 : ℕ) : ℝ)
    push_cast
    congr 1
    ring

end

end ProofProject
