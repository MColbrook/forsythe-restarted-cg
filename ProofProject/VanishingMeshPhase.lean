module

public import Mathlib

@[expose] public section


/-!
# Phase selection on a vanishing time mesh

The shadowing construction is sampled at an increasing unbounded sequence of
times whose successive mesh tends to zero. This module treats the only
topological consequence needed later: any prescribed cofinal sequence of
target times can be followed with vanishing overshoot.
-/

namespace ProofProject

noncomputable section

open Filter

/-- The first index at which `tau` reaches or passes `x`. -/
private def firstCrossingIndex (tau : ℕ → ℝ)
    (hcofinal : ∀ x : ℝ, ∃ n : ℕ, x ≤ tau n) (x : ℝ) : ℕ :=
  Nat.find (hcofinal x)

private theorem firstCrossingIndex_spec (tau : ℕ → ℝ)
    (hcofinal : ∀ x : ℝ, ∃ n : ℕ, x ≤ tau n) (x : ℝ) :
    x ≤ tau (firstCrossingIndex tau hcofinal x) :=
  Nat.find_spec (hcofinal x)

private theorem firstCrossingIndex_min (tau : ℕ → ℝ)
    (hcofinal : ∀ x : ℝ, ∃ n : ℕ, x ≤ tau n) (x : ℝ) {m : ℕ}
    (hm : m < firstCrossingIndex tau hcofinal x) :
    tau m < x := by
  exact lt_of_not_ge (Nat.find_min (hcofinal x) hm)

/-- On an unbounded monotone time mesh with vanishing increments, first
crossings of any cofinal target sequence have vanishing overshoot. -/
theorem exists_crossing_subsequence_of_vanishing_mesh
    {tau target : ℕ → ℝ}
    (htau_mono : Monotone tau)
    (htau_top : Tendsto tau atTop atTop)
    (hmesh : Tendsto (fun n ↦ tau (n + 1) - tau n) atTop (nhds 0))
    (htarget_top : Tendsto target atTop atTop) :
    ∃ phi : ℕ → ℕ,
      Tendsto phi atTop atTop ∧
        Tendsto (fun m ↦ tau (phi m) - target m) atTop (nhds 0) := by
  have hcofinal : ∀ x : ℝ, ∃ n : ℕ, x ≤ tau n :=
    (tendsto_atTop_atTop_iff_of_monotone htau_mono).1 htau_top
  let phi : ℕ → ℕ := fun m ↦ firstCrossingIndex tau hcofinal (target m)
  have hphi : Tendsto phi atTop atTop := by
    rw [tendsto_atTop]
    intro N
    filter_upwards [htarget_top.eventually_gt_atTop (tau N)] with m hm
    by_contra hnot
    have hlt : phi m < N := Nat.lt_of_not_ge hnot
    have hle : tau (phi m) ≤ tau N := htau_mono hlt.le
    have hcross : target m ≤ tau (phi m) := by
      exact firstCrossingIndex_spec tau hcofinal (target m)
    linarith
  refine ⟨phi, hphi, ?_⟩
  have hprev : Tendsto (fun m ↦ phi m - 1) atTop atTop :=
    (Filter.tendsto_sub_atTop_nat 1).comp hphi
  have hupper : Tendsto
      (fun m ↦ tau ((phi m - 1) + 1) - tau (phi m - 1))
      atTop (nhds 0) := hmesh.comp hprev
  refine squeeze_zero' ?_ ?_ hupper
  · exact Filter.Eventually.of_forall fun m ↦ sub_nonneg.mpr
      (firstCrossingIndex_spec tau hcofinal (target m))
  · filter_upwards [hphi.eventually_gt_atTop 0] with m hm
    have hpos : 0 < phi m := hm
    have hlt : phi m - 1 < phi m := Nat.sub_lt hpos (by omega)
    have hbefore : tau (phi m - 1) < target m := by
      exact firstCrossingIndex_min tau hcofinal (target m) hlt
    have hindex : (phi m - 1) + 1 = phi m := by omega
    rw [hindex]
    linarith

/-- In particular, every phase modulo a positive period is approached along
a cofinal subsequence of an unbounded vanishing mesh. -/
theorem exists_subsequence_tendsto_periodic_phase_of_vanishing_mesh
    {tau : ℕ → ℝ} (htau_mono : Monotone tau)
    (htau_top : Tendsto tau atTop atTop)
    (hmesh : Tendsto (fun n ↦ tau (n + 1) - tau n) atTop (nhds 0))
    (phase period : ℝ) (hperiod : 0 < period) :
    ∃ phi : ℕ → ℕ,
      Tendsto phi atTop atTop ∧
        Tendsto
          (fun m ↦ tau (phi m) - (phase + (m : ℝ) * period))
          atTop (nhds 0) := by
  apply exists_crossing_subsequence_of_vanishing_mesh
      htau_mono htau_top hmesh
  exact tendsto_atTop_add_const_left _ _
    (tendsto_natCast_atTop_atTop.atTop_mul_const hperiod)

end

end ProofProject
