module

public import RestartedCG.LogarithmicPhaseStatement
public import ProofProject.PeriodicShadowNonconvergence

@[expose] public section


namespace RestartedCG

open Filter ProofProject
open scoped Topology

theorem logarithmicPhaseAccumulation : logarithmicPhaseAccumulationStatement := by
  intro N weight p T hN hT hp hperiod hshadow φ
  let τ (k : ℕ) := Real.log (((N + k : ℕ) : ℝ) / N)
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hshift : Tendsto (fun k : ℕ ↦ N + k) atTop atTop := by
    simpa only [Nat.add_comm N] using tendsto_add_atTop_nat N
  have hcast : Tendsto (fun k : ℕ ↦ ((N + k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hshift
  have htop : Tendsto τ atTop atTop := Real.tendsto_log_atTop.comp (hcast.atTop_div_const hNreal)
  have hmono : Monotone τ := by
    intro i j hij
    apply Real.log_le_log (by positivity)
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left hij N) hNreal.le
  have hstep (k : ℕ) : τ (k + 1) - τ k =
      Real.log (((N + k : ℕ) : ℝ) + 1) - Real.log (((N + k : ℕ) : ℝ)) := by
    have hk : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by exact_mod_cast (show 0 < N + k by omega)
    have hks : (0 : ℝ) < ((N + (k + 1) : ℕ) : ℝ) := by exact_mod_cast (show 0 < N + (k + 1) by omega)
    change Real.log (((N + (k + 1) : ℕ) : ℝ) / N) - Real.log (((N + k : ℕ) : ℝ) / N) = _
    rw [Real.log_div hks.ne' hNreal.ne', Real.log_div hk.ne' hNreal.ne', ← Nat.add_assoc]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  have hmesh : Tendsto (fun k ↦ τ (k + 1) - τ k) atTop (𝓝 0) := by
    simpa only [hstep, Function.comp_def] using Real.tendsto_log_nat_add_one_sub_log.comp hshift
  obtain ⟨index, hi, hcross⟩ := exists_subsequence_tendsto_periodic_phase_of_vanishing_mesh
    hmono htop hmesh φ T hT
  have hs := tendsto_periodic_profile_along_crossing hp hperiod hcross
  exact ⟨index, hi, by simpa only [Function.comp_def, τ, sub_add_cancel, zero_add] using (hshadow.comp hi).add hs⟩

end RestartedCG

#print axioms RestartedCG.logarithmicPhaseAccumulation
