module
public import ProofProject.VanishingMeshPhase

@[expose] public section
namespace KrylovAnalysis
open Filter Finset
open scoped Topology

set_option maxHeartbeats 550000 in
/-- The accumulated difference between the angles of the perturbed and nominal rotations.
An offset k denotes the step numbered N+k. -/
theorem powerStepPhaseDrift (N : ℕ) (_hN : 1 ≤ N) (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1/2) :
    let a : ℕ → ℝ := fun j ↦ ((N+j : ℕ) : ℝ) ^ (-q)
    let D : ℕ → ℝ := fun k ↦ (∑ j ∈ range k, (a j + (a j)^2)) - ∑ j ∈ range k, a j
    (∀ k, D (k+1) - D k = (a k)^2) ∧ Tendsto D atTop atTop ∧
    Tendsto (fun k ↦ D (k+1) - D k) atTop (𝓝 0) ∧
    ∀ φ : ℝ, ∃ i : ℕ → ℕ, StrictMono i ∧ ∃ m : ℕ → ℕ,
      Tendsto (fun k ↦ D (i k) - (φ + (m k : ℝ)*(2*Real.pi))) atTop (𝓝 0) := by
  intro a D
  have hstep (k : ℕ) : D (k+1) - D k = (a k)^2 := by
    dsimp only [D]; simp only [sum_range_succ]; ring
  have hsq (j : ℕ) : (a j)^2 = ((N+j : ℕ) : ℝ) ^ (-(2*q)) := by
    change ((((N+j : ℕ) : ℝ) ^ (-q)) ^ 2) = _
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ ((N+j : ℕ) : ℝ))]
    congr 1; push_cast; ring
  have hD (k : ℕ) : D k = ∑ j ∈ range k, (a j)^2 := by simp [D, sum_add_distrib]
  have hdiv : ¬ Summable (fun j ↦ (a j)^2) := by
    intro h
    have h' : Summable (fun j : ℕ ↦ (((j+N : ℕ) : ℝ) ^ (-(2*q)))) := by
      simpa only [hsq, Nat.add_comm N] using h
    have ht : Summable (fun j : ℕ ↦ (j : ℝ) ^ (-(2*q))) :=
      (summable_nat_add_iff (f := fun j : ℕ ↦ (j : ℝ) ^ (-(2*q))) N).mp h'
    have := Real.summable_nat_rpow.mp ht
    linarith
  have htop : Tendsto D atTop atTop := by
    change Tendsto (fun k ↦ D k) atTop atTop
    simpa only [hD] using (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun j ↦ sq_nonneg (a j))).mp hdiv
  have hshift : Tendsto (fun j : ℕ ↦ N+j) atTop atTop := by
    simpa only [Nat.add_comm N] using tendsto_add_atTop_nat N
  have hmesh : Tendsto (fun k ↦ D (k+1) - D k) atTop (𝓝 0) := by
    simp only [hstep, hsq]
    exact (tendsto_rpow_neg_atTop (by positivity : 0 < 2*q)).comp
      (tendsto_natCast_atTop_atTop.comp hshift)
  refine ⟨hstep, htop, hmesh, fun φ ↦ ?_⟩
  have hmono : Monotone D := monotone_nat_of_le_succ fun k ↦ sub_nonneg.mp
    ((hstep k).symm ▸ sq_nonneg (a k))
  obtain ⟨i, hi, hφ⟩ := ProofProject.exists_subsequence_tendsto_periodic_phase_of_vanishing_mesh
    hmono htop hmesh φ (2*Real.pi) (by positivity)
  obtain ⟨j, hj, hij⟩ := strictMono_subseq_of_tendsto_atTop hi
  exact ⟨i ∘ j, hij, j, hφ.comp hj.tendsto_atTop⟩
end KrylovAnalysis
