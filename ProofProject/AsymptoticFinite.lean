module

public import ProofProject.TwoStepThreeNode

@[expose] public section


/-!
# Asymptotically regular sequences with finitely many cluster points
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter Set

variable {ι : Type*} [Fintype ι]

/-- Limits of strictly increasing subsequences. -/
def sequentialClusterSet (z : ℕ → ι → ℝ) : Set (ι → ℝ) :=
  {u | ∃ φ : ℕ → ℕ, StrictMono φ ∧
    Tendsto (fun n ↦ z (φ n)) atTop (𝓝 u)}

theorem unitSequence_eventually_near_finite_clusterSet
    {z : ℕ → ι → ℝ}
    (hunit : ∀ n, ∑ i, z n i ^ 2 = 1)
    (hfinite : (sequentialClusterSet z).Finite)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∃ u ∈ sequentialClusterSet z, dist (z n) u < r := by
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop,
      ¬ ∃ u ∈ sequentialClusterSet z, dist (z n) u < r :=
    (not_eventually.mp hnot)
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨u, ψ, hψ, hu⟩ :=
    unitSequence_has_convergent_subsequence (fun n ↦ hunit (φ n))
  have hucluster : u ∈ sequentialClusterSet z := by
    refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
    simpa [Function.comp_def] using hu
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hu) r hr
  exact hbad (ψ N) ⟨u, hucluster, hN N (le_refl N)⟩

set_option maxHeartbeats 800000

/-- In a finite-dimensional unit sphere, an asymptotically regular sequence
with finitely many subsequential limits converges. -/
theorem unitSequence_tendsto_of_finite_clusterSet
    {z : ℕ → ι → ℝ}
    (hunit : ∀ n, ∑ i, z n i ^ 2 = 1)
    (hstep : Tendsto (fun n ↦ dist (z (n + 1)) (z n)) atTop (𝓝 0))
    (hfinite : (sequentialClusterSet z).Finite) :
    ∃ u : ι → ℝ, Tendsto z atTop (𝓝 u) := by
  obtain ⟨u, φ, hφ, hu⟩ := unitSequence_has_convergent_subsequence hunit
  have hucluster : u ∈ sequentialClusterSet z := ⟨φ, hφ, hu⟩
  refine ⟨u, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  let T : Set (ι → ℝ) := sequentialClusterSet z \ {u}
  have hTfinite : T.Finite := hfinite.sdiff
  have huT : u ∉ T := by simp [T]
  have hcompl : Tᶜ ∈ 𝓝 u := hTfinite.isClosed.isOpen_compl.mem_nhds huT
  obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.mp hcompl
  let r := min (δ / 4) (ε / 2)
  have hr : 0 < r := by dsimp [r]; positivity
  have hrδ : 3 * r < δ := by
    have hrle : r ≤ δ / 4 := min_le_left _ _
    nlinarith
  have hrε : r < ε := by
    have hrle : r ≤ ε / 2 := min_le_right _ _
    nlinarith
  obtain ⟨Nnear, hnear⟩ := eventually_atTop.mp
    (unitSequence_eventually_near_finite_clusterSet hunit hfinite hr)
  obtain ⟨Nstep, hstepN⟩ := (Metric.tendsto_atTop.mp hstep) r hr
  let N := max Nnear Nstep
  have hnearN : ∀ n, N ≤ n →
      ∃ a ∈ sequentialClusterSet z, dist (z n) a < r := by
    intro n hn
    exact hnear n ((le_max_left _ _).trans hn)
  have hstepN' : ∀ n, N ≤ n → dist (z (n + 1)) (z n) < r := by
    intro n hn
    simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using
      hstepN n ((le_max_right _ _).trans hn)
  let center (n : ℕ) : ι → ℝ :=
    if hn : N ≤ n then Classical.choose (hnearN n hn) else u
  have hcenter_mem {n : ℕ} (hn : N ≤ n) :
      center n ∈ sequentialClusterSet z := by
    dsimp [center]
    rw [dif_pos hn]
    exact (Classical.choose_spec (hnearN n hn)).1
  have hcenter_dist {n : ℕ} (hn : N ≤ n) : dist (z n) (center n) < r := by
    dsimp [center]
    rw [dif_pos hn]
    exact (Classical.choose_spec (hnearN n hn)).2
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hu) r hr
  let j := max N K
  have hjN : N ≤ φ j := (le_max_left _ _).trans (hφ.id_le j)
  have hju : dist (z (φ j)) u < r := hK j (le_max_right _ _)
  have hcenter_start : center (φ j) = u := by
    by_contra hne
    have hmemT : center (φ j) ∈ T := by
      exact ⟨hcenter_mem hjN, by simpa [Set.mem_singleton_iff] using hne⟩
    have hdist : dist u (center (φ j)) < δ := by
      have htri := dist_triangle u (z (φ j)) (center (φ j))
      have hzcent := hcenter_dist hjN
      have hleft : dist u (z (φ j)) < r := by simpa [dist_comm] using hju
      nlinarith
    exact (hδball (Metric.mem_ball.mpr (by simpa [dist_comm] using hdist))) hmemT
  have hcenter_all : ∀ m : ℕ, center (φ j + m) = u := by
    intro m
    induction m with
    | zero => simpa using hcenter_start
    | succ m ihm =>
        change center (φ j + m + 1) = u
        have hindex : N ≤ φ j + m := hjN.trans (Nat.le_add_right _ _)
        have hindex' : N ≤ φ j + m + 1 := hindex.trans (Nat.le_succ _)
        by_contra hne
        have hmemT : center (φ j + m + 1) ∈ T := by
          exact ⟨hcenter_mem hindex', by simpa [Set.mem_singleton_iff] using hne⟩
        have hdist : dist u (center (φ j + m + 1)) < δ := by
          have htri := dist_triangle4 u (z (φ j + m))
            (z (φ j + m + 1)) (center (φ j + m + 1))
          have hleft : dist u (z (φ j + m)) < r := by
            rw [← ihm, dist_comm]
            exact hcenter_dist hindex
          have hmid : dist (z (φ j + m)) (z (φ j + m + 1)) < r := by
            rw [dist_comm]
            simpa [Nat.add_assoc] using hstepN' (n := φ j + m) hindex
          have hright := hcenter_dist hindex'
          nlinarith
        exact (hδball (Metric.mem_ball.mpr (by simpa [dist_comm] using hdist))) hmemT
  refine ⟨φ j, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hindex : N ≤ φ j + m := hjN.trans (Nat.le_add_right _ _)
  rw [← hcenter_all m]
  exact (hcenter_dist hindex).trans hrε

end

end ProofProject
