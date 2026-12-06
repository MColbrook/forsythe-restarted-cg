module

public import ProofProject.AsymptoticFinite

@[expose] public section


/-!
# Eventual membership in neighborhoods of the sequential cluster set

Local normal-form estimates are naturally proved in a neighborhood of each
fixed cluster state.  On a finite-dimensional unit sphere no separate
uniform-radius calculation is needed: an open set containing every
subsequential limit contains the whole tail.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter Set

variable {ι : Type*} [Fintype ι]

/-- An open condition containing every sequential cluster point of a unit
sequence holds eventually along the sequence. -/
theorem unitSequence_eventually_mem_open_of_clusterSet_subset
    {z : ℕ → ι → ℝ}
    (hunit : ∀ n, ∑ i, z n i ^ 2 = 1)
    {U : Set (ι → ℝ)} (hUopen : IsOpen U)
    (hcluster : sequentialClusterSet z ⊆ U) :
    ∀ᶠ n in atTop, z n ∈ U := by
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop, z n ∉ U := not_eventually.mp hnot
  obtain ⟨phi, hphi, hphiOutside⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨u, psi, hpsi, hu⟩ :=
    unitSequence_has_convergent_subsequence (fun n ↦ hunit (phi n))
  have huCluster : u ∈ sequentialClusterSet z := by
    exact ⟨phi ∘ psi, hphi.comp hpsi, by
      simpa [Function.comp_def] using hu⟩
  have huInside : u ∈ U := hcluster huCluster
  have heventInside : ∀ᶠ n in atTop, z (phi (psi n)) ∈ U :=
    hu.eventually (hUopen.mem_nhds huInside)
  obtain ⟨n, hn⟩ := heventInside.exists
  exact hphiOutside (psi n) hn

/-- Closed-set version: if all sequential cluster points lie in the interior
of a set, the sequence is eventually in that set. -/
theorem unitSequence_eventually_mem_of_clusterSet_subset_interior
    {z : ℕ → ι → ℝ}
    (hunit : ∀ n, ∑ i, z n i ^ 2 = 1)
    {S : Set (ι → ℝ)}
    (hcluster : sequentialClusterSet z ⊆ interior S) :
    ∀ᶠ n in atTop, z n ∈ S := by
  filter_upwards [unitSequence_eventually_mem_open_of_clusterSet_subset
      hunit isOpen_interior hcluster] with n hn
  exact interior_subset hn

end

end ProofProject
