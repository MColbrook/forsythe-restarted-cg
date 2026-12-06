module

public import RestartedCG.RootPairConvergenceStatement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Sequences

@[expose] public section


namespace RestartedCG

open Filter Set
open scoped Topology

/-- Subsequence extraction and separation on a compact metric set. The argument follows
`ProofProject.AsymptoticFinite` for the finite-dimensional unit sphere. -/
theorem compactFiniteClusterConvergence : compactFiniteClusterConvergenceStatement := by
  intro E _ K F z hK hmem hF hstep hcluster
  have hnear (r : ℝ) (hr : 0 < r) : ∀ᶠ n in atTop, ∃ u ∈ F, dist (z n) u < r := by
    by_contra hnot
    obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hnot)
    obtain ⟨u, _, ψ, hψ, hu⟩ := hK.tendsto_subseq (fun n ↦ hmem (φ n))
    have huF : u ∈ F := hcluster u (φ ∘ ψ) (hφ.comp hψ) hu
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu r hr
    exact hbad (ψ N) ⟨u, huF, hN N le_rfl⟩
  obtain ⟨u, _, φ, hφ, hu⟩ := hK.tendsto_subseq hmem
  refine ⟨u, hcluster u φ hφ hu, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  let T : Set E := F \ {u}
  have hT : T.Finite := hF.sdiff
  have huT : u ∉ T := by simp [T]
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp (hT.isClosed.isOpen_compl.mem_nhds huT)
  let r := min (δ / 4) (ε / 2)
  have hr : 0 < r := by dsimp only [r]; positivity
  have hrδ : 3 * r < δ := by
    have h := min_le_left (δ / 4) (ε / 2)
    linarith only [h, hδ]
  have hrε : r < ε := by
    have h := min_le_right (δ / 4) (ε / 2)
    linarith only [h, hε]
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hnear r hr)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hstep r hr
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hu r hr
  let j := max (max N₁ N₂) N₃
  have hj₁ : N₁ ≤ φ j := ((le_max_left _ _).trans (le_max_left _ _)).trans (hφ.id_le j)
  have hj₂ : N₂ ≤ φ j := ((le_max_right _ _).trans (le_max_left _ _)).trans (hφ.id_le j)
  have hj₃ : N₃ ≤ j := le_max_right _ _
  have hstay (n : ℕ) (hn : φ j ≤ n) : dist (z n) u < r := by
    induction n, hn using Nat.le_induction with
    | base => exact hN₃ j hj₃
    | succ n hn ih =>
        obtain ⟨v, hvF, hvn⟩ := hN₁ (n + 1) (hj₁.trans (hn.trans (Nat.le_succ n)))
        have hstepn : dist (z (n + 1)) (z n) < r := by
          simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hN₂ n (hj₂.trans hn)
        have hvu : v = u := by
          by_contra hvu
          have hvT : v ∈ T := ⟨hvF, by simpa using hvu⟩
          have hdist : dist v u < δ := by
            have htri := dist_triangle4 v (z (n + 1)) (z n) u
            rw [dist_comm v (z (n + 1))] at htri
            linarith only [htri, hvn, hstepn, ih, hrδ]
          exact (hb (Metric.mem_ball.mpr hdist)) hvT
        simpa only [hvu] using hvn
  exact ⟨φ j, fun n hn ↦ (hstay n hn).trans hrε⟩

theorem sixNodeRootPairConvergence : sixNodeRootPairConvergenceStatement := by
  intro e₂ e₃ e₄ e₅ ρ σ
  dsimp only
  intro h23 h45 hbound hstep hlimit
  let z := fun n ↦ (ρ n, σ n)
  let F : Set (ℝ × ℝ) := {(e₃, e₄), (e₂, e₅)}
  have hF : F.Finite := (finite_singleton (e₂, e₅)).insert (e₃, e₄)
  have hcluster (u : ℝ × ℝ) (φ : ℕ → ℕ) (hφ : StrictMono φ) (hu : Tendsto (z ∘ φ) atTop (𝓝 u)) :
      u ∈ F := by
    rcases hlimit u φ hφ hu with ⟨hρ₃ | hσ₅, hρ₂ | hσ₄⟩
    · exact ((ne_of_lt h23) (hρ₂.symm.trans hρ₃)).elim
    · exact Or.inl (Prod.ext hρ₃ hσ₄)
    · exact Or.inr (Prod.ext hρ₂ hσ₅)
    · exact ((ne_of_lt h45) (hσ₄.symm.trans hσ₅)).elim
  obtain ⟨u, huF, hu⟩ := compactFiniteClusterConvergence (ℝ × ℝ) (closure (range z)) F z
    hbound.isCompact_closure (fun n ↦ subset_closure (mem_range_self n)) hF hstep hcluster
  exact ⟨u, by simpa only [F, mem_insert_iff, mem_singleton_iff] using huF, hu,
    continuous_fst.continuousAt.tendsto.comp hu, continuous_snd.continuousAt.tendsto.comp hu⟩

end RestartedCG

#print axioms RestartedCG.compactFiniteClusterConvergence
#print axioms RestartedCG.sixNodeRootPairConvergence
