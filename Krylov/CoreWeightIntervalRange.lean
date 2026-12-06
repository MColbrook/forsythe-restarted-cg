module

public import Krylov.ShadowObservables

@[expose] public section

namespace KrylovAnalysis.CoreWeightIntervals

open Filter Set
open scoped Topology

/-- A continuous, nonconstant real periodic profile has a nondegenerate closed interval
as its range. The endpoints belong to the range. -/
theorem periodicRange {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hc : Continuous f) (hp : Function.Periodic f T) (hd : ∃ t u, f t ≠ f u) :
    ∃ a b : ℝ, a < b ∧ range f = Icc a b := by
  have hK := hp.compact_of_continuous hT.ne' hc
  obtain ⟨a, ha⟩ := hK.exists_isLeast (range_nonempty f)
  obtain ⟨b, hb⟩ := hK.exists_isGreatest (range_nonempty f)
  have hab : a ≤ b := ha.2 hb.1
  refine ⟨a, b, lt_of_le_of_ne hab ?_, Set.Subset.antisymm (fun x hx ↦ ⟨ha.2 hx, hb.2 hx⟩) ?_⟩
  · rintro rfl
    obtain ⟨t, u, htu⟩ := hd
    exact htu ((le_antisymm (hb.2 (mem_range_self _)) (ha.2 (mem_range_self _))).trans
      (le_antisymm (ha.2 (mem_range_self _)) (hb.2 (mem_range_self _))))
  · exact (isPreconnected_range hc).ordConnected.out ha.1 hb.1

/-- A logarithmically sampled periodic orbit and an observation with a common
subsequential limit at each phase have the same set of limiting observations. -/
theorem sampledRange {E : Type*} [MetricSpace E] {γ : ℝ → E} {T : ℝ}
    {N : ℕ} (hN : 1 ≤ N) (hT : 0 < T) (hc : Continuous γ) (hp : Function.Periodic γ T)
    {W : ℕ → ℝ} {f : ℝ → ℝ}
    (hobs : ∀ (j : ℕ → ℕ) (t : ℝ), StrictMono j →
      Tendsto (fun k ↦ γ (logClock N (j k))) atTop (𝓝 (γ t)) →
      Tendsto (fun k ↦ W (j k)) atTop (𝓝 (f t))) :
    limitSet W = range f := by
  ext l
  constructor
  · rintro ⟨j, hj, hlim⟩
    obtain ⟨_, ⟨t, rfl⟩, v, hv, hphase⟩ :=
      (hp.compact_of_continuous hT.ne' hc).tendsto_subseq
        (fun k ↦ mem_range_self (f := γ) (logClock N (j k)))
    exact ⟨t, tendsto_nhds_unique (hobs (j ∘ v) t (hj.comp hv) hphase)
      (hlim.comp hv.tendsto_atTop)⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨j, hj, hphase⟩ := logProfile (φ := 0) hN hT hc hp t
    exact ⟨j, hj, hobs j t hj (by simpa using hphase)⟩

end KrylovAnalysis.CoreWeightIntervals
