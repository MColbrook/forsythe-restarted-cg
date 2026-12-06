module

public import RestartedCG.CompactSequenceClusterSetStatement

@[expose] public section


open Filter Set
open scoped Topology

namespace RestartedCG

theorem compactSequenceClusterSet.{u} : CompactSequenceClusterSet.{u} := by
  intro E _ x S hS hx K
  have hKS : K ⊆ S := fun p hp =>
    hS.isClosed.mem_of_mapClusterPt hp (Eventually.of_forall hx)
  have hK : IsCompact K := hS.of_isClosed_subset isClosed_setOfPred_clusterPt hKS
  have hne : K.Nonempty := by
    obtain ⟨p, _, φ, hφ, hp⟩ := hS.tendsto_subseq hx
    exact ⟨p, MapClusterPt.of_comp hφ.tendsto_atTop hp.mapClusterPt⟩
  have hNear (U : Set E) (hU : IsOpen U) (hKU : K ⊆ U) :
      ∀ᶠ n in atTop, x n ∈ U := by
    have h := hS.tendsto_nhdsSet_of_mapClusterPt (s' := K) (Eventually.of_forall hx)
      (fun _ _ hc ↦ hc)
    exact h.eventually (hU.mem_nhdsSet.mpr hKU)
  refine ⟨hK, hne, hKS, hNear, ?_, ?_⟩
  · intro p
    exact ⟨fun hp ↦ MapClusterPt.tendsto_subseq hp,
      fun ⟨φ, hφ, hp⟩ ↦ MapClusterPt.of_comp hφ.tendsto_atTop hp.mapClusterPt⟩
  · intro f c hf hConst
    rw [Metric.tendsto_atTop]
    intro ε hε
    let U := f ⁻¹' Metric.ball c ε
    have hU : IsOpen U := Metric.isOpen_ball.preimage hf
    have hKU : K ⊆ U := by
      intro p hp
      change dist (f p) c < ε
      rw [hConst p hp, dist_self]
      exact hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hNear U hU hKU)
    exact ⟨N, fun n hn ↦ hN n hn⟩

end RestartedCG
