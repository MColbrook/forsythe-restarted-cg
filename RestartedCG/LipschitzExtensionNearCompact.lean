module

public import RestartedCG.LipschitzExtensionNearCompactStatement

@[expose] public section


open Filter Set
open scoped NNReal Topology

namespace RestartedCG

theorem lipschitzExtensionNearCompact.{u,v} : LipschitzExtensionNearCompact.{u,v} := by
  intro ι _ E _ _ _ f P hP hDiff
  choose K V hV hLip using fun p : P ↦ (hDiff p p.property).exists_lipschitzOnWith
  let U := ⋃ p : P, interior (V p)
  have hU : IsOpen U := isOpen_iUnion fun _ ↦ isOpen_interior
  have hPU : P ⊆ U := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (hV ⟨x, hx⟩)⟩
  obtain ⟨Q, hQ, hPQ, hQU⟩ := exists_compact_between hP hU hPU
  have hLocal : LocallyLipschitzOn Q f := by
    intro x hx
    obtain ⟨p, hp⟩ := mem_iUnion.mp (hQU hx)
    exact ⟨K p, V p, nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp hp), hLip p⟩
  obtain ⟨L, hL⟩ := hLocal.exists_lipschitzOnWith_of_compact hQ
  obtain ⟨g, hg, heq⟩ := hL.extend_pi
  exact ⟨interior Q, L, g, isOpen_interior, hPQ, hg, heq.mono interior_subset⟩

end RestartedCG
