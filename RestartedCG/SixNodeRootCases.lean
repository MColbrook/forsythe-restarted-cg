module

public import RestartedCG.SixNodeRootCasesStatement
public import RestartedCG.RootPairConvergence

@[expose] public section


open Filter
open scoped Topology

namespace RestartedCG

theorem sixNodeRootCases : SixNodeRootCases := by
  classical
  intro a b c d ρ σ left right z hab hcd hBound hInc hMin hMax hAlt
  let K : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc c d
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hMem (n : ℕ) : z n ∈ K := hBound n
  have hSingle (v : ℝ × ℝ) (h :
      ∀ u : ℝ × ℝ, ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (z ∘ φ) atTop (𝓝 u) → u = v) :
      Tendsto ρ atTop (𝓝 v.1) ∧ Tendsto σ atTop (𝓝 v.2) := by
    obtain ⟨u, hu, hZ⟩ := compactFiniteClusterConvergence (ℝ × ℝ) K {v} z hK hMem
      (Set.finite_singleton _) hInc
      (fun u φ hφ hu ↦ Set.mem_singleton_iff.mpr (h u φ hφ hu))
    have hEq := Set.mem_singleton_iff.mp hu
    rw [hEq] at hZ
    exact ⟨continuous_fst.continuousAt.tendsto.comp hZ, continuous_snd.continuousAt.tendsto.comp hZ⟩
  by_cases hL : left
  · by_cases hR : right
    · have hBdd : Bornology.IsBounded (Set.range z) :=
        hK.isBounded.subset (Set.range_subset_iff.mpr hMem)
      obtain ⟨u, _, _, hr, hs⟩ := sixNodeRootPairConvergence a b c d ρ σ hab hcd hBdd
        hInc
        (fun u φ hφ h ↦ ⟨(hAlt u φ hφ h).1 hL, (hAlt u φ hφ h).2 hR⟩)
      exact ⟨u.1, u.2, hr, hs⟩
    · obtain ⟨s, hs, hSLim⟩ := hMax hR
      refine ⟨b, s, hSingle (b, s) (fun u φ hφ h ↦ ?_)⟩
      have hS : u.2 = s := tendsto_nhds_unique (continuous_snd.continuousAt.tendsto.comp h)
        (hSLim.comp hφ.tendsto_atTop)
      have hRho : u.1 = b := ((hAlt u φ hφ h).1 hL).resolve_right (fun h ↦ hs.ne (hS.symm.trans h))
      exact Prod.ext hRho hS
  · obtain ⟨r, hr, hRLim⟩ := hMin hL
    by_cases hR : right
    · refine ⟨r, c, hSingle (r, c) (fun u φ hφ h ↦ ?_)⟩
      have hRho : u.1 = r := tendsto_nhds_unique (continuous_fst.continuousAt.tendsto.comp h)
        (hRLim.comp hφ.tendsto_atTop)
      have hSigma : u.2 = c :=
        ((hAlt u φ hφ h).2 hR).resolve_left (fun h ↦ hr.ne (h.symm.trans hRho))
      exact Prod.ext hRho hSigma
    · obtain ⟨s, hs, hSLim⟩ := hMax hR
      exact ⟨r, s, hRLim, hSLim⟩

end RestartedCG
