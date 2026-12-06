module

public import RestartedCG.PrescribedEvenWeightNonconvergenceStatement
public import RestartedCG.QuarticExamplePhase

@[expose] public section


open Filter
open scoped Topology

namespace ForsytheCG

theorem prescribedEvenWeightNonconvergence : PrescribedEvenWeightNonconvergence := by
  intro E _ _ a γ z W i T q ξ Δ' hT hγ hPer hFourier hRoot hDer hTend hW hAffine
  let η := fun k ↦ Real.sqrt (W k i)
  have hSq (k : ℕ) : η k^2 = W k i := Real.sq_sqrt (hW k).le
  have hErr : Tendsto (fun k ↦ a (z k)-a (γ (prescribedHarmonicTime k))) atTop (𝓝 0) := by
    have h := a.continuous.continuousAt (x := (0 : E)).tendsto.comp hTend
    simpa only [Function.comp_def,map_sub,map_zero] using h
  have hConst : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hG : ∀ k, η k^2 = prescribedCoreWeight q ξ Δ' (a (z k))+0 := by
    intro k
    rw [add_zero,hSq,hAffine k]
  obtain ⟨u,v,huv,j₁,j₂,hj₁,hj₂,h₁,h₂⟩ :=
    prescribedPhaseVisibleNonconvergence (a ∘ γ) (fun k ↦ a (z k)) η (fun _ ↦ 0) T q ξ Δ'
      hT (a.continuous.comp hγ) (fun t ↦ congrArg a (hPer t)) hFourier hRoot hDer hErr hConst hG
  rintro ⟨limit,hlim⟩
  have hCoord : Tendsto (fun k ↦ W k i) atTop (𝓝 (limit i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hlim
  have hlim₁ : Tendsto (fun k ↦ W (j₁ k) i) atTop (𝓝 (limit i)) := hCoord.comp hj₁
  have hlim₂ : Tendsto (fun k ↦ W (j₂ k) i) atTop (𝓝 (limit i)) := hCoord.comp hj₂
  have hu : u = limit i := tendsto_nhds_unique (by simpa only [hSq] using h₁) hlim₁
  have hv : v = limit i := tendsto_nhds_unique (by simpa only [hSq] using h₂) hlim₂
  exact huv (hu.trans hv.symm)

end ForsytheCG
