module

public import RestartedCG.HarmonicPhaseStatement
public import ProofProject.PeriodicShadowNonconvergence

@[expose] public section


open Filter
open scoped Topology

namespace ForsytheCG

theorem harmonicPhaseAccumulation : HarmonicPhaseAccumulation := by
  intro N coordinate profile p T hT hp hperiod hsample hshadow φ
  obtain ⟨k, hk, hcross⟩ :=
    ProofProject.exists_subsequence_tendsto_periodic_phase_of_vanishing_mesh
      (ProofProject.harmonicMeshTime_monotone N)
      (ProofProject.harmonicMeshTime_tendsto_atTop N)
      (ProofProject.harmonicMeshTime_mesh_tendsto_zero N) φ T hT
  have hprofile := ProofProject.tendsto_periodic_profile_along_crossing hp hperiod hcross
  have hsampled : Tendsto (profile ∘ k) atTop (𝓝 (p φ)) := by
    simpa only [Function.comp_def, Function.comp_apply, hsample] using hprofile
  exact ⟨k, hk, by
    simpa only [Function.comp_def, Function.comp_apply, sub_add_cancel, zero_add] using
      (hshadow.comp hk).add hsampled⟩

end ForsytheCG
