module

public import RestartedCG.CanonicalAffineReturnExtensionStatement
public import RestartedCG.FiniteAffineWeightChart
public import RestartedCG.LipschitzExtensionNearCompact
public import RestartedCG.SupportedWeightReturn

@[expose] public section


open Filter Set ProofProject
open scoped BigOperators NNReal Topology

namespace RestartedCG

theorem canonicalAffineReturnExtension.{u} : CanonicalAffineReturnExtension.{u} := by
  intro ι _ _ s lam p K hs hlam hlamPos hK W D T hSupport G
  obtain ⟨hSum, _, hWD, hW, hD, _⟩ := finiteAffineWeightChart p
  have hReg (v) (hv : v ∈ K) := by
    obtain ⟨hn, h0, h1⟩ := hSupport v hv
    exact supportedWeightReturnRegularity s lam (W v) hs hlam hlamPos hn (hSum v) h0 h1
  have hAnalytic (v) (hv : v ∈ K) : AnalyticAt ℝ G v := by
    have hT₂ : AnalyticAt ℝ (T ∘ T) (W v) := (hReg v hv).2.2.2.2.2.2.1
    have hInner : AnalyticAt ℝ ((T ∘ T) ∘ W) v := hT₂.comp (hW v)
    have hOuter : AnalyticAt ℝ D (((T ∘ T) ∘ W) v) := hD _
    have h := hOuter.comp hInner
    exact h
  obtain ⟨U, L, F, hU, hKU, hF, hEq⟩ :=
    lipschitzExtensionNearCompact _ G K hK (fun v hv ↦ (hAnalytic v hv).contDiffAt)
  let O := {v | canonicalResidualEnergy s lam (T (W v)) ≠ 0}
  have hKO : K ⊆ interior O := by
    intro v hv
    have hphase := (hReg v hv).2.1
    have hzero : (canonicalMonicPolynomial s lam (T (W v))).eval 0 ≠ 0 :=
      (mul_ne_zero_iff.mp hphase.polynomial_zero_sign.ne').2
    have hE : AnalyticAt ℝ (canonicalResidualEnergy s lam) (T (W v)) :=
      analyticAt_canonicalResidualEnergy s lam hphase.det_pos.ne' hzero
    have hT : AnalyticAt ℝ T (W v) := (hReg v hv).1.map_analytic
    have hET : AnalyticAt ℝ (canonicalResidualEnergy s lam ∘ T) (W v) := hE.comp hT
    have hComp := hET.comp (hW v)
    have hEvent := hComp.continuousAt.eventually_ne hphase.residual_energy_pos.ne'
    exact mem_interior_iff_mem_nhds.mpr hEvent
  refine ⟨U ∩ interior O, L, F, hU.inter isOpen_interior, fun v hv ↦ ⟨hKU hv, hKO hv⟩,
    hF, hEq.mono inter_subset_left, ?_, hAnalytic⟩
  intro v hv
  rw [← hEq hv.1]
  have hval : v ∈ O := interior_subset hv.2
  change W (D (T (T (W v)))) = T (T (W v))
  exact hWD _ (generalSquaredWeightMap_sum hval)

end RestartedCG
