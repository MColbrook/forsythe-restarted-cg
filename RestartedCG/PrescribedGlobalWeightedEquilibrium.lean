module

public import RestartedCG.PrescribedGlobalWeightedEquilibriumStatement
public import RestartedCG.PrescribedAnalyticWeightField
public import RestartedCG.PrescribedNewtonParameterInterval
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section


open Filter Set
open scoped Topology

namespace ForsytheCG

open ProofProject

theorem prescribedGlobalWeightedEquilibrium : PrescribedGlobalWeightedEquilibrium := by
  intro α c v qStar omega d hd z hZ hZero
  let U := interior restartFourQInterval
  let p := fun q ↦ (q,z q)
  let G := prescribedLeadingWeightField d
  have hq : d.qStar ∈ U := prescribedNewtonParameterInterval d hd
    ⟨sub_le_self _ (zpow_pos (by norm_num) _).le,le_add_of_nonneg_right (zpow_pos (by norm_num) _).le⟩
  have hU : IsPreconnected U := by
    unfold U restartFourQInterval
    rw [interior_Icc]
    exact (convex_Ioo _ _).isPreconnected
  have hA : AnalyticOnNhd ℝ (G ∘ p) U := by
    intro q hq
    have hp : AnalyticAt ℝ p q := analyticAt_id.prod (hZ q hq)
    have h0 : |z q 0-α q| ≤ supplementDyadic (-24) := by
      change |α q-α q| ≤ _
      rw [sub_self,abs_zero]
      exact (zpow_pos (by norm_num) _).le
    have hG : AnalyticAt ℝ G (p q) :=
      prescribedAnalyticWeightField α c v qStar omega hd q (interior_subset hq) (z q) h0
    exact AnalyticAt.comp (f := p) (g := G) (x := q) hG hp
  have hz : AnalyticOnNhd ℝ (fun _ : ℝ ↦ (0 : Fin 7 → ℝ)) U := fun _ _ ↦ analyticAt_const
  exact hA.eqOn_of_preconnected_of_eventuallyEq hz hU hq hZero

end ForsytheCG
