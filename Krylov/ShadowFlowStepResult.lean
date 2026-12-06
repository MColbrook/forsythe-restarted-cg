module
public import Krylov.ShadowFlowStepContract
public import Krylov.ShadowFlowLocalStep
public import Krylov.ShadowFlowResult

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace KrylovAnalysis.FlowComparison

theorem localFlowSteps : KrylovTheorems.LocalFlowSteps := by
  intro E _ _ _ U G F p r T α V Φ hU hG _ hT hα hV hKV hDom hΦ ode initial hf
  obtain ⟨s,M,hs,hM,tube⟩ := smoothTube hU hG (isCompact_closedBall p r)
    (show 0≤T+1 by linarith) hV hKV hDom hΦ ode initial
  obtain ⟨A,hA,n₀,hn₀,step⟩ := localFlowStep hT (lt_min hα zero_lt_one) (min_le_right _ _)
    hs hM tube (consistencyMin hf)
  refine ⟨A,hA,n₀,hn₀,fun n hn x hx ↦ ?_⟩
  have res := step n hn x hx
  rw [Prod.norm_def,max_le_iff,Real.inv_rpow (Nat.cast_nonneg n),←div_eq_mul_inv] at res
  exact res

#print axioms localFlowSteps
end KrylovAnalysis.FlowComparison
