module
public import Krylov.ShadowFlowContract
public import Krylov.ShadowFlowMesh
public import Krylov.ShadowSmoothTube

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace KrylovAnalysis.FlowComparison

-- The order reduction used in ShadowResult.fullShadowing applies to the
-- comparison at one step and at one period.
theorem consistencyMin {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {G : E → E} {F : ℕ → E → E} {α : ℝ}
    (hf : ∃ A : ℝ,0≤A ∧ ∃ n₀ : ℕ,1≤n₀ ∧ ∀ n≥n₀,
      ContDiffOn ℝ 1 (F n) U ∧ ∀ x∈U,
      ‖F n x-(x+(n:ℝ)⁻¹ • G x)‖ ≤ A/(n:ℝ)^(1+α) ∧
      ‖fderiv ℝ (F n) x-(1+(n:ℝ)⁻¹ • fderiv ℝ G x)‖ ≤ A/(n:ℝ)^(1+α)) :
    Consistency U G F (min α 1) := by
  obtain ⟨A,hA,n₀,hn₀,hF⟩ := hf
  refine ⟨A,hA,n₀,hn₀,fun n hn ↦ ⟨(hF n hn).1,fun x hx ↦ ?_⟩⟩
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn₀.trans hn
  have hnpos : (0:ℝ)<n := zero_lt_one.trans_le hn1
  have hp : (n:ℝ)^(min α 1)≤(n:ℝ)^α := Real.rpow_le_rpow_of_exponent_le hn1 (min_le_left _ _)
  have bound : A/(n:ℝ)^(1+α)≤A*(((n:ℝ)⁻¹^(min α 1))*(n:ℝ)⁻¹) := by
    rw [Real.rpow_add hnpos,Real.rpow_one,div_eq_mul_inv,mul_inv_rev,Real.inv_rpow hnpos.le]
    gcongr
  exact ⟨((hF n hn).2 x hx).1.trans bound,((hF n hn).2 x hx).2.trans bound⟩

/-- The harmonic blocks converge in value and in derivative to the nonlinear
time-T map throughout any closed ball on which the indicated flow exists.
The same constants apply to all points of the ball. -/
theorem flowBlocks : KrylovTheorems.FlowBlocks := by
  intro E _ _ _ U G F p r T α V Φ hU hG _ hT hα hV hKV hDom hΦ ode initial hf
  obtain ⟨s,M,hs,hM,tube⟩ := smoothTube hU hG (isCompact_closedBall p r)
    (show 0≤T+1 by linarith) hV hKV hDom hΦ ode initial
  exact flowBlock U G F Φ (Metric.closedBall p r) T (min α 1) s M hU hT (lt_min hα zero_lt_one)
    (min_le_right _ _) hs hM tube (consistencyMin hf)

#print axioms flowBlocks

end KrylovAnalysis.FlowComparison
