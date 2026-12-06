module
public import Krylov.ShadowIncrementContract
public import RestartedCG.PeriodicOrbitTube

@[expose] public section
noncomputable section
open Set Filter ForsytheCG
open scoped Topology
namespace KrylovAnalysis

theorem sharpIncrements : KrylovTheorems.SharpIncrements := by
  intro E _ _ _ U G F γ T α hU hG hT periodic ode hα err
  obtain ⟨M,hM,n₀,hn₀,hF⟩ := err
  obtain ⟨r,L,hr,hL,tube⟩ := periodicOrbitTubeBounds E U G γ T hU hG hT periodic ode
  refine ⟨M+L,by linarith,?_⟩
  intro N z τ step hz
  filter_upwards [hz.eventually_lt_const hr,eventually_ge_atTop n₀] with k close big
  let n := N+k
  have hn : n₀≤n := big.trans (Nat.le_add_left _ _)
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn₀.trans hn
  have hnpos : (0:ℝ)<n := zero_lt_one.trans_le hn1
  have member : z k∈Metric.closedBall (γ (τ k)) r := by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using close.le
  have hpow : (n:ℝ)≤(n:ℝ)^(1+α) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 (show 1≤1+α by linarith)
  have fval := (hF n hn (z k) (tube.ball_subset _ member)).trans (div_le_div_of_nonneg_left hM hnpos hpow)
  have gval := tube.value_bound _ _ member
  rw [step]
  calc
    ‖F (N+k) (z k)-z k‖ ≤ ‖F n (z k)-(z k+(n:ℝ)⁻¹ • G (z k))‖ +
        ‖(z k+(n:ℝ)⁻¹ • G (z k))-z k‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ M/(n:ℝ)+L/(n:ℝ) := by
      refine add_le_add fval ?_
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hnpos),
        div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left gval (inv_nonneg.mpr hnpos.le)
    _ = _ := (add_div _ _ _).symm

#print axioms sharpIncrements
end KrylovAnalysis
