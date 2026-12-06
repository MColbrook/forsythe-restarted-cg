module

public import RestartedCG.PeriodicTailStatement

@[expose] public section


namespace RestartedCG

open MeasureTheory Set Filter
open scoped Topology

theorem periodicTail : periodicTailStatement := by
  intro E _ _ _ f x T hT hf hfPer hxPer hx t
  let g : ℝ → E := fun s ↦ Real.exp (-s) • f (t + s)
  let z : ℝ → E := fun s ↦ Real.exp (-s) • x (t + s)
  obtain ⟨C, hC⟩ := (hfPer.isBounded_of_continuous hT.ne' hf).exists_norm_le
  have hgc : Continuous g :=
    (Real.continuous_exp.comp continuous_neg).smul (hf.comp (continuous_const.add continuous_id))
  have hg : IntegrableOn g (Ioi 0) := by
    apply ((integrableOn_exp_neg_Ioi 0).const_mul C).mono' hgc.aestronglyMeasurable
    apply ae_of_all
    intro s
    rw [show ‖g s‖ = Real.exp (-s) * ‖f (t + s)‖ by
      simp [g, norm_smul, Real.norm_eq_abs]]
    exact (mul_le_mul_of_nonneg_left (hC _ (mem_range_self _)) (Real.exp_pos _).le).trans_eq
      (mul_comm _ _)
  have hxd : Differentiable ℝ x := fun s ↦ (hx s).differentiableAt
  have hxc : Continuous x := hxd.continuous
  obtain ⟨M, hM⟩ := (hxPer.isBounded_of_continuous hT.ne' hxc).exists_norm_le
  have hz : Tendsto z atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun s : ℝ ↦ Real.exp (-s) * M) _
      (by simpa only [zero_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const M)
    intro s
    rw [show ‖z s‖ = Real.exp (-s) * ‖x (t + s)‖ by
      simp [z, norm_smul, Real.norm_eq_abs]]
    exact mul_le_mul_of_nonneg_left (hM _ (mem_range_self _)) (Real.exp_pos _).le
  have hder (s : ℝ) : HasDerivAt z (g s) s := by
    have he : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg
    have hxt : HasDerivAt (fun r ↦ x (t + r)) (x (t + s) + f (t + s)) s := by
      simpa only [Function.comp_def, id_eq, one_smul] using
        (hx (t + s)).scomp s ((hasDerivAt_id s).const_add t)
    apply (he.smul hxt).congr_deriv
    dsimp only [g]
    rw [smul_add, neg_smul]
    abel
  refine ⟨hg, ?_⟩
  have hIntegral := integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ ↦ hder s) hg hz
  simp only [zero_sub, z, neg_zero, Real.exp_zero, one_smul, add_zero] at hIntegral
  simpa only [neg_neg] using (congrArg (fun y : E ↦ -y) hIntegral).symm

end RestartedCG

#print axioms RestartedCG.periodicTail
