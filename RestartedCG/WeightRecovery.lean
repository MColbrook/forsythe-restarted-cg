module

public import RestartedCG.WeightRecoveryStatement

@[expose] public section


open Filter
open scoped Topology

namespace ForsytheCG

theorem weightRecoveryFromDualLimits : WeightRecoveryFromDualLimits := by
  intro ι _ w p K H c pe po KL h hh _ hprod hp hw hH hpe hpo hK
  have recover (j : ℕ → ℕ) (hj : Tendsto j atTop atTop)
      (pLimit : ι → ℝ) (hpLimit : ∀ x, pLimit x ≠ 0)
      (hpTendsto : ∀ x, Tendsto (fun n ↦ p (j n) x) atTop (𝓝 (pLimit x))) :
      Tendsto (w ∘ j) atTop (𝓝 (fun x ↦ h * (c x * KL x) / pLimit x)) := by
    apply tendsto_pi_nhds.2
    intro x
    have hnum : Tendsto (fun n ↦ H (j n) * (c x * K (j n) x)) atTop
        (𝓝 (h * (c x * KL x))) :=
      (hH.comp hj).mul (tendsto_const_nhds.mul ((hK x).comp hj))
    apply (hnum.div (hpTendsto x) (hpLimit x)).congr'
    exact Eventually.of_forall fun n ↦ (eq_div_iff (hp (j n) x)).2 (hw (j n) x) |>.symm
  have hj (r : ℕ) : Tendsto (fun n : ℕ ↦ 2 * n + r) atTop atTop := by
    rw [tendsto_atTop]
    intro n
    exact eventually_ge_atTop n |>.mono fun m hm ↦ by omega
  constructor
  · have hp0 (x : ι) : pe x ≠ 0 := by
      intro hz
      have h0 := hprod x
      rw [hz, zero_mul] at h0
      exact hh.ne' h0.symm
    simpa only [Function.comp_def, add_zero] using
      recover (fun n ↦ 2 * n + 0) (hj 0) pe hp0 (by simpa only [add_zero] using hpe)
  · have hp0 (x : ι) : po x ≠ 0 := by
      intro hz
      have h0 := hprod x
      rw [hz, mul_zero] at h0
      exact hh.ne' h0.symm
    simpa only [Function.comp_def] using recover (fun n ↦ 2 * n + 1) (hj 1) po hp0 hpo

end ForsytheCG
