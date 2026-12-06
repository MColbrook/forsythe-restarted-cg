module

public import RestartedCG.PrescribedPeriodicL2BoundsStatement

@[expose] public section


open MeasureTheory Set
open scoped ENNReal

namespace ForsytheCG

theorem prescribedPeriodicL2Bound : PrescribedPeriodicL2Bound := by
  intro Z _ g B hB hg
  have h := Lp.norm_le_of_ae_bound hB hg
  have hV : (volume : Measure PrescribedPeriodCircle) univ = ENNReal.ofReal (2*Real.pi) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  change ‖g‖ ≤ ((volume : Measure PrescribedPeriodCircle) univ).toReal ^
    ((2 : ℝ≥0∞).toReal)⁻¹ * B at h
  rw [hV, ENNReal.toReal_ofReal Real.two_pi_pos.le, ENNReal.toReal_ofNat] at h
  rwa [Real.sqrt_eq_rpow, one_div] 

theorem prescribedPeriodicL2DerivativeDifference : PrescribedPeriodicL2DerivativeDifference := by
  intro X Z _ _ _ _ L M A B C hC hL hM hAB
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) hC)
  intro v
  have hValue : ∀ᵐ θ ∂(volume : Measure PrescribedPeriodCircle), ‖((L-M) v) θ‖ ≤ C*‖v‖ := by
    rw [ContinuousLinearMap.sub_apply]
    filter_upwards [Lp.coeFn_sub (L v) (M v), hL v, hM v, hAB] with θ he hl hm hab
    have hPoint : (L v-M v) θ = A θ v-B θ v := by
      change (L v-M v) θ = (L v) θ-(M v) θ at he
      rw [he, hl, hm]
    rw [hPoint, ← ContinuousLinearMap.sub_apply]
    exact ((A θ-B θ).le_opNorm _).trans (mul_le_mul_of_nonneg_right hab (norm_nonneg v))
  exact (prescribedPeriodicL2Bound Z ((L-M) v) (C*‖v‖) (mul_nonneg hC (norm_nonneg _)) hValue).trans_eq
    (mul_assoc _ _ _).symm

end ForsytheCG
