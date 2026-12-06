module

public import ProofProject.TwoRestartGeneralPureNormalDecodedReturn

@[expose] public section


/-!
# Exact decoded fixed point on a regular zero-normal sheet

This module extracts the base-point identity used inside the arbitrary-restart
pure-normal derivative calculation. It is stated separately so the physical-return composition can reuse the normalization argument.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

namespace TwoRestartPhaseTwoStepRegularData

/-- On a regular zero-normal sheet, the normalized monic two-block return
decodes to the original coefficient state. -/
theorem decodedMonicTwoBlockReturn_eq
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q : ℝ} {c : TwoRestartPhaseCoefficientState r}
    (h : TwoRestartPhaseTwoStepRegularData source q c)
    (hU : twoRestartPhaseFactorU
      (scalarHopfDelta source.germ.coreRoot q) c.1
      (generalMonicPolynomial r c.2)
      (twoRestartPhasePartnerPolynomial source q c.1
        (generalMonicPolynomial r c.2)) = 0)
    (hroot_ne : ∀ i : Fin (r + 2), source.germ.coreRoot q i ≠ c.1) :
    twoRestartPhaseWeightToCoefficientChart source q
        (twoRestartPhaseMonicTwoBlockReturn source q c) = c := by
  let returnWeight := twoRestartPhaseMonicTwoBlockReturn source q c
  have hshapeZero := twoRestartGeneralPureNormal_shapes_zero
    (u := (0 : ℝ))
    (v := (0 : TwoRestartPhaseCoefficientState r))
    h.parameter_mem h.incoming_eval_ne h.partner_raw_det_ne h.factorC_ne
      hU hroot_ne
  have hsum : ∑ i : Fin (r + 2),
      twoRestartPhaseCoefficientChartToWeight source q c i = 1 := by
    simpa only [twoRestartPhaseCoefficientChartToWeight] using
      twoRestartPhaseCoefficientWeight_sum_eq_one h.incoming_raw_sum_ne
  have hreturnNormalized : returnWeight = fun i ↦
      twoRestartGeneralPureNormalReturnShapeCurve
          source q c 0 0 i /
        ∑ j, twoRestartGeneralPureNormalReturnShapeCurve
          source q c 0 0 j := by
    have ht := twoRestartPhase_monicSquaredWeightReturn_eq_normalized_shape
      h.parameter_mem h.incoming_eval_ne h.incoming_raw_sum_ne
        h.incoming_weight_det_ne h.partner_raw_det_ne
        (by simpa only [twoRestartGeneralFactorC] using h.factorC_ne)
        h.partner_eval_ne h.successor_raw_sum_ne h.successor_weight_det_ne
        h.incoming_energy_ne h.successor_energy_ne
        (Cscale := twoRestartGeneralFactorC source q c) h.factorC_ne
    simpa only [returnWeight, twoRestartPhaseMonicTwoBlockReturn,
      twoRestartGeneralPureNormalReturnShapeCurve, zero_smul,
      add_zero] using ht
  have hreturn : returnWeight =
      twoRestartPhaseCoefficientChartToWeight source q c := by
    have hshape₀ : twoRestartGeneralPureNormalReturnShapeCurve
        source q c 0 0 =
          twoRestartPhaseCoefficientChartToWeight source q c := by
      simpa only using hshapeZero.1
    rw [hreturnNormalized, hshape₀, hsum]
    funext i
    simp
  change twoRestartPhaseWeightToCoefficientChart source q
      returnWeight = c
  rw [hreturn]
  exact twoRestartPhaseWeightToCoefficientChart_chartToWeight
    h.parameter_mem h.incoming_eval_ne h.incoming_raw_sum_ne
      h.incoming_weight_det_ne

end TwoRestartPhaseTwoStepRegularData

end

end ProofProject
