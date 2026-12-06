module

public import ProofProject.RestartFourPhaseOpenAnalyticData

@[expose] public section


/-!
# Normalized incoming analytic data

This module gives the determinant, energy, and zero-evaluation functions
after the raw coordinate chart has been established.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

structure RestartFourPhaseRawAnalyticData
    (d : RestartFourAlgebraicData)
    (p : RestartFourParameterCoefficientState) : Prop where
  incomingEval : ∀ i : Fin 6,
    AnalyticAt ℝ (fun qc ↦ restartFourPhaseIncomingEval d qc i) p
  raw : ∀ i : Fin 6, AnalyticAt ℝ
    (fun qc ↦ restartFourPhaseCoefficientRawWeight d qc.1 qc.2.1
      (generalMonicPolynomial 4 qc.2.2) i) p
  rawSum : AnalyticAt ℝ (restartFourPhaseIncomingRawSum d) p
  weight : ∀ i : Fin 6, AnalyticAt ℝ
    (fun qc ↦ restartFourPhaseCoefficientChartToWeight d qc.1 qc.2 i) p
  weightDet : AnalyticAt ℝ (restartFourPhaseIncomingWeightDet d) p
  rawDet : AnalyticAt ℝ (restartFourPhaseIncomingRawDet d) p
  energy : AnalyticAt ℝ (restartFourPhaseIncomingEnergy d) p
  zeroEval : AnalyticAt ℝ (restartFourPhaseIncomingZeroEval d) p

set_option maxHeartbeats 3000000 in
theorem restartFourPhaseIncomingWeightDet_analyticAt_of_regular
    {d : RestartFourAlgebraicData}
    {p : RestartFourParameterCoefficientState}
    (hroot : ∀ i : Fin 6, AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficientState ↦
        restartFourCoreRoot d qc.1 i) p)
    (hcoord : RestartFourPhaseRawCoordinateAnalyticData d p) :
    AnalyticAt ℝ (restartFourPhaseIncomingWeightDet d) p := by
  let weight : RestartFourParameterCoefficientState → Fin 6 → ℝ :=
    fun qc ↦ restartFourPhaseCoefficientChartToWeight d qc.1 qc.2
  have hweight (i : Fin 6) : AnalyticAt ℝ
      (fun qc ↦ weight qc i) p := by
    simpa [weight] using hcoord.weight i
  have ht := analyticAt_finiteMomentGram_comp_det 4
    (fun qc ↦ restartFourCoreRoot d qc.1) weight hroot hweight
  apply ht.congr
  exact Filter.Eventually.of_forall fun _ ↦ rfl

set_option maxHeartbeats 3000000 in
theorem restartFourPhaseIncomingRawDet_analyticAt_of_regular
    {d : RestartFourAlgebraicData}
    {p : RestartFourParameterCoefficientState}
    (hroot : ∀ i : Fin 6, AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficientState ↦
        restartFourCoreRoot d qc.1 i) p)
    (hcoord : RestartFourPhaseRawCoordinateAnalyticData d p) :
    AnalyticAt ℝ (restartFourPhaseIncomingRawDet d) p := by
  let raw : RestartFourParameterCoefficientState → Fin 6 → ℝ :=
    fun qc ↦ restartFourPhaseCoefficientRawWeight d qc.1 qc.2.1
      (generalMonicPolynomial 4 qc.2.2)
  have hraw (i : Fin 6) : AnalyticAt ℝ (fun qc ↦ raw qc i) p := by
    simpa [raw] using hcoord.raw i
  have ht := analyticAt_finiteMomentGram_comp_det 4
    (fun qc ↦ restartFourCoreRoot d qc.1) raw hroot hraw
  apply ht.congr
  exact Filter.Eventually.of_forall fun _ ↦ rfl

set_option maxHeartbeats 8000000 in
theorem restartFourPhaseCanonicalEval_analyticAt_of_regular
    {d : RestartFourAlgebraicData}
    {p : RestartFourParameterCoefficientState}
    (hroot : ∀ i : Fin 6, AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficientState ↦
        restartFourCoreRoot d qc.1 i) p)
    (hstep : RestartFourPhaseStepRegular d p.1 p.2)
    (hcoord : RestartFourPhaseRawCoordinateAnalyticData d p)
    (t : RestartFourParameterCoefficientState → ℝ)
    (ht : AnalyticAt ℝ t p) : AnalyticAt ℝ
      (fun qc ↦ (canonicalMonicPolynomial 4
        (restartFourCoreRoot d qc.1)
        (restartFourPhaseCoefficientChartToWeight d qc.1 qc.2)).eval
          (t qc)) p := by
  let lam : RestartFourParameterCoefficientState → Fin 6 → ℝ :=
    fun qc ↦ restartFourCoreRoot d qc.1
  let weight : RestartFourParameterCoefficientState → Fin 6 → ℝ :=
    fun qc ↦ restartFourPhaseCoefficientChartToWeight d qc.1 qc.2
  have hlam (i : Fin 6) : AnalyticAt ℝ (fun qc ↦ lam qc i) p := by
    simpa [lam] using hroot i
  have hweight (i : Fin 6) : AnalyticAt ℝ (fun qc ↦ weight qc i) p := by
    simpa [weight] using hcoord.weight i
  have hdet : (finiteMomentGram 4 (lam p) (weight p)).det ≠ 0 := by
    simpa [lam, weight] using hstep.incoming_weight_det_ne
  have he := analyticAt_canonicalMonicPolynomial_comp_eval
    4 lam weight t hlam hweight ht hdet
  simpa [lam, weight] using he

set_option maxHeartbeats 3000000 in
theorem restartFourPhaseIncomingEnergy_analyticAt_of_regular
    {d : RestartFourAlgebraicData}
    {p : RestartFourParameterCoefficientState}
    (hroot : ∀ i : Fin 6, AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficientState ↦
        restartFourCoreRoot d qc.1 i) p)
    (hstep : RestartFourPhaseStepRegular d p.1 p.2)
    (hcoord : RestartFourPhaseRawCoordinateAnalyticData d p) :
    AnalyticAt ℝ (restartFourPhaseIncomingEnergy d) p := by
  unfold restartFourPhaseIncomingEnergy canonicalMonicEnergy
  apply Finset.univ.analyticAt_fun_sum
  intro i _hi
  exact (hcoord.weight i).mul
    ((restartFourPhaseCanonicalEval_analyticAt_of_regular
      hroot hstep hcoord
      (fun qc ↦ restartFourCoreRoot d qc.1 i) (hroot i)).pow 2)

set_option maxHeartbeats 3000000 in
theorem restartFourPhaseIncomingZeroEval_analyticAt_of_regular
    {d : RestartFourAlgebraicData}
    {p : RestartFourParameterCoefficientState}
    (hroot : ∀ i : Fin 6, AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficientState ↦
        restartFourCoreRoot d qc.1 i) p)
    (hstep : RestartFourPhaseStepRegular d p.1 p.2)
    (hcoord : RestartFourPhaseRawCoordinateAnalyticData d p) :
    AnalyticAt ℝ (restartFourPhaseIncomingZeroEval d) p := by
  change AnalyticAt ℝ
    (fun qc : RestartFourParameterCoefficientState ↦
      (canonicalMonicPolynomial 4 (restartFourCoreRoot d qc.1)
        (restartFourPhaseCoefficientChartToWeight d qc.1 qc.2)).eval 0) p
  exact restartFourPhaseCanonicalEval_analyticAt_of_regular
    hroot hstep hcoord (fun _ ↦ 0) analyticAt_const

theorem restartFourPhaseRawAnalyticData_of_regular
    {d : RestartFourAlgebraicData}
    {p : RestartFourParameterCoefficientState}
    (hroot : ∀ i : Fin 6, AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficientState ↦
        restartFourCoreRoot d qc.1 i) p)
    (hstep : RestartFourPhaseStepRegular d p.1 p.2) :
    RestartFourPhaseRawAnalyticData d p := by
  have hcoord := restartFourPhaseRawCoordinateAnalyticData_of_regular
    hroot hstep
  exact {
    incomingEval := hcoord.incomingEval
    raw := hcoord.raw
    rawSum := hcoord.rawSum
    weight := hcoord.weight
    weightDet := restartFourPhaseIncomingWeightDet_analyticAt_of_regular
      hroot hcoord
    rawDet := restartFourPhaseIncomingRawDet_analyticAt_of_regular
      hroot hcoord
    energy := restartFourPhaseIncomingEnergy_analyticAt_of_regular
      hroot hstep hcoord
    zeroEval := restartFourPhaseIncomingZeroEval_analyticAt_of_regular
      hroot hstep hcoord }

end

end ProofProject
