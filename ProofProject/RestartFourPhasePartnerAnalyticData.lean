module

public import ProofProject.RestartFourPhaseRawAnalyticData

@[expose] public section


/-!
# Analytic data for the outgoing restart-four partner
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

structure RestartFourPhasePartnerAnalyticData
    (d : RestartFourAlgebraicData)
    (p : RestartFourParameterCoefficientState) : Prop where
  raw : ∀ i : Fin 6, AnalyticAt ℝ
    (fun qc ↦ restartFourPhasePartnerRawWeight d qc.1 qc.2.1
      (generalMonicPolynomial 4 qc.2.2) i) p
  rawDet : AnalyticAt ℝ (restartFourPhasePartnerRawDet d) p
  coeff : ∀ n : ℕ, AnalyticAt ℝ
    (fun qc ↦ (restartFourPhasePartnerPolynomial d qc.1 qc.2.1
      (generalMonicPolynomial 4 qc.2.2)).coeff n) p
  eval : ∀ i : Fin 6,
    AnalyticAt ℝ (fun qc ↦ restartFourPhasePartnerEval d qc i) p

/-- An opaque joint wrapper prevents the rational partner-weight formula from
being unfolded inside every Gram-matrix definitional equality. -/
def restartFourPhasePartnerRawJoint
    (d : RestartFourAlgebraicData)
    (qc : RestartFourParameterCoefficientState) : Fin 6 → ℝ :=
  restartFourPhasePartnerRawWeight d qc.1 qc.2.1
    (generalMonicPolynomial 4 qc.2.2)

theorem restartFourPhasePartnerRaw_analyticAt_of_regular
    {d : RestartFourAlgebraicData}
    {p : RestartFourParameterCoefficientState}
    (hraw : RestartFourPhaseRawAnalyticData d p)
    (i : Fin 6) : AnalyticAt ℝ
      (fun qc ↦ restartFourPhasePartnerRawWeight d qc.1 qc.2.1
        (generalMonicPolynomial 4 qc.2.2) i) p := by
  unfold restartFourPhasePartnerRawWeight
  exact (hraw.raw i).mul ((hraw.incomingEval i).pow 2)

theorem restartFourPhasePartnerRawJoint_analyticAt_of_regular
    {d : RestartFourAlgebraicData}
    {p : RestartFourParameterCoefficientState}
    (hraw : RestartFourPhaseRawAnalyticData d p)
    (i : Fin 6) : AnalyticAt ℝ
      (fun qc ↦ restartFourPhasePartnerRawJoint d qc i) p := by
  exact restartFourPhasePartnerRaw_analyticAt_of_regular hraw i

set_option maxHeartbeats 3000000 in
theorem restartFourPhasePartnerRawDet_analyticAt_of_regular
    {d : RestartFourAlgebraicData}
    {p : RestartFourParameterCoefficientState}
    (hroot : ∀ i : Fin 6, AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficientState ↦
        restartFourCoreRoot d qc.1 i) p)
    (hraw : RestartFourPhaseRawAnalyticData d p) :
    AnalyticAt ℝ (restartFourPhasePartnerRawDet d) p := by
  let partnerRaw : RestartFourParameterCoefficientState → Fin 6 → ℝ :=
    fun qc ↦ restartFourPhasePartnerRawWeight d qc.1 qc.2.1
      (generalMonicPolynomial 4 qc.2.2)
  have hpartnerRaw (i : Fin 6) : AnalyticAt ℝ
      (fun qc ↦ partnerRaw qc i) p := by
    change AnalyticAt ℝ
      (fun qc ↦ restartFourPhasePartnerRawWeight d qc.1 qc.2.1
        (generalMonicPolynomial 4 qc.2.2) i) p
    exact restartFourPhasePartnerRaw_analyticAt_of_regular hraw i
  have ht := analyticAt_finiteMomentGram_comp_det 4
    (fun qc ↦ restartFourCoreRoot d qc.1) partnerRaw hroot hpartnerRaw
  apply ht.congr
  exact Filter.Eventually.of_forall fun _ ↦ rfl

set_option maxHeartbeats 5000000 in
theorem restartFourPhasePartnerGramInvEntry_analyticAt_of_regular
    {d : RestartFourAlgebraicData}
    {p : RestartFourParameterCoefficientState}
    (hroot : ∀ i : Fin 6, AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficientState ↦
        restartFourCoreRoot d qc.1 i) p)
    (hstep : RestartFourPhaseStepRegular d p.1 p.2)
    (hraw : RestartFourPhaseRawAnalyticData d p)
    (j k : Fin 4) : AnalyticAt ℝ
      (fun qc ↦ (finiteMomentGram 4
        (restartFourCoreRoot d qc.1)
        (restartFourPhasePartnerRawJoint d qc))⁻¹ j k) p := by
  have hdet :
      (finiteMomentGram 4 (restartFourCoreRoot d p.1)
        (restartFourPhasePartnerRawJoint d p)).det ≠ 0 := by
    exact hstep.partner_raw_det_ne
  exact analyticAt_finiteMomentGram_comp_inv_entry
    (E := RestartFourParameterCoefficientState) (ι := Fin 6) 4
    (fun qc ↦ restartFourCoreRoot d qc.1)
    (restartFourPhasePartnerRawJoint d)
    hroot (restartFourPhasePartnerRawJoint_analyticAt_of_regular hraw)
    hdet j k

theorem restartFourPhasePartnerMomentTail_analyticAt_of_regular
    {d : RestartFourAlgebraicData}
    {p : RestartFourParameterCoefficientState}
    (hroot : ∀ i : Fin 6, AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficientState ↦
        restartFourCoreRoot d qc.1 i) p)
    (hraw : RestartFourPhaseRawAnalyticData d p)
    (k : Fin 4) : AnalyticAt ℝ
      (fun qc ↦ generalMonicMomentTail 4
        (restartFourCoreRoot d qc.1)
        (restartFourPhasePartnerRawJoint d qc) k) p := by
  exact analyticAt_generalMonicMomentTail_comp_entry
    (E := RestartFourParameterCoefficientState) (ι := Fin 6) 4
    (fun qc ↦ restartFourCoreRoot d qc.1)
    (restartFourPhasePartnerRawJoint d)
    hroot (restartFourPhasePartnerRawJoint_analyticAt_of_regular hraw) k

theorem restartFourPhasePartnerCoefficientVector_apply_analyticAt_of_regular
    {d : RestartFourAlgebraicData}
    {p : RestartFourParameterCoefficientState}
    (hroot : ∀ i : Fin 6, AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficientState ↦
        restartFourCoreRoot d qc.1 i) p)
    (hstep : RestartFourPhaseStepRegular d p.1 p.2)
    (hraw : RestartFourPhaseRawAnalyticData d p)
    (j : Fin 4) : AnalyticAt ℝ
      (fun qc ↦ generalMonicCoefficients 4
        (restartFourCoreRoot d qc.1)
        (restartFourPhasePartnerRawJoint d qc) j) p := by
  unfold generalMonicCoefficients Matrix.mulVec
  simp only [Pi.neg_apply]
  apply AnalyticAt.neg
  apply Finset.univ.analyticAt_fun_sum
  intro k _hk
  have hinv : AnalyticAt ℝ
      (fun qc ↦ (finiteMomentGram 4
        (restartFourCoreRoot d qc.1)
        (restartFourPhasePartnerRawJoint d qc))⁻¹ j k) p := by
    exact restartFourPhasePartnerGramInvEntry_analyticAt_of_regular
      hroot hstep hraw j k
  exact hinv.mul
    (restartFourPhasePartnerMomentTail_analyticAt_of_regular hroot hraw k)

theorem restartFourPhasePartnerCoefficient_analyticAt_of_regular
    {d : RestartFourAlgebraicData}
    {p : RestartFourParameterCoefficientState}
    (hroot : ∀ i : Fin 6, AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficientState ↦
        restartFourCoreRoot d qc.1 i) p)
    (hstep : RestartFourPhaseStepRegular d p.1 p.2)
    (hraw : RestartFourPhaseRawAnalyticData d p)
    (n : ℕ) : AnalyticAt ℝ
      (fun qc ↦ (restartFourPhasePartnerPolynomial d qc.1 qc.2.1
        (generalMonicPolynomial 4 qc.2.2)).coeff n) p := by
  unfold restartFourPhasePartnerPolynomial canonicalMonicPolynomial
  simp only [generalMonicPolynomial, coeff_add, coeff_X_pow,
    finsetSum_coeff, coeff_C_mul]
  apply analyticAt_const.add
  apply Finset.univ.analyticAt_fun_sum
  intro j _hj
  exact (restartFourPhasePartnerCoefficientVector_apply_analyticAt_of_regular
    hroot hstep hraw j).mul analyticAt_const

theorem restartFourPhasePartnerEval_analyticAt_of_regular
    {d : RestartFourAlgebraicData}
    {p : RestartFourParameterCoefficientState}
    (hroot : ∀ i : Fin 6, AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficientState ↦
        restartFourCoreRoot d qc.1 i) p)
    (hstep : RestartFourPhaseStepRegular d p.1 p.2)
    (hraw : RestartFourPhaseRawAnalyticData d p)
    (i : Fin 6) : AnalyticAt ℝ
      (fun qc ↦ restartFourPhasePartnerEval d qc i) p := by
  unfold restartFourPhasePartnerEval restartFourPhasePartnerPolynomial
    canonicalMonicPolynomial
  simp only [generalMonicPolynomial_eval, generalMonicEval,
    lowerPolynomialEval]
  apply ((hroot i).pow 4).add
  apply Finset.univ.analyticAt_fun_sum
  intro j _hj
  exact (restartFourPhasePartnerCoefficientVector_apply_analyticAt_of_regular
    hroot hstep hraw j).mul ((hroot i).pow (j : ℕ))

theorem restartFourPhasePartnerAnalyticData_of_regular
    {d : RestartFourAlgebraicData}
    {p : RestartFourParameterCoefficientState}
    (hroot : ∀ i : Fin 6, AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficientState ↦
        restartFourCoreRoot d qc.1 i) p)
    (hstep : RestartFourPhaseStepRegular d p.1 p.2)
    (hraw : RestartFourPhaseRawAnalyticData d p) :
    RestartFourPhasePartnerAnalyticData d p := by
  exact {
    raw := restartFourPhasePartnerRaw_analyticAt_of_regular hraw
    rawDet := restartFourPhasePartnerRawDet_analyticAt_of_regular hroot hraw
    coeff := restartFourPhasePartnerCoefficient_analyticAt_of_regular
      hroot hstep hraw
    eval := restartFourPhasePartnerEval_analyticAt_of_regular
      hroot hstep hraw }

end

end ProofProject
