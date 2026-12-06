module

public import ProofProject.RestartFourPhaseOpenNonzeroData
public import ProofProject.RestartFourAnalyticHopfFamilySeed

@[expose] public section


/-!
# Certified open data at the two restart-four phase bases
-/

namespace ProofProject

noncomputable section

open Polynomial

theorem restartFourCoreRoot_injective_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    Function.Injective (restartFourCoreRoot d q) := by
  have hdata := hd.2.2.2.2.2.1 q hq
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  exact (hdata.1.1.comp hcoreIndex).injective

theorem restartFourCoreRoot_joint_analyticAt_base
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (c : RestartFourPhaseCoefficientState) (i : Fin 6) :
    AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficientState ↦
        restartFourCoreRoot d qc.1 i) (d.qStar, c) := by
  change AnalyticAt ℝ
    ((fun q ↦ restartFourCoreRoot d q i) ∘ Prod.fst) (d.qStar, c)
  exact (restartFourCoreRoot_analyticAt_of_certificate hd i).comp
    (f := fun qc : RestartFourParameterCoefficientState ↦ qc.1)
    analyticAt_fst

theorem restartFourPhaseOpenNonzeroData_baseP_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    RestartFourPhaseOpenNonzeroData d
      (d.qStar,
        restartFourPhaseCoefficientBase (d.alpha d.qStar)) := by
  let q := d.qStar
  let a := d.alpha q
  let p : RestartFourParameterCoefficientState :=
    (q, restartFourPhaseCoefficientBase a)
  have hq : q ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  have hfactor := (hd.2.2.2.2.2.1 q hq).2.2.1
  have hcore := restartFourCoreRoot_injective_of_certificate hd hq
  have hdetP := restartFourWeightP_momentGram_det_ne_zero_of_certificate hd hq
  have hdetQ := restartFourWeightQ_momentGram_det_ne_zero_of_certificate hd hq
  have hstep : RestartFourPhaseStepRegular d q
      (restartFourPhaseCoefficientBase a) :=
    restartFourPhaseStepRegular_baseP hfactor hcore hdetP hdetQ
  have hrawDet : restartFourPhaseIncomingRawDet d p ≠ 0 := by
    change (finiteMomentGram 4 (restartFourCoreRoot d q)
      (restartFourPhaseCoefficientRawWeight d q a
        (generalMonicPolynomial 4
          (restartFourPhaseCoefficientBase a).2))).det ≠ 0
    rw [restartFourPhaseCoefficientBase_polynomial]
    exact restartFourPhaseCoefficientRawWeight_P_det_ne_zero
      hfactor hcore hdetP
  have hC : restartFourPhaseExplicitFactorC d p ≠ 0 := by
    rw [restartFourPhaseExplicitFactorC_eq_factorC
      hstep.core_injective
      (by simpa [restartFourPhaseIncomingEval, p] using
        hstep.incoming_eval_ne)
      (by simpa [restartFourPhasePartnerRawDet, p] using
        hstep.partner_raw_det_ne)]
    exact hstep.factorC_ne
  have hzero : restartFourPhaseIncomingZeroEval d p ≠ 0 := by
    change (canonicalMonicPolynomial 4 (restartFourCoreRoot d q)
      (restartFourPhaseCoefficientChartToWeight d q
        (restartFourPhaseCoefficientBase a))).eval 0 ≠ 0
    change (canonicalMonicPolynomial 4 (restartFourCoreRoot d q)
      (restartFourPhaseCoefficientWeight d q a
        (generalMonicPolynomial 4
          (restartFourPhaseCoefficientBase a).2))).eval 0 ≠ 0
    rw [restartFourPhaseCoefficientBase_polynomial,
      (restartFourPhaseCoefficientWeight_P_eq_weightP
        (a := a) hfactor hcore).2,
      restartFour_canonicalMonicPolynomial_weightP_eq_P
        hfactor hcore hdetP]
    exact restartFourP_eval_zero_ne
  change RestartFourPhaseOpenNonzeroData d p
  exact {
    incomingEval := by
      simpa [restartFourPhaseIncomingEval, p] using hstep.incoming_eval_ne
    incomingRawSum := by
      simpa [restartFourPhaseIncomingRawSum, p] using
        hstep.incoming_raw_sum_ne
    incomingWeightDet := by
      simpa [restartFourPhaseIncomingWeightDet, p] using
        hstep.incoming_weight_det_ne
    incomingRawDet := hrawDet
    partnerRawDet := by
      simpa [restartFourPhasePartnerRawDet, p] using
        hstep.partner_raw_det_ne
    partnerEval := by
      simpa [restartFourPhasePartnerEval, p] using hstep.partner_eval_ne
    explicitFactorC := hC
    incomingEnergy := by
      simpa [restartFourPhaseIncomingEnergy, p] using
        hstep.incoming_energy_ne
    incomingZeroEval := hzero }

theorem restartFourPhaseOpenNonzeroData_baseQ_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    RestartFourPhaseOpenNonzeroData d
      (d.qStar,
        restartFourPhaseCoefficientQState d.qStar
          (d.alpha d.qStar)) := by
  let q := d.qStar
  let a := d.alpha q
  let p : RestartFourParameterCoefficientState :=
    (q, restartFourPhaseCoefficientQState q a)
  have hq : q ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  have hfactor := (hd.2.2.2.2.2.1 q hq).2.2.1
  have hcore := restartFourCoreRoot_injective_of_certificate hd hq
  have hdetP := restartFourWeightP_momentGram_det_ne_zero_of_certificate hd hq
  have hdetQ := restartFourWeightQ_momentGram_det_ne_zero_of_certificate hd hq
  have hstep : RestartFourPhaseStepRegular d q
      (restartFourPhaseCoefficientQState q a) :=
    restartFourPhaseStepRegular_baseQ hfactor hcore hdetP hdetQ
  have hrawDet : restartFourPhaseIncomingRawDet d p ≠ 0 := by
    change (finiteMomentGram 4 (restartFourCoreRoot d q)
      (restartFourPhaseCoefficientRawWeight d q a
        (generalMonicPolynomial 4
          (restartFourPhaseCoefficientQState q a).2))).det ≠ 0
    rw [restartFourPhaseCoefficientQState_polynomial]
    exact restartFourPhaseCoefficientRawWeight_Q_det_ne_zero
      hfactor hcore hdetQ
  have hC : restartFourPhaseExplicitFactorC d p ≠ 0 := by
    rw [restartFourPhaseExplicitFactorC_eq_factorC
      hstep.core_injective
      (by simpa [restartFourPhaseIncomingEval, p] using
        hstep.incoming_eval_ne)
      (by simpa [restartFourPhasePartnerRawDet, p] using
        hstep.partner_raw_det_ne)]
    exact hstep.factorC_ne
  have hzero : restartFourPhaseIncomingZeroEval d p ≠ 0 := by
    change (canonicalMonicPolynomial 4 (restartFourCoreRoot d q)
      (restartFourPhaseCoefficientChartToWeight d q
        (restartFourPhaseCoefficientQState q a))).eval 0 ≠ 0
    change (canonicalMonicPolynomial 4 (restartFourCoreRoot d q)
      (restartFourPhaseCoefficientWeight d q a
        (generalMonicPolynomial 4
          (restartFourPhaseCoefficientQState q a).2))).eval 0 ≠ 0
    rw [restartFourPhaseCoefficientQState_polynomial,
      (restartFourPhaseCoefficientWeight_Q_eq_weightQ
        (a := a) hfactor hcore).2,
      restartFour_canonicalMonicPolynomial_weightQ_eq_Q
        hfactor hcore hdetQ]
    exact restartFourQ_eval_zero_ne_of_mem hq
  change RestartFourPhaseOpenNonzeroData d p
  exact {
    incomingEval := by
      simpa [restartFourPhaseIncomingEval, p] using hstep.incoming_eval_ne
    incomingRawSum := by
      simpa [restartFourPhaseIncomingRawSum, p] using
        hstep.incoming_raw_sum_ne
    incomingWeightDet := by
      simpa [restartFourPhaseIncomingWeightDet, p] using
        hstep.incoming_weight_det_ne
    incomingRawDet := hrawDet
    partnerRawDet := by
      simpa [restartFourPhasePartnerRawDet, p] using
        hstep.partner_raw_det_ne
    partnerEval := by
      simpa [restartFourPhasePartnerEval, p] using hstep.partner_eval_ne
    explicitFactorC := hC
    incomingEnergy := by
      simpa [restartFourPhaseIncomingEnergy, p] using
        hstep.incoming_energy_ne
    incomingZeroEval := hzero }

theorem restartFourPhaseOpenAnalyticData_baseP_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    RestartFourPhaseOpenAnalyticData d
      (d.qStar,
        restartFourPhaseCoefficientBase (d.alpha d.qStar)) := by
  have hq : d.qStar ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  have hfactor := (hd.2.2.2.2.2.1 d.qStar hq).2.2.1
  have hcore := restartFourCoreRoot_injective_of_certificate hd hq
  have hdetP := restartFourWeightP_momentGram_det_ne_zero_of_certificate hd hq
  have hdetQ := restartFourWeightQ_momentGram_det_ne_zero_of_certificate hd hq
  have hstep := restartFourPhaseStepRegular_baseP
    hfactor hcore hdetP hdetQ
  exact restartFourPhaseOpenAnalyticData_of_regular
    (restartFourCoreRoot_joint_analyticAt_base hd
      (restartFourPhaseCoefficientBase (d.alpha d.qStar)))
    hstep
    (restartFourPhaseOpenNonzeroData_baseP_of_certificate hd).explicitFactorC

theorem restartFourPhaseOpenAnalyticData_baseQ_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    RestartFourPhaseOpenAnalyticData d
      (d.qStar,
        restartFourPhaseCoefficientQState d.qStar
          (d.alpha d.qStar)) := by
  have hq : d.qStar ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  have hfactor := (hd.2.2.2.2.2.1 d.qStar hq).2.2.1
  have hcore := restartFourCoreRoot_injective_of_certificate hd hq
  have hdetP := restartFourWeightP_momentGram_det_ne_zero_of_certificate hd hq
  have hdetQ := restartFourWeightQ_momentGram_det_ne_zero_of_certificate hd hq
  have hstep := restartFourPhaseStepRegular_baseQ
    hfactor hcore hdetP hdetQ
  exact restartFourPhaseOpenAnalyticData_of_regular
    (restartFourCoreRoot_joint_analyticAt_base hd
      (restartFourPhaseCoefficientQState d.qStar (d.alpha d.qStar)))
    hstep
    (restartFourPhaseOpenNonzeroData_baseQ_of_certificate hd).explicitFactorC

theorem restartFourPhaseExplicitSuccessorJoint_baseP_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    restartFourPhaseExplicitSuccessorJoint d
        (d.qStar,
          restartFourPhaseCoefficientBase (d.alpha d.qStar)) =
      (d.qStar,
        restartFourPhaseCoefficientQState d.qStar
          (d.alpha d.qStar)) := by
  have hq : d.qStar ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  have hfactor := (hd.2.2.2.2.2.1 d.qStar hq).2.2.1
  have hcore := restartFourCoreRoot_injective_of_certificate hd hq
  have hdetQ := restartFourWeightQ_momentGram_det_ne_zero_of_certificate hd hq
  have hb := restartFourPhaseOpenNonzeroData_baseP_of_certificate hd
  rw [restartFourPhaseExplicitSuccessorJoint_eq_successor
    hcore hb.incomingEval hb.partnerRawDet]
  rw [restartFourPhaseSuccessorState_base_eq_QState
    hfactor hcore hdetQ]

theorem restartFourPhaseExplicitSuccessorJoint_baseQ_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    restartFourPhaseExplicitSuccessorJoint d
        (d.qStar,
          restartFourPhaseCoefficientQState d.qStar
            (d.alpha d.qStar)) =
      (d.qStar,
        restartFourPhaseCoefficientBase (d.alpha d.qStar)) := by
  have hq : d.qStar ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  have hfactor := (hd.2.2.2.2.2.1 d.qStar hq).2.2.1
  have hcore := restartFourCoreRoot_injective_of_certificate hd hq
  have hdetP := restartFourWeightP_momentGram_det_ne_zero_of_certificate hd hq
  have hb := restartFourPhaseOpenNonzeroData_baseQ_of_certificate hd
  rw [restartFourPhaseExplicitSuccessorJoint_eq_successor
    hcore hb.incomingEval hb.partnerRawDet]
  rw [restartFourPhaseSuccessorState_QState_eq_base
    hfactor hcore hdetP]

end

end ProofProject
