module

public import ProofProject.RestartFourPhaseBaseOpenData

@[expose] public section


/-!
# The open two-step fixed-sheet regular germ
-/

namespace ProofProject

noncomputable section

open Filter

/-- The regularity and the two normalization values required by the exact
two-block return theorem. -/
structure RestartFourPhaseFixedSheetRegularData
    (d : RestartFourAlgebraicData)
    (qc : RestartFourParameterCoefficientState) : Prop where
  regular : RestartFourPhaseZeroNormalTwoStepRegular d qc.1 qc.2
  zero : (canonicalMonicPolynomial 4 (restartFourCoreRoot d qc.1)
    (restartFourPhaseCoefficientChartToWeight d qc.1 qc.2)).eval 0 ≠ 0
  zeroNext : (canonicalMonicPolynomial 4 (restartFourCoreRoot d qc.1)
    (restartFourPhaseCoefficientChartToWeight d qc.1
      (restartFourPhaseSuccessorState d qc.1 qc.2))).eval 0 ≠ 0

set_option maxHeartbeats 1200000 in
theorem restartFourPhaseFixedSheetRegularData_of_openNonzero
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {qc : RestartFourParameterCoefficientState}
    (hq : qc.1 ∈ restartFourQInterval)
    (hP : RestartFourPhaseOpenNonzeroData d qc)
    (hQ : RestartFourPhaseOpenNonzeroData d
      (restartFourPhaseExplicitSuccessorJoint d qc))
    (hPP : RestartFourPhaseOpenNonzeroData d
      (restartFourPhaseExplicitSuccessorJoint d
        (restartFourPhaseExplicitSuccessorJoint d qc)))
    (hnormal : (restartFourPhaseCoordinateMap d qc.1 qc.2).2 0 = 0) :
    RestartFourPhaseFixedSheetRegularData d qc := by
  let s1 := restartFourPhaseExplicitSuccessorJoint d qc
  let s2 := restartFourPhaseExplicitSuccessorJoint d s1
  have hQ' : RestartFourPhaseOpenNonzeroData d s1 := by
    simpa only [s1] using hQ
  have hPP' : RestartFourPhaseOpenNonzeroData d s2 := by
    simpa only [s2, s1] using hPP
  have hcore : Function.Injective (restartFourCoreRoot d qc.1) :=
    restartFourCoreRoot_injective_of_certificate hd hq
  have hs1 : s1 =
      (qc.1, restartFourPhaseSuccessorState d qc.1 qc.2) := by
    simpa only [s1] using
      restartFourPhaseExplicitSuccessorJoint_eq_successor
        hcore hP.incomingEval hP.partnerRawDet
  have hcore1 : Function.Injective (restartFourCoreRoot d s1.1) := by
    simpa only [s1, restartFourPhaseExplicitSuccessorJoint] using hcore
  have hs2 : s2 =
      (s1.1, restartFourPhaseSuccessorState d s1.1 s1.2) := by
    simpa only [s2] using
      restartFourPhaseExplicitSuccessorJoint_eq_successor
        hcore1 hQ'.incomingEval hQ'.partnerRawDet
  have hfactorC1 : restartFourPhaseFactorC d qc.1 qc.2.1
      (generalMonicPolynomial 4 qc.2.2)
      (restartFourPhasePartnerPolynomial d qc.1 qc.2.1
        (generalMonicPolynomial 4 qc.2.2)) ≠ 0 := by
    rw [← restartFourPhaseExplicitFactorC_eq_factorC
      hcore hP.incomingEval hP.partnerRawDet]
    exact hP.explicitFactorC
  have hfactorC2 : restartFourPhaseFactorC d s1.1 s1.2.1
      (generalMonicPolynomial 4 s1.2.2)
      (restartFourPhasePartnerPolynomial d s1.1 s1.2.1
        (generalMonicPolynomial 4 s1.2.2)) ≠ 0 := by
    rw [← restartFourPhaseExplicitFactorC_eq_factorC
      hcore1 hQ'.incomingEval hQ'.partnerRawDet]
    exact hQ'.explicitFactorC
  have hfirst : RestartFourPhaseStepRegular d qc.1 qc.2 := by
    refine {
      core_injective := hcore
      incoming_eval_ne := ?_
      incoming_raw_sum_ne := ?_
      incoming_weight_det_ne := ?_
      partner_raw_det_ne := ?_
      factorC_ne := hfactorC1
      partner_eval_ne := ?_
      successor_raw_sum_ne := ?_
      incoming_energy_ne := ?_ }
    · simpa [restartFourPhaseIncomingEval] using hP.incomingEval
    · simpa [restartFourPhaseIncomingRawSum] using hP.incomingRawSum
    · simpa [restartFourPhaseIncomingWeightDet] using hP.incomingWeightDet
    · simpa [restartFourPhasePartnerRawDet] using hP.partnerRawDet
    · simpa [restartFourPhasePartnerEval] using hP.partnerEval
    · have ht := hQ'.incomingRawSum
      rw [hs1] at ht
      simpa [restartFourPhaseIncomingRawSum] using ht
    · simpa [restartFourPhaseIncomingEnergy] using hP.incomingEnergy
  have hsecondAtS : RestartFourPhaseStepRegular d s1.1 s1.2 := by
    refine {
      core_injective := hcore1
      incoming_eval_ne := ?_
      incoming_raw_sum_ne := ?_
      incoming_weight_det_ne := ?_
      partner_raw_det_ne := ?_
      factorC_ne := hfactorC2
      partner_eval_ne := ?_
      successor_raw_sum_ne := ?_
      incoming_energy_ne := ?_ }
    · simpa [restartFourPhaseIncomingEval] using hQ'.incomingEval
    · simpa [restartFourPhaseIncomingRawSum] using hQ'.incomingRawSum
    · simpa [restartFourPhaseIncomingWeightDet] using hQ'.incomingWeightDet
    · simpa [restartFourPhasePartnerRawDet] using hQ'.partnerRawDet
    · simpa [restartFourPhasePartnerEval] using hQ'.partnerEval
    · have ht := hPP'.incomingRawSum
      rw [hs2] at ht
      simpa [restartFourPhaseIncomingRawSum] using ht
    · simpa [restartFourPhaseIncomingEnergy] using hQ'.incomingEnergy
  have hsecond : RestartFourPhaseStepRegular d qc.1
      (restartFourPhaseSuccessorState d qc.1 qc.2) := by
    rw [hs1] at hsecondAtS
    exact hsecondAtS
  have hnormalU : restartFourPhaseFactorU d qc.1 qc.2.1
      (generalMonicPolynomial 4 qc.2.2)
      (restartFourPhasePartnerPolynomial d qc.1 qc.2.1
        (generalMonicPolynomial 4 qc.2.2)) = 0 :=
    (restartFourPhaseFactorU_eq_coordinate_zero
      hcore hP.incomingEval hP.partnerRawDet).trans hnormal
  have hregular : RestartFourPhaseZeroNormalTwoStepRegular d qc.1 qc.2 := {
    first := hfirst
    second := hsecond
    incoming_raw_det_ne := by
      simpa [restartFourPhaseIncomingRawDet] using hP.incomingRawDet
    normal_zero := hnormalU }
  refine ⟨hregular, ?_, ?_⟩
  · simpa [restartFourPhaseIncomingZeroEval] using hP.incomingZeroEval
  · have ht := hQ'.incomingZeroEval
    rw [hs1] at ht
    simpa [restartFourPhaseIncomingZeroEval] using ht

theorem restartFourPhaseExplicitSuccessorJoint_tendsto_baseP
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    Tendsto (restartFourPhaseExplicitSuccessorJoint d)
      (nhds (d.qStar,
        restartFourPhaseCoefficientBase (d.alpha d.qStar)))
      (nhds (d.qStar,
        restartFourPhaseCoefficientQState d.qStar
          (d.alpha d.qStar))) := by
  have ht :=
    (restartFourPhaseOpenAnalyticData_baseP_of_certificate hd).explicitSuccessorJoint.continuousAt
  change Tendsto (restartFourPhaseExplicitSuccessorJoint d)
    (nhds (d.qStar,
      restartFourPhaseCoefficientBase (d.alpha d.qStar)))
    (nhds (restartFourPhaseExplicitSuccessorJoint d
      (d.qStar,
        restartFourPhaseCoefficientBase (d.alpha d.qStar)))) at ht
  rw [restartFourPhaseExplicitSuccessorJoint_baseP_of_certificate hd] at ht
  exact ht

theorem restartFourPhaseExplicitSuccessorJoint_tendsto_baseQ
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    Tendsto (restartFourPhaseExplicitSuccessorJoint d)
      (nhds (d.qStar,
        restartFourPhaseCoefficientQState d.qStar
          (d.alpha d.qStar)))
      (nhds (d.qStar,
        restartFourPhaseCoefficientBase (d.alpha d.qStar))) := by
  have ht :=
    (restartFourPhaseOpenAnalyticData_baseQ_of_certificate hd).explicitSuccessorJoint.continuousAt
  change Tendsto (restartFourPhaseExplicitSuccessorJoint d)
    (nhds (d.qStar,
      restartFourPhaseCoefficientQState d.qStar (d.alpha d.qStar)))
    (nhds (restartFourPhaseExplicitSuccessorJoint d
      (d.qStar,
        restartFourPhaseCoefficientQState d.qStar
          (d.alpha d.qStar)))) at ht
  rw [restartFourPhaseExplicitSuccessorJoint_baseQ_of_certificate hd] at ht
  exact ht

theorem restartFourPhaseOpenNonzeroData_eventually_baseP
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ qc in nhds (d.qStar,
        restartFourPhaseCoefficientBase (d.alpha d.qStar)),
      RestartFourPhaseOpenNonzeroData d qc :=
  (restartFourPhaseOpenAnalyticData_baseP_of_certificate hd).eventually_nonzero
    (restartFourPhaseOpenNonzeroData_baseP_of_certificate hd)

theorem restartFourPhaseOpenNonzeroData_eventually_baseQ
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ qc in nhds (d.qStar,
        restartFourPhaseCoefficientQState d.qStar (d.alpha d.qStar)),
      RestartFourPhaseOpenNonzeroData d qc :=
  (restartFourPhaseOpenAnalyticData_baseQ_of_certificate hd).eventually_nonzero
    (restartFourPhaseOpenNonzeroData_baseQ_of_certificate hd)

theorem restartFour_eventually_parameter_mem_coefficient_baseP
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ qc in nhds (d.qStar,
        restartFourPhaseCoefficientBase (d.alpha d.qStar)),
      qc.1 ∈ restartFourQInterval := by
  have hfst : Tendsto
      (fun qc : RestartFourParameterCoefficientState ↦ qc.1)
      (nhds (d.qStar,
        restartFourPhaseCoefficientBase (d.alpha d.qStar)))
      (nhds d.qStar) := continuousAt_fst
  exact hfst.eventually (restartFour_eventually_parameter_mem hd)

/-- The three consecutive open blocks needed to build two-step regularity. -/
structure RestartFourPhaseOpenTripleData
    (d : RestartFourAlgebraicData)
    (qc : RestartFourParameterCoefficientState) : Prop where
  first : RestartFourPhaseOpenNonzeroData d qc
  second : RestartFourPhaseOpenNonzeroData d
    (restartFourPhaseExplicitSuccessorJoint d qc)
  returned : RestartFourPhaseOpenNonzeroData d
    (restartFourPhaseExplicitSuccessorJoint d
      (restartFourPhaseExplicitSuccessorJoint d qc))
  parameter_mem : qc.1 ∈ restartFourQInterval

set_option maxHeartbeats 1200000 in
theorem restartFourPhaseOpenTripleData_eventually
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ qc in nhds
        (d.qStar,
          restartFourPhaseCoefficientBase (d.alpha d.qStar)),
      RestartFourPhaseOpenTripleData d qc := by
  have eP := restartFourPhaseOpenNonzeroData_eventually_baseP hd
  have eQ := restartFourPhaseOpenNonzeroData_eventually_baseQ hd
  have hSP := restartFourPhaseExplicitSuccessorJoint_tendsto_baseP hd
  have hSQ := restartFourPhaseExplicitSuccessorJoint_tendsto_baseQ hd
  have eQS := hSP.eventually eQ
  have ePSS := hSP.eventually (hSQ.eventually eP)
  have eInterval := restartFour_eventually_parameter_mem_coefficient_baseP hd
  filter_upwards [eP, eQS, ePSS, eInterval] with qc h0 h1 h2 hq
  exact ⟨h0, h1, h2, hq⟩

set_option maxHeartbeats 1200000 in
theorem restartFourPhaseFixedSheetRegularData_eventually
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ qc in nhds
        (d.qStar,
          restartFourPhaseCoefficientBase (d.alpha d.qStar)),
      (restartFourPhaseCoordinateMap d qc.1 qc.2).2 0 = 0 →
        RestartFourPhaseFixedSheetRegularData d qc := by
  filter_upwards [restartFourPhaseOpenTripleData_eventually hd] with qc h
  intro hnormal
  exact restartFourPhaseFixedSheetRegularData_of_openNonzero
    hd h.parameter_mem h.first h.second h.returned hnormal

end

end ProofProject
