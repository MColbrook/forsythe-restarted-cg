module

public import ProofProject.RestartFourCurrentIntrinsicFixedSheetJet

@[expose] public section


/-!
# The current intrinsic return as two phase successors

On the zero-external face the selected eight-node return is the six-node
core return. On the open regular germ, each of its two canonical blocks is
the phase successor. This module gives that reduction before any
jet calculation: the current-chart return is locally the conjugate
of two phase successors.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourParameterState" => (ℝ × RestartFourState)

/-- The regular data needed for two normalized phase blocks and for decoding
the returned coefficient state. -/
structure RestartFourPhaseTwoStepRegularData
    (d : RestartFourAlgebraicData)
    (qc : RestartFourParameterCoefficientState) : Prop where
  first : RestartFourPhaseStepRegular d qc.1 qc.2
  second : RestartFourPhaseStepRegular d qc.1
    (restartFourPhaseSuccessorState d qc.1 qc.2)
  returned_eval_ne : ∀ i : Fin 6,
    (generalMonicPolynomial 4
      (restartFourPhaseSuccessorState d qc.1
        (restartFourPhaseSuccessorState d qc.1 qc.2)).2).eval
      (restartFourCoreRoot d qc.1 i) ≠ 0
  returned_raw_sum_ne :
    (∑ i : Fin 6, restartFourPhaseCoefficientRawWeight d qc.1
      (restartFourPhaseSuccessorState d qc.1
        (restartFourPhaseSuccessorState d qc.1 qc.2)).1
      (generalMonicPolynomial 4
        (restartFourPhaseSuccessorState d qc.1
          (restartFourPhaseSuccessorState d qc.1 qc.2)).2) i) ≠ 0
  returned_weight_det_ne :
    (finiteMomentGram 4 (restartFourCoreRoot d qc.1)
      (restartFourPhaseCoefficientChartToWeight d qc.1
        (restartFourPhaseSuccessorState d qc.1
          (restartFourPhaseSuccessorState d qc.1 qc.2)))).det ≠ 0
  first_zero :
    (canonicalMonicPolynomial 4 (restartFourCoreRoot d qc.1)
      (restartFourPhaseCoefficientChartToWeight d qc.1 qc.2)).eval 0 ≠ 0
  second_zero :
    (canonicalMonicPolynomial 4 (restartFourCoreRoot d qc.1)
      (restartFourPhaseCoefficientChartToWeight d qc.1
        (restartFourPhaseSuccessorState d qc.1 qc.2))).eval 0 ≠ 0

/-- Two consecutive open nonzero packages give one regular phase
step. -/
theorem restartFourPhaseStepRegular_of_openPair
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {qc : RestartFourParameterCoefficientState}
    (hq : qc.1 ∈ restartFourQInterval)
    (h0 : RestartFourPhaseOpenNonzeroData d qc)
    (h1 : RestartFourPhaseOpenNonzeroData d
      (restartFourPhaseExplicitSuccessorJoint d qc)) :
    RestartFourPhaseStepRegular d qc.1 qc.2 := by
  have hcore : Function.Injective (restartFourCoreRoot d qc.1) :=
    restartFourCoreRoot_injective_of_certificate hd hq
  have hs : restartFourPhaseExplicitSuccessorJoint d qc =
      (qc.1, restartFourPhaseSuccessorState d qc.1 qc.2) :=
    restartFourPhaseExplicitSuccessorJoint_eq_successor
      hcore h0.incomingEval h0.partnerRawDet
  have hfactorC : restartFourPhaseFactorC d qc.1 qc.2.1
      (generalMonicPolynomial 4 qc.2.2)
      (restartFourPhasePartnerPolynomial d qc.1 qc.2.1
        (generalMonicPolynomial 4 qc.2.2)) ≠ 0 := by
    rw [← restartFourPhaseExplicitFactorC_eq_factorC
      hcore h0.incomingEval h0.partnerRawDet]
    exact h0.explicitFactorC
  refine {
    core_injective := hcore
    incoming_eval_ne := ?_
    incoming_raw_sum_ne := ?_
    incoming_weight_det_ne := ?_
    partner_raw_det_ne := ?_
    factorC_ne := hfactorC
    partner_eval_ne := ?_
    successor_raw_sum_ne := ?_
    incoming_energy_ne := ?_ }
  · simpa [restartFourPhaseIncomingEval] using h0.incomingEval
  · simpa [restartFourPhaseIncomingRawSum] using h0.incomingRawSum
  · simpa [restartFourPhaseIncomingWeightDet] using h0.incomingWeightDet
  · simpa [restartFourPhasePartnerRawDet] using h0.partnerRawDet
  · simpa [restartFourPhasePartnerEval] using h0.partnerEval
  · have ht := h1.incomingRawSum
    rw [hs] at ht
    simpa [restartFourPhaseIncomingRawSum] using ht
  · simpa [restartFourPhaseIncomingEnergy] using h0.incomingEnergy

/-- The open three-phase package supplies all regular data for two blocks
and the final coefficient decoder. -/
theorem RestartFourPhaseOpenTripleData.twoStepRegular
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {qc : RestartFourParameterCoefficientState}
    (h : RestartFourPhaseOpenTripleData d qc) :
    RestartFourPhaseTwoStepRegularData d qc := by
  let s1 := restartFourPhaseExplicitSuccessorJoint d qc
  let s2 := restartFourPhaseExplicitSuccessorJoint d s1
  have hcore : Function.Injective (restartFourCoreRoot d qc.1) :=
    restartFourCoreRoot_injective_of_certificate hd h.parameter_mem
  have hs1 : s1 =
      (qc.1, restartFourPhaseSuccessorState d qc.1 qc.2) := by
    simpa only [s1] using
      restartFourPhaseExplicitSuccessorJoint_eq_successor
        hcore h.first.incomingEval h.first.partnerRawDet
  have hq1 : s1.1 ∈ restartFourQInterval := by
    simpa only [s1, restartFourPhaseExplicitSuccessorJoint] using
      h.parameter_mem
  have hsecondAtS : RestartFourPhaseStepRegular d s1.1 s1.2 :=
    restartFourPhaseStepRegular_of_openPair hd hq1 h.second h.returned
  have hs2 : s2 =
      (s1.1, restartFourPhaseSuccessorState d s1.1 s1.2) := by
    have hcore1 : Function.Injective (restartFourCoreRoot d s1.1) :=
      restartFourCoreRoot_injective_of_certificate hd hq1
    simpa only [s2] using
      restartFourPhaseExplicitSuccessorJoint_eq_successor
        hcore1 h.second.incomingEval h.second.partnerRawDet
  have hsecond : RestartFourPhaseStepRegular d qc.1
      (restartFourPhaseSuccessorState d qc.1 qc.2) := by
    rw [hs1] at hsecondAtS
    exact hsecondAtS
  have hs2Literal : s2 =
      (qc.1, restartFourPhaseSuccessorState d qc.1
        (restartFourPhaseSuccessorState d qc.1 qc.2)) := by
    rw [hs2, hs1]
  refine {
    first := restartFourPhaseStepRegular_of_openPair hd
      h.parameter_mem h.first h.second
    second := hsecond
    returned_eval_ne := ?_
    returned_raw_sum_ne := ?_
    returned_weight_det_ne := ?_
    first_zero := ?_
    second_zero := ?_ }
  · have ht : ∀ i : Fin 6,
        restartFourPhaseIncomingEval d s2 i ≠ 0 := by
      simpa only [s2, s1] using h.returned.incomingEval
    rw [hs2Literal] at ht
    simpa [restartFourPhaseIncomingEval] using ht
  · have ht : restartFourPhaseIncomingRawSum d s2 ≠ 0 := by
      simpa only [s2, s1] using h.returned.incomingRawSum
    rw [hs2Literal] at ht
    simpa [restartFourPhaseIncomingRawSum] using ht
  · have ht : restartFourPhaseIncomingWeightDet d s2 ≠ 0 := by
      simpa only [s2, s1] using h.returned.incomingWeightDet
    rw [hs2Literal] at ht
    simpa [restartFourPhaseIncomingWeightDet] using ht
  · simpa [restartFourPhaseIncomingZeroEval] using
      h.first.incomingZeroEval
  · have ht : restartFourPhaseIncomingZeroEval d s1 ≠ 0 := by
      simpa only [s1] using h.second.incomingZeroEval
    rw [hs1] at ht
    simpa [restartFourPhaseIncomingZeroEval] using ht

/-- On the open two-step locus, the normalized core return is exactly the
coefficient chart of the twice-successive phase state. -/
theorem RestartFourPhaseTwoStepRegularData.squaredWeightReturn
    {d : RestartFourAlgebraicData}
    {qc : RestartFourParameterCoefficientState}
    (h : RestartFourPhaseTwoStepRegularData d qc) :
    generalSquaredWeightMap 4 (restartFourCoreRoot d qc.1)
        (generalSquaredWeightMap 4 (restartFourCoreRoot d qc.1)
          (restartFourPhaseCoefficientChartToWeight d qc.1 qc.2)) =
      restartFourPhaseCoefficientChartToWeight d qc.1
        (restartFourPhaseSuccessorState d qc.1
          (restartFourPhaseSuccessorState d qc.1 qc.2)) := by
  rw [generalSquaredWeightMap_eq_generalMonicSquaredWeightMap
      4 (restartFourCoreRoot d qc.1)
        (restartFourPhaseCoefficientChartToWeight d qc.1 qc.2)
        h.first_zero,
    h.first.monicSquaredWeightMap_eq_successorWeight,
    generalSquaredWeightMap_eq_generalMonicSquaredWeightMap
      4 (restartFourCoreRoot d qc.1)
        (restartFourPhaseCoefficientChartToWeight d qc.1
          (restartFourPhaseSuccessorState d qc.1 qc.2))
        h.second_zero,
    h.second.monicSquaredWeightMap_eq_successorWeight]

/-- The phase state obtained by conjugating two successors with the
current intrinsic chart. -/
def restartFourCurrentIntrinsicTwoStepPhaseReturn
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (z : RestartFourState) : RestartFourPhaseCoefficientState :=
  let c := restartFourCurrentPhaseCoordinateInverse hd q
    (restartFourIntrinsicPhaseState z)
  restartFourPhaseCoordinateMap d q
    (restartFourPhaseSuccessorState d q
      (restartFourPhaseSuccessorState d q c))

/-- The twice-successive phase return translated back to scalar state
coordinates, with both external coordinates zero. -/
def restartFourCurrentIntrinsicTwoStepScalarReturn
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (z : RestartFourState) : RestartFourState :=
  restartFourCurrentIntrinsicRawToScalarState d q
    (restartFourIntrinsicStateOfPhaseExternal
      (restartFourCurrentIntrinsicTwoStepPhaseReturn hd q
        (restartFourCurrentIntrinsicScalarToRawState d q z)) ![0, 0])

/-- Exact reduction of the raw current intrinsic return to two phase
successors on the zero-external regular locus. -/
theorem restartFourCurrentIntrinsicExactChartReturn_eq_twoStep
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} {z : RestartFourState}
    (hz5 : z 5 = 0) (hz6 : z 6 = 0)
    (hregular : RestartFourPhaseTwoStepRegularData d
      (q, restartFourCurrentPhaseCoordinateInverse hd q
        (restartFourIntrinsicPhaseState z))) :
    restartFourExactChartReturn d q
        (restartFourCurrentIntrinsicChartToWeight hd q)
        (restartFourCurrentIntrinsicWeightToChart d q) z =
      restartFourIntrinsicStateOfPhaseExternal
        (restartFourCurrentIntrinsicTwoStepPhaseReturn hd q z) ![0, 0] := by
  let c := restartFourCurrentPhaseCoordinateInverse hd q
    (restartFourIntrinsicPhaseState z)
  let c2 := restartFourPhaseSuccessorState d q
    (restartFourPhaseSuccessorState d q c)
  have hchart : restartFourCurrentIntrinsicChartToWeight hd q z =
      restartFourEmbedCoreWeight
        (restartFourPhaseCoefficientChartToWeight d q c) := by
    simpa only [c] using
      restartFourCurrentIntrinsicChartToWeight_zeroExternal hd hz5 hz6
  have hreturn : restartFourSelectedSquaredWeightReturn d q
      (restartFourCurrentIntrinsicChartToWeight hd q z) =
        restartFourEmbedCoreWeight
          (restartFourPhaseCoefficientChartToWeight d q c2) := by
    rw [hchart, restartFourSelectedSquaredWeightReturn_embedCoreWeight]
    congr 1
    simpa only [c, c2] using hregular.squaredWeightReturn
  have hnormalize : restartFourIntrinsicNormalizeCoreWeight
      (restartFourEmbedCoreWeight
        (restartFourPhaseCoefficientChartToWeight d q c2)) =
      restartFourPhaseCoefficientChartToWeight d q c2 := by
    funext i
    fin_cases i <;>
      simp [restartFourIntrinsicNormalizeCoreWeight,
        restartFourEmbedCoreWeight]
  have hcoefficient : restartFourPhaseWeightToCoefficientChart d q
      (restartFourPhaseCoefficientChartToWeight d q c2) = c2 := by
    exact restartFourPhaseWeightToCoefficientChart_toWeight
      hregular.first.core_injective hregular.returned_eval_ne
        hregular.returned_raw_sum_ne hregular.returned_weight_det_ne
  unfold restartFourExactChartReturn
  rw [hreturn]
  simp only [restartFourCurrentIntrinsicWeightToChart,
    restartFourCurrentIntrinsicCoreWeightToChart, hnormalize,
    hcoefficient]
  rfl

/-- The same exact two-successor reduction in the scalar coordinates used by
the leading field. -/
theorem restartFourCurrentCertifiedIntrinsicScalarReturn_eq_twoStep
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} {z : RestartFourState}
    (hz5 : z 5 = 0) (hz6 : z 6 = 0)
    (hregular : RestartFourPhaseTwoStepRegularData d
      (q, restartFourCurrentPhaseCoordinateInverse hd q
        (restartFourIntrinsicPhaseState
          (restartFourCurrentIntrinsicScalarToRawState d q z)))) :
    restartFourCurrentCertifiedIntrinsicScalarReturn d hd q z =
      restartFourCurrentIntrinsicRawToScalarState d q
        (restartFourIntrinsicStateOfPhaseExternal
          (restartFourCurrentIntrinsicTwoStepPhaseReturn hd q
            (restartFourCurrentIntrinsicScalarToRawState d q z)) ![0, 0]) := by
  let raw := restartFourCurrentIntrinsicScalarToRawState d q z
  have hraw5 : raw 5 = 0 := by
    simpa [raw, restartFourCurrentIntrinsicScalarToRawState] using hz5
  have hraw6 : raw 6 = 0 := by
    simpa [raw, restartFourCurrentIntrinsicScalarToRawState] using hz6
  have hraw := restartFourCurrentIntrinsicExactChartReturn_eq_twoStep
    hd hraw5 hraw6 hregular
  change restartFourCurrentIntrinsicRawToScalarState d q
      (restartFourExactChartReturn d q
        (restartFourCurrentIntrinsicChartToWeight hd q)
        (restartFourCurrentIntrinsicWeightToChart d q) raw) = _
  rw [hraw]

/-- As a germ at the certified point, the current scalar return on
the zero-external face is exactly the twice-successive phase return. -/
theorem restartFourCurrentCertifiedIntrinsicScalarReturn_eventually_eq_twoStep
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ qz in nhds
        (d.qStar, restartFourLeadingEquilibrium d d.qStar),
      qz.2 5 = 0 → qz.2 6 = 0 →
        restartFourCurrentCertifiedIntrinsicScalarReturn d hd qz.1 qz.2 =
          restartFourCurrentIntrinsicRawToScalarState d qz.1
            (restartFourIntrinsicStateOfPhaseExternal
              (restartFourCurrentIntrinsicTwoStepPhaseReturn hd qz.1
                (restartFourCurrentIntrinsicScalarToRawState
                  d qz.1 qz.2)) ![0, 0]) := by
  let p : RestartFourParameterState :=
    (d.qStar, restartFourLeadingEquilibrium d d.qStar)
  let F := restartFourCurrentIntrinsicScalarToCoefficientJoint hd
  let pP : RestartFourParameterCoefficientState :=
    (d.qStar, restartFourPhaseCoefficientBase (d.alpha d.qStar))
  have hF : Tendsto F (nhds p) (nhds pP) := by
    have ht :=
      (restartFourCurrentIntrinsicScalarToCoefficientJoint_analyticAt hd).continuousAt
    change Tendsto F (nhds p) (nhds (F p)) at ht
    rw [show F p = pP by
      simpa only [F, p, pP] using
        restartFourCurrentIntrinsicScalarToCoefficientJoint_base hd] at ht
    exact ht
  have eregular : ∀ᶠ qz in nhds p,
      RestartFourPhaseTwoStepRegularData d (F qz) :=
    hF.eventually <|
      (restartFourPhaseOpenTripleData_eventually hd).mono fun _ h ↦
        h.twoStepRegular hd
  change ∀ᶠ qz in nhds p, _
  filter_upwards [eregular] with qz hregular
  intro hz5 hz6
  apply restartFourCurrentCertifiedIntrinsicScalarReturn_eq_twoStep
    hd hz5 hz6
  simpa only [F, restartFourCurrentIntrinsicScalarToCoefficientJoint,
    restartFourCurrentIntrinsicScalarPhaseJoint] using hregular

/-! ## A germ equality, obtained by zeroing only the externals -/

/-- Project onto the zero-external face while retaining the parameter and
all five intrinsic core coordinates. -/
def restartFourCurrentZeroExternalProjection
    (qz : RestartFourParameterState) : RestartFourParameterState :=
  (qz.1, ![qz.2 0, qz.2 1, qz.2 2, qz.2 3, qz.2 4, 0, 0])

theorem restartFourCurrentZeroExternalProjection_continuous :
    Continuous restartFourCurrentZeroExternalProjection := by
  unfold restartFourCurrentZeroExternalProjection
  fun_prop

@[simp]
theorem restartFourCurrentZeroExternalProjection_base
    (d : RestartFourAlgebraicData) :
    restartFourCurrentZeroExternalProjection
        (d.qStar, restartFourLeadingEquilibrium d d.qStar) =
      (d.qStar, restartFourLeadingEquilibrium d d.qStar) := by
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> simp [restartFourCurrentZeroExternalProjection,
      restartFourLeadingEquilibrium]

/-- The return precomposed with the zero-external projection. -/
def restartFourCurrentZeroExternalReturnRestriction
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (qz : RestartFourParameterState) : RestartFourState :=
  restartFourCurrentCertifiedIntrinsicScalarReturn d hd
    (restartFourCurrentZeroExternalProjection qz).1
    (restartFourCurrentZeroExternalProjection qz).2

/-- The explicit twice-successive phase return with the same
zero-external precomposition. -/
def restartFourCurrentZeroExternalTwoStepRestriction
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (qz : RestartFourParameterState) : RestartFourState :=
  restartFourCurrentIntrinsicTwoStepScalarReturn hd
    (restartFourCurrentZeroExternalProjection qz).1
    (restartFourCurrentZeroExternalProjection qz).2

/-- The two zero-external restrictions are the same germ at the certified
point. -/
theorem restartFourCurrentZeroExternalReturnRestriction_eventuallyEq_twoStep
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    restartFourCurrentZeroExternalReturnRestriction hd =ᶠ[
        nhds (d.qStar, restartFourLeadingEquilibrium d d.qStar)]
      restartFourCurrentZeroExternalTwoStepRestriction hd := by
  let p : RestartFourParameterState :=
    (d.qStar, restartFourLeadingEquilibrium d d.qStar)
  have ht : Tendsto restartFourCurrentZeroExternalProjection
      (nhds p) (nhds p) := by
    have hc : Tendsto restartFourCurrentZeroExternalProjection
        (nhds p) (nhds (restartFourCurrentZeroExternalProjection p)) :=
      restartFourCurrentZeroExternalProjection_continuous.continuousAt
    rw [restartFourCurrentZeroExternalProjection_base] at hc
    exact hc
  have hlocal := ht.eventually
    (restartFourCurrentCertifiedIntrinsicScalarReturn_eventually_eq_twoStep hd)
  filter_upwards [hlocal] with qz hqz
  change restartFourCurrentCertifiedIntrinsicScalarReturn d hd
      (restartFourCurrentZeroExternalProjection qz).1
      (restartFourCurrentZeroExternalProjection qz).2 = _
  change _ = restartFourCurrentIntrinsicTwoStepScalarReturn hd
      (restartFourCurrentZeroExternalProjection qz).1
      (restartFourCurrentZeroExternalProjection qz).2
  exact hqz rfl rfl

/-- First jets of the physical and explicit two-successor restrictions
coincide. -/
theorem restartFourCurrentZeroExternalReturnRestriction_fderiv_eq_twoStep
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    fderiv ℝ (restartFourCurrentZeroExternalReturnRestriction hd)
        (d.qStar, restartFourLeadingEquilibrium d d.qStar) =
      fderiv ℝ (restartFourCurrentZeroExternalTwoStepRestriction hd)
        (d.qStar, restartFourLeadingEquilibrium d d.qStar) :=
  (restartFourCurrentZeroExternalReturnRestriction_eventuallyEq_twoStep
    hd).fderiv_eq

/-- Their complete second jets coincide as well. -/
theorem restartFourCurrentZeroExternalReturnRestriction_secondFDeriv_eq_twoStep
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    fderiv ℝ
        (fderiv ℝ (restartFourCurrentZeroExternalReturnRestriction hd))
        (d.qStar, restartFourLeadingEquilibrium d d.qStar) =
      fderiv ℝ
        (fderiv ℝ (restartFourCurrentZeroExternalTwoStepRestriction hd))
        (d.qStar, restartFourLeadingEquilibrium d d.qStar) :=
  ((restartFourCurrentZeroExternalReturnRestriction_eventuallyEq_twoStep
    hd).fderiv).fderiv_eq

end

end ProofProject
