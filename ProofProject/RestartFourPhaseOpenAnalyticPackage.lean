module

public import ProofProject.RestartFourPhaseFactorAnalyticData

@[expose] public section


/-!
# Complete open analytic package and exact phase identities
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

/-- Every open regular-locus scalar is analytic at a regular phase point. -/
theorem restartFourPhaseOpenAnalyticData_of_regular
    {d : RestartFourAlgebraicData}
    {p : RestartFourParameterCoefficientState}
    (hroot : ∀ i : Fin 6, AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficientState ↦
        restartFourCoreRoot d qc.1 i) p)
    (hstep : RestartFourPhaseStepRegular d p.1 p.2)
    (hC : restartFourPhaseExplicitFactorC d p ≠ 0) :
    RestartFourPhaseOpenAnalyticData d p := by
  have hraw := restartFourPhaseRawAnalyticData_of_regular hroot hstep
  have hpartner := restartFourPhasePartnerAnalyticData_of_regular
    hroot hstep hraw
  have hfactor := restartFourPhaseFactorAnalyticData_of_regular
    hroot hpartner hC
  exact {
    incomingEval := hraw.incomingEval
    incomingRawSum := hraw.rawSum
    incomingWeightDet := hraw.weightDet
    incomingRawDet := hraw.rawDet
    partnerRawDet := hpartner.rawDet
    partnerEval := hpartner.eval
    explicitFactorC := hfactor.factorC
    explicitSuccessorJoint := hfactor.successor
    incomingEnergy := hraw.energy
    incomingZeroEval := hraw.zeroEval }

/-- On the regular phase moment locus, explicit `C` is the intrinsic
remainder coefficient. -/
theorem restartFourPhaseExplicitFactorC_eq_factorC
    {d : RestartFourAlgebraicData}
    {qc : RestartFourParameterCoefficientState}
    (hcore : Function.Injective (restartFourCoreRoot d qc.1))
    (hAeval : ∀ i : Fin 6, restartFourPhaseIncomingEval d qc i ≠ 0)
    (hpartnerDet : restartFourPhasePartnerRawDet d qc ≠ 0) :
    restartFourPhaseExplicitFactorC d qc =
      restartFourPhaseFactorC d qc.1 qc.2.1
        (generalMonicPolynomial 4 qc.2.2)
        (restartFourPhasePartnerPolynomial d qc.1 qc.2.1
          (generalMonicPolynomial 4 qc.2.2)) := by
  let A := generalMonicPolynomial 4 qc.2.2
  let B := restartFourPhasePartnerPolynomial d qc.1 qc.2.1 A
  have hmom := restartFourPhasePartner_factor_moments
    (d := d) (q := qc.1) (a := qc.2.1) (A := A)
    (by simpa [restartFourPhaseIncomingEval, A] using hAeval)
    (by simpa [restartFourPhasePartnerRawDet, A, B] using hpartnerDet)
  have hrem := restartFourPhaseFactorRemainder_natDegree_le_one
    hcore hmom
  have hcoords := restartFourPhaseExplicitCoordinates_eq_factorCoordinates
    (generalMonicPolynomial_isMonicOfDegree (by norm_num) qc.2.2)
    (restartFourPhasePartnerPolynomial_isMonicOfDegree
      d qc.1 qc.2.1 A) hrem
  have h := congrFun hcoords (1 : Fin 4)
  simpa [restartFourPhaseExplicitFactorC,
    restartFourPhaseExplicitCoordinates, A, B] using h

/-- On the same locus, the explicit successor is the phase
successor. -/
theorem restartFourPhaseExplicitSuccessorJoint_eq_successor
    {d : RestartFourAlgebraicData}
    {qc : RestartFourParameterCoefficientState}
    (hcore : Function.Injective (restartFourCoreRoot d qc.1))
    (hAeval : ∀ i : Fin 6, restartFourPhaseIncomingEval d qc i ≠ 0)
    (hpartnerDet : restartFourPhasePartnerRawDet d qc ≠ 0) :
    restartFourPhaseExplicitSuccessorJoint d qc =
      (qc.1, restartFourPhaseSuccessorState d qc.1 qc.2) := by
  let A := generalMonicPolynomial 4 qc.2.2
  let B := restartFourPhasePartnerPolynomial d qc.1 qc.2.1 A
  have hmom := restartFourPhasePartner_factor_moments
    (d := d) (q := qc.1) (a := qc.2.1) (A := A)
    (by simpa [restartFourPhaseIncomingEval, A] using hAeval)
    (by simpa [restartFourPhasePartnerRawDet, A, B] using hpartnerDet)
  have hrem := restartFourPhaseFactorRemainder_natDegree_le_one
    hcore hmom
  have hR := restartFourPhaseExplicitRemainder_eq_factorRemainder
    (generalMonicPolynomial_isMonicOfDegree (by norm_num) qc.2.2)
    (restartFourPhasePartnerPolynomial_isMonicOfDegree
      d qc.1 qc.2.1 A) hrem
  have hC := restartFourPhaseExplicitFactorC_eq_factorC
    hcore hAeval hpartnerDet
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change
        -(restartFourPhaseExplicitRemainder d qc.1 qc.2.1 A B).coeff 0 /
            restartFourPhaseExplicitFactorC d qc =
          -(restartFourPhaseFactorRemainder d qc.1 qc.2.1 A B).coeff 0 /
            restartFourPhaseFactorC d qc.1 qc.2.1 A B
      rw [hR, hC]
    · rfl

/-- The scalar normal coordinate of the explicit phase map equals the
intrinsic quotient coordinate on the phase moment locus. -/
theorem restartFourPhaseFactorU_eq_coordinate_zero
    {d : RestartFourAlgebraicData}
    {qc : RestartFourParameterCoefficientState}
    (hcore : Function.Injective (restartFourCoreRoot d qc.1))
    (hAeval : ∀ i : Fin 6, restartFourPhaseIncomingEval d qc i ≠ 0)
    (hpartnerDet : restartFourPhasePartnerRawDet d qc ≠ 0) :
    restartFourPhaseFactorU d qc.1 qc.2.1
        (generalMonicPolynomial 4 qc.2.2)
        (restartFourPhasePartnerPolynomial d qc.1 qc.2.1
          (generalMonicPolynomial 4 qc.2.2)) =
      (restartFourPhaseCoordinateMap d qc.1 qc.2).2 0 := by
  let A := generalMonicPolynomial 4 qc.2.2
  let B := restartFourPhasePartnerPolynomial d qc.1 qc.2.1 A
  have hmom := restartFourPhasePartner_factor_moments
    (d := d) (q := qc.1) (a := qc.2.1) (A := A)
    (by simpa [restartFourPhaseIncomingEval, A] using hAeval)
    (by simpa [restartFourPhasePartnerRawDet, A, B] using hpartnerDet)
  have hrem := restartFourPhaseFactorRemainder_natDegree_le_one
    hcore hmom
  have hcoords := restartFourPhaseExplicitCoordinates_eq_factorCoordinates
    (generalMonicPolynomial_isMonicOfDegree (by norm_num) qc.2.2)
    (restartFourPhasePartnerPolynomial_isMonicOfDegree
      d qc.1 qc.2.1 A) hrem
  have h := congrFun hcoords (0 : Fin 4)
  simpa [restartFourPhaseCoordinateMap,
    restartFourPhaseCoefficientPartner,
    restartFourPhaseExplicitCoordinates, A, B] using h.symm

end

end ProofProject
