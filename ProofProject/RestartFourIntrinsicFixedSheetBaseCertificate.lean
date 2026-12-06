module

public import ProofProject.RestartFourIntrinsicFixedSheetBaseRegular

@[expose] public section


/-!
# The certified regular point of the restart-four intrinsic fixed sheet

This module gives the exact `P \leftrightarrow Q` identities into the two-step
regularity predicate used by the nonlinear fixed-sheet theorem.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

set_option maxHeartbeats 800000

theorem restartFour_canonicalMonicPolynomial_weightP_eq_P
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetP :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightP d q a)).det ≠ 0) :
    canonicalMonicPolynomial 4 (restartFourCoreRoot d q)
        (restartFourWeightP d q a) = restartFourP := by
  have hcanonical := restartFourPhasePolynomial_eq_canonicalMonicPolynomial
    hcore restartFourP_isMonicOfDegree
      (restartFourP_eval_core_ne hfactor)
      (by
        rw [(restartFourPhaseCoefficientWeight_P_eq_weightP
          (a := a) hfactor hcore).2]
        exact hdetP)
  rw [(restartFourPhaseCoefficientWeight_P_eq_weightP
    (a := a) hfactor hcore).2] at hcanonical
  exact hcanonical.symm

theorem restartFour_canonicalMonicPolynomial_weightQ_eq_Q
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0) :
    canonicalMonicPolynomial 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a) = restartFourQ q := by
  have hcanonical := restartFourPhasePolynomial_eq_canonicalMonicPolynomial
    hcore (restartFourQ_isMonicOfDegree q)
      (restartFourQ_eval_core_ne hfactor)
      (by
        rw [(restartFourPhaseCoefficientWeight_Q_eq_weightQ
          (a := a) hfactor hcore).2]
        exact hdetQ)
  rw [(restartFourPhaseCoefficientWeight_Q_eq_weightQ
    (a := a) hfactor hcore).2] at hcanonical
  exact hcanonical.symm

theorem restartFour_canonicalMonicEnergy_weightP_eq_C
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetP :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightP d q a)).det ≠ 0) :
    canonicalMonicEnergy 4 (restartFourCoreRoot d q)
        (restartFourWeightP d q a) = restartFourC := by
  rw [canonicalMonicEnergy,
    restartFour_canonicalMonicPolynomial_weightP_eq_P
      hfactor hcore hdetP]
  have hweight :=
    (restartFourPhaseCoefficientWeight_P_eq_weightP
      (a := a) hfactor hcore).2
  have hnormalizer :=
    (restartFourPhaseCoefficientWeight_P_eq_weightP
      (a := a) hfactor hcore).1
  have hpartner := restartFourPhasePartnerRawWeight_P_eq_weightQ
    (d := d) (q := q) (a := a) hfactor hcore
  calc
    (∑ i : Fin 6, restartFourWeightP d q a i *
        restartFourP.eval (restartFourCoreRoot d q i) ^ 2) =
        restartFourC *
          ∑ i : Fin 6,
            restartFourPhasePartnerRawWeight d q a restartFourP i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hi := congrFun hweight i
      rw [restartFourPhaseCoefficientWeight, hnormalizer] at hi
      rw [← hi]
      rw [restartFourPhasePartnerRawWeight]
      ring
    _ = restartFourC *
        ∑ i : Fin 6, restartFourWeightQ d q a i := by rw [hpartner]
    _ = restartFourC := by rw [restartFourWeightQ_sum_eq_one hcore, mul_one]

theorem restartFour_canonicalMonicEnergy_weightQ_eq_C
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0) :
    canonicalMonicEnergy 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a) = restartFourC := by
  rw [canonicalMonicEnergy,
    restartFour_canonicalMonicPolynomial_weightQ_eq_Q
      hfactor hcore hdetQ]
  have hweight :=
    (restartFourPhaseCoefficientWeight_Q_eq_weightQ
      (a := a) hfactor hcore).2
  have hnormalizer :=
    (restartFourPhaseCoefficientWeight_Q_eq_weightQ
      (a := a) hfactor hcore).1
  have hpartner := restartFourPhasePartnerRawWeight_Q_eq_weightP
    (d := d) (q := q) (a := a) hfactor hcore
  calc
    (∑ i : Fin 6, restartFourWeightQ d q a i *
        (restartFourQ q).eval (restartFourCoreRoot d q i) ^ 2) =
        restartFourC *
          ∑ i : Fin 6,
            restartFourPhasePartnerRawWeight d q a (restartFourQ q) i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hi := congrFun hweight i
      rw [restartFourPhaseCoefficientWeight, hnormalizer] at hi
      rw [← hi]
      rw [restartFourPhasePartnerRawWeight]
      ring
    _ = restartFourC *
        ∑ i : Fin 6, restartFourWeightP d q a i := by rw [hpartner]
    _ = restartFourC := by rw [restartFourWeightP_sum_eq_one hcore, mul_one]

theorem restartFourPhaseCoefficientRawWeight_P_det_ne_zero
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetP :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightP d q a)).det ≠ 0) :
    (finiteMomentGram 4 (restartFourCoreRoot d q)
      (restartFourPhaseCoefficientRawWeight d q a restartFourP)).det ≠ 0 := by
  rw [restartFourPhaseCoefficientRawWeight_P_eq_invC_mul_weightP
    hfactor hcore]
  exact restartFour_finiteMomentGram_const_mul_det_ne_zero
    (inv_ne_zero (by norm_num [restartFourC])) hdetP

theorem restartFourPhaseCoefficientRawWeight_Q_det_ne_zero
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0) :
    (finiteMomentGram 4 (restartFourCoreRoot d q)
      (restartFourPhaseCoefficientRawWeight d q a (restartFourQ q))).det ≠ 0 := by
  rw [restartFourPhaseCoefficientRawWeight_Q_eq_invC_mul_weightQ
    hfactor hcore]
  exact restartFour_finiteMomentGram_const_mul_det_ne_zero
    (inv_ne_zero (by norm_num [restartFourC])) hdetQ

theorem restartFourPhaseStepRegular_baseP
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetP :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightP d q a)).det ≠ 0)
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0) :
    RestartFourPhaseStepRegular d q
      (restartFourPhaseCoefficientBase a) := by
  have hsuccessor := restartFourPhaseSuccessorState_base_eq_QState
    hfactor hcore hdetQ
  have hfixed := restartFourPhaseFactor_fixedSheet_coordinates
    (d := d) (q := q) (a := a) hfactor
  refine {
    core_injective := hcore
    incoming_eval_ne := ?_
    incoming_raw_sum_ne := ?_
    incoming_weight_det_ne := ?_
    partner_raw_det_ne := ?_
    factorC_ne := ?_
    partner_eval_ne := ?_
    successor_raw_sum_ne := ?_
    incoming_energy_ne := ?_ }
  · simpa using restartFourP_eval_core_ne hfactor
  · simpa using restartFourPhaseCoefficientRawWeight_P_sum_ne hfactor hcore
  · change (finiteMomentGram 4 (restartFourCoreRoot d q)
      (restartFourPhaseCoefficientWeight d q a
        (generalMonicPolynomial 4
          (restartFourPhaseCoefficientBase a).2))).det ≠ 0
    rw [restartFourPhaseCoefficientBase_polynomial,
      (restartFourPhaseCoefficientWeight_P_eq_weightP
        (a := a) hfactor hcore).2]
    exact hdetP
  · rw [restartFourPhaseCoefficientBase_polynomial,
      restartFourPhasePartnerRawWeight_P_eq_weightQ hfactor hcore]
    exact hdetQ
  · change restartFourPhaseFactorC d q a
      (generalMonicPolynomial 4 (restartFourPhaseCoefficientBase a).2)
      (restartFourPhasePartnerPolynomial d q a
        (generalMonicPolynomial 4
          (restartFourPhaseCoefficientBase a).2)) ≠ 0
    rw [restartFourPhaseCoefficientBase_polynomial,
      restartFourPhasePartnerPolynomial_P_eq_Q hfactor hcore hdetQ,
      hfixed.2.1]
    norm_num [restartFourC]
  · change ∀ i : Fin 6,
      (restartFourPhasePartnerPolynomial d q a
        (generalMonicPolynomial 4
          (restartFourPhaseCoefficientBase a).2)).eval
            (restartFourCoreRoot d q i) ≠ 0
    rw [restartFourPhaseCoefficientBase_polynomial,
      restartFourPhasePartnerPolynomial_P_eq_Q hfactor hcore hdetQ]
    exact restartFourQ_eval_core_ne hfactor
  · rw [hsuccessor, restartFourPhaseCoefficientQState_polynomial]
    exact restartFourPhaseCoefficientRawWeight_Q_sum_ne hfactor hcore
  · change canonicalMonicEnergy 4 (restartFourCoreRoot d q)
      (restartFourPhaseCoefficientWeight d q a
        (generalMonicPolynomial 4
          (restartFourPhaseCoefficientBase a).2)) ≠ 0
    rw [restartFourPhaseCoefficientBase_polynomial,
      (restartFourPhaseCoefficientWeight_P_eq_weightP
        (a := a) hfactor hcore).2,
      restartFour_canonicalMonicEnergy_weightP_eq_C
        hfactor hcore hdetP]
    norm_num [restartFourC]

theorem restartFourPhaseStepRegular_baseQ
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetP :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightP d q a)).det ≠ 0)
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0) :
    RestartFourPhaseStepRegular d q
      (restartFourPhaseCoefficientQState q a) := by
  have hsuccessor := restartFourPhaseSuccessorState_QState_eq_base
    hfactor hcore hdetP
  have hfixed := restartFourPhaseFactor_swappedFixedSheet_coordinates
    (d := d) (q := q) (a := a) hfactor
  refine {
    core_injective := hcore
    incoming_eval_ne := ?_
    incoming_raw_sum_ne := ?_
    incoming_weight_det_ne := ?_
    partner_raw_det_ne := ?_
    factorC_ne := ?_
    partner_eval_ne := ?_
    successor_raw_sum_ne := ?_
    incoming_energy_ne := ?_ }
  · simpa using restartFourQ_eval_core_ne hfactor
  · simpa using restartFourPhaseCoefficientRawWeight_Q_sum_ne hfactor hcore
  · change (finiteMomentGram 4 (restartFourCoreRoot d q)
      (restartFourPhaseCoefficientWeight d q a
        (generalMonicPolynomial 4
          (restartFourPhaseCoefficientQState q a).2))).det ≠ 0
    rw [restartFourPhaseCoefficientQState_polynomial,
      (restartFourPhaseCoefficientWeight_Q_eq_weightQ
        (a := a) hfactor hcore).2]
    exact hdetQ
  · rw [restartFourPhaseCoefficientQState_polynomial,
      restartFourPhasePartnerRawWeight_Q_eq_weightP hfactor hcore]
    exact hdetP
  · change restartFourPhaseFactorC d q a
      (generalMonicPolynomial 4 (restartFourPhaseCoefficientQState q a).2)
      (restartFourPhasePartnerPolynomial d q a
        (generalMonicPolynomial 4
          (restartFourPhaseCoefficientQState q a).2)) ≠ 0
    rw [restartFourPhaseCoefficientQState_polynomial,
      restartFourPhasePartnerPolynomial_Q_eq_P hfactor hcore hdetP,
      hfixed.2.1]
    norm_num [restartFourC]
  · change ∀ i : Fin 6,
      (restartFourPhasePartnerPolynomial d q a
        (generalMonicPolynomial 4
          (restartFourPhaseCoefficientQState q a).2)).eval
            (restartFourCoreRoot d q i) ≠ 0
    rw [restartFourPhaseCoefficientQState_polynomial,
      restartFourPhasePartnerPolynomial_Q_eq_P hfactor hcore hdetP]
    exact restartFourP_eval_core_ne hfactor
  · rw [hsuccessor, restartFourPhaseCoefficientBase_polynomial]
    exact restartFourPhaseCoefficientRawWeight_P_sum_ne hfactor hcore
  · change canonicalMonicEnergy 4 (restartFourCoreRoot d q)
      (restartFourPhaseCoefficientWeight d q a
        (generalMonicPolynomial 4
          (restartFourPhaseCoefficientQState q a).2)) ≠ 0
    rw [restartFourPhaseCoefficientQState_polynomial,
      (restartFourPhaseCoefficientWeight_Q_eq_weightQ
        (a := a) hfactor hcore).2,
      restartFour_canonicalMonicEnergy_weightQ_eq_C
        hfactor hcore hdetQ]
    norm_num [restartFourC]

/-- The specified certificate supplies every denominator used by the full
nonlinear fixed-sheet involution at its distinguished point. -/
theorem restartFourPhaseZeroNormalTwoStepRegular_base_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    RestartFourPhaseZeroNormalTwoStepRegular d q
      (restartFourPhaseCoefficientBase (d.alpha q)) := by
  let a := d.alpha q
  have hdata := hd.2.2.2.2.2.1 q hq
  have hfactor := hdata.2.2.1
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d q) :=
    (hdata.1.1.comp hcoreIndex).injective
  have hdetP :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightP d q a)).det ≠ 0 := by
    simpa only [a] using
      restartFourWeightP_momentGram_det_ne_zero_of_certificate hd hq
  have hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0 := by
    simpa only [a] using
      restartFourWeightQ_momentGram_det_ne_zero_of_certificate hd hq
  have hsuccessor := restartFourPhaseSuccessorState_base_eq_QState
    hfactor hcore hdetQ
  have hnormal : restartFourPhaseFactorU d q a restartFourP
      (restartFourPhasePartnerPolynomial d q a restartFourP) = 0 := by
    rw [restartFourPhasePartnerPolynomial_P_eq_Q hfactor hcore hdetQ]
    exact (restartFourPhaseFactor_fixedSheet_coordinates
      (d := d) (q := q) (a := a) hfactor).1
  refine {
    first := restartFourPhaseStepRegular_baseP
      hfactor hcore hdetP hdetQ
    second := ?_
    incoming_raw_det_ne := ?_
    normal_zero := ?_ }
  · rw [hsuccessor]
    exact restartFourPhaseStepRegular_baseQ
      hfactor hcore hdetP hdetQ
  · rw [restartFourPhaseCoefficientBase_polynomial]
    exact restartFourPhaseCoefficientRawWeight_P_det_ne_zero
      hfactor hcore hdetP
  · rw [show (restartFourPhaseCoefficientBase (d.alpha q)).1 = a by rfl,
      restartFourPhaseCoefficientBase_polynomial]
    exact hnormal

end

end ProofProject
