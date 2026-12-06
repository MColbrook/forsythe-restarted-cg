module

public import ProofProject.RestartFourPhaseOpenAnalyticFactorData

@[expose] public section


/-!
# Analytic explicit factor coefficient and phase successor
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

structure RestartFourPhaseFactorAnalyticData
    (d : RestartFourAlgebraicData)
    (p : RestartFourParameterCoefficientState) : Prop where
  factorC : AnalyticAt ℝ (restartFourPhaseExplicitFactorC d) p
  successor : AnalyticAt ℝ (restartFourPhaseExplicitSuccessorJoint d) p

set_option maxHeartbeats 5000000 in
theorem restartFourPhaseFactorAnalyticData_of_regular
    {d : RestartFourAlgebraicData}
    {p : RestartFourParameterCoefficientState}
    (hroot : ∀ i : Fin 6, AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficientState ↦
        restartFourCoreRoot d qc.1 i) p)
    (hpartner : RestartFourPhasePartnerAnalyticData d p)
    (hC : restartFourPhaseExplicitFactorC d p ≠ 0) :
    RestartFourPhaseFactorAnalyticData d p := by
  let A : RestartFourParameterCoefficientState → ℝ[X] :=
    fun qc ↦ generalMonicPolynomial 4 qc.2.2
  let B : RestartFourParameterCoefficientState → ℝ[X] :=
    fun qc ↦ restartFourPhasePartnerPolynomial d qc.1 qc.2.1 (A qc)
  let product : RestartFourParameterCoefficientState → ℝ[X] :=
    fun qc ↦ restartFourPhaseFactorProduct qc.2.1 (A qc) (B qc)
  have hq : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficientState ↦ qc.1) p :=
    analyticAt_fst
  have hcoeff := restartFourPhaseFactorCoefficientAnalyticData_of_regular
    hroot hpartner
  have hproductCoeff (n : ℕ) : AnalyticAt ℝ
      (fun qc ↦ (product qc).coeff n) p := by
    simpa [product, A, B] using hcoeff.productCoeff n
  have hdeltaCoeff (n : ℕ) : AnalyticAt ℝ
      (fun qc ↦ (restartFourDelta d qc.1).coeff n) p :=
    hcoeff.deltaCoeff n
  have hq2 : AnalyticAt ℝ
      (fun qc ↦ restartFourPhaseExplicitQ2 d qc.1 qc.2.1
        (A qc) (B qc)) p := by
    simpa [A, B] using hcoeff.q2
  have hq1 : AnalyticAt ℝ
      (fun qc ↦ restartFourPhaseExplicitQ1 d qc.1 qc.2.1
        (A qc) (B qc)) p := by
    simpa [A, B] using hcoeff.q1
  have hq0 : AnalyticAt ℝ
      (fun qc ↦ restartFourPhaseExplicitQ0 d qc.1 qc.2.1
        (A qc) (B qc)) p := by
    simpa [A, B] using hcoeff.q0
  have hfactorC : AnalyticAt ℝ
      (restartFourPhaseExplicitFactorC d) p := by
    rw [show restartFourPhaseExplicitFactorC d =
      fun qc ↦ (product qc).coeff 1 -
        ((restartFourDelta d qc.1).coeff 0 *
            restartFourPhaseExplicitQ1 d qc.1 qc.2.1 (A qc) (B qc) +
          (restartFourDelta d qc.1).coeff 1 *
            restartFourPhaseExplicitQ0 d qc.1 qc.2.1 (A qc) (B qc)) by
      funext qc
      unfold restartFourPhaseExplicitFactorC
        restartFourPhaseExplicitC restartFourPhaseExplicitRemainder
      rw [coeff_sub, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      norm_num [Finset.sum_range_succ, product, A, B,
        restartFourPhaseExplicitQuotient,
        restartFourPhaseExplicitQ0, restartFourPhaseExplicitQ1,
        restartFourPhaseExplicitQ2]]
    exact (hproductCoeff 1).sub
      (((hdeltaCoeff 0).mul hq1).add ((hdeltaCoeff 1).mul hq0))
  have hR0 : AnalyticAt ℝ
      (fun qc ↦ (restartFourPhaseExplicitRemainder d qc.1 qc.2.1
        (A qc) (B qc)).coeff 0) p := by
    rw [show (fun qc ↦
        (restartFourPhaseExplicitRemainder d qc.1 qc.2.1
          (A qc) (B qc)).coeff 0) =
      fun qc ↦ (product qc).coeff 0 -
        (restartFourDelta d qc.1).coeff 0 *
          restartFourPhaseExplicitQ0 d qc.1 qc.2.1 (A qc) (B qc) by
      funext qc
      unfold restartFourPhaseExplicitRemainder
      rw [coeff_sub, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      norm_num [Finset.sum_range_succ, product, A, B,
        restartFourPhaseExplicitQuotient,
        restartFourPhaseExplicitQ0, restartFourPhaseExplicitQ1,
        restartFourPhaseExplicitQ2]]
    exact (hproductCoeff 0).sub ((hdeltaCoeff 0).mul hq0)
  have hsuccessor : AnalyticAt ℝ
      (restartFourPhaseExplicitSuccessorState d) p := by
    apply (hR0.neg.div hfactorC hC).prod
    apply AnalyticAt.pi
    intro j
    simpa [restartFourPhaseExplicitSuccessorState, A, B] using
      hpartner.coeff (j : ℕ)
  exact ⟨hfactorC, hq.prod hsuccessor⟩

end

end ProofProject
