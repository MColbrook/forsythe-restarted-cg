module

public import ProofProject.RestartFourPhaseProductCoefficientAnalyticData

@[expose] public section


/-!
# Factor-level open analytic data for the restart-four phase blocks

This continuation is kept separate from the raw, partner, and product
coefficient layers so that those expensive layers are cached while the
explicit factor and successor formulas are checked.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

/-- Analytic polynomial coefficients used by the explicit factor chart. -/
structure RestartFourPhaseFactorCoefficientAnalyticData
    (d : RestartFourAlgebraicData)
    (p : RestartFourParameterCoefficientState) : Prop where
  productCoeff : ∀ n : ℕ, AnalyticAt ℝ
    (fun qc ↦ (restartFourPhaseFactorProduct qc.2.1
      (generalMonicPolynomial 4 qc.2.2)
      (restartFourPhasePartnerPolynomial d qc.1 qc.2.1
        (generalMonicPolynomial 4 qc.2.2))).coeff n) p
  deltaCoeff : ∀ n : ℕ, AnalyticAt ℝ
    (fun qc ↦ (restartFourDelta d qc.1).coeff n) p
  q2 : AnalyticAt ℝ
    (fun qc ↦ restartFourPhaseExplicitQ2 d qc.1 qc.2.1
      (generalMonicPolynomial 4 qc.2.2)
      (restartFourPhasePartnerPolynomial d qc.1 qc.2.1
        (generalMonicPolynomial 4 qc.2.2))) p
  q1 : AnalyticAt ℝ
    (fun qc ↦ restartFourPhaseExplicitQ1 d qc.1 qc.2.1
      (generalMonicPolynomial 4 qc.2.2)
      (restartFourPhasePartnerPolynomial d qc.1 qc.2.1
        (generalMonicPolynomial 4 qc.2.2))) p
  q0 : AnalyticAt ℝ
    (fun qc ↦ restartFourPhaseExplicitQ0 d qc.1 qc.2.1
      (generalMonicPolynomial 4 qc.2.2)
      (restartFourPhasePartnerPolynomial d qc.1 qc.2.1
        (generalMonicPolynomial 4 qc.2.2))) p

set_option maxHeartbeats 5000000 in
theorem restartFourPhaseFactorCoefficientAnalyticData_of_regular
    {d : RestartFourAlgebraicData}
    {p : RestartFourParameterCoefficientState}
    (hroot : ∀ i : Fin 6, AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficientState ↦
        restartFourCoreRoot d qc.1 i) p)
    (hpartner : RestartFourPhasePartnerAnalyticData d p) :
    RestartFourPhaseFactorCoefficientAnalyticData d p := by
  let A : RestartFourParameterCoefficientState → ℝ[X] :=
    fun qc ↦ generalMonicPolynomial 4 qc.2.2
  let B : RestartFourParameterCoefficientState → ℝ[X] :=
    fun qc ↦ restartFourPhasePartnerPolynomial d qc.1 qc.2.1 (A qc)
  let product : RestartFourParameterCoefficientState → ℝ[X] :=
    fun qc ↦ restartFourPhaseFactorProduct qc.2.1 (A qc) (B qc)
  have hproduct :=
    restartFourPhaseProductCoefficientAnalyticData_of_regular hpartner
  have hproductCoeff (n : ℕ) : AnalyticAt ℝ
      (fun qc ↦ (product qc).coeff n) p := by
    simpa [product, A, B] using hproduct.productCoeff n
  have hdeltaCoeff (n : ℕ) : AnalyticAt ℝ
      (fun qc ↦ (restartFourDelta d qc.1).coeff n) p := by
    have ht := analyticAt_coeff_prod_X_sub_C hroot n
    apply ht.congr
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  have hq2 : AnalyticAt ℝ
      (fun qc ↦ restartFourPhaseExplicitQ2 d qc.1 qc.2.1
        (A qc) (B qc)) p := by
    unfold restartFourPhaseExplicitQ2
    exact (hproductCoeff 8).sub (hdeltaCoeff 5)
  have hq1 : AnalyticAt ℝ
      (fun qc ↦ restartFourPhaseExplicitQ1 d qc.1 qc.2.1
        (A qc) (B qc)) p := by
    unfold restartFourPhaseExplicitQ1
    exact ((hproductCoeff 7).sub ((hdeltaCoeff 5).mul hq2)).sub
      (hdeltaCoeff 4)
  have hq0 : AnalyticAt ℝ
      (fun qc ↦ restartFourPhaseExplicitQ0 d qc.1 qc.2.1
        (A qc) (B qc)) p := by
    unfold restartFourPhaseExplicitQ0
    exact (((hproductCoeff 6).sub ((hdeltaCoeff 5).mul hq1)).sub
      ((hdeltaCoeff 4).mul hq2)).sub (hdeltaCoeff 3)
  exact {
    productCoeff := by intro n; simpa [product, A, B] using hproductCoeff n
    deltaCoeff := hdeltaCoeff
    q2 := by simpa [A, B] using hq2
    q1 := by simpa [A, B] using hq1
    q0 := by simpa [A, B] using hq0 }

end

end ProofProject
