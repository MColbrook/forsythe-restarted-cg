module

public import ProofProject.RestartFourPhasePartnerAnalyticData

@[expose] public section


/-!
# Analytic coefficients of the restart-four factor product
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

structure RestartFourPhaseProductCoefficientAnalyticData
    (d : RestartFourAlgebraicData)
    (p : RestartFourParameterCoefficientState) : Prop where
  productCoeff : ∀ n : ℕ, AnalyticAt ℝ
    (fun qc ↦ (restartFourPhaseFactorProduct qc.2.1
      (generalMonicPolynomial 4 qc.2.2)
      (restartFourPhasePartnerPolynomial d qc.1 qc.2.1
        (generalMonicPolynomial 4 qc.2.2))).coeff n) p

set_option maxHeartbeats 3000000 in
theorem restartFourPhaseProductCoefficientAnalyticData_of_regular
    {d : RestartFourAlgebraicData}
    {p : RestartFourParameterCoefficientState}
    (hpartner : RestartFourPhasePartnerAnalyticData d p) :
    RestartFourPhaseProductCoefficientAnalyticData d p := by
  let A : RestartFourParameterCoefficientState → ℝ[X] :=
    fun qc ↦ generalMonicPolynomial 4 qc.2.2
  let B : RestartFourParameterCoefficientState → ℝ[X] :=
    fun qc ↦ restartFourPhasePartnerPolynomial d qc.1 qc.2.1 (A qc)
  let product : RestartFourParameterCoefficientState → ℝ[X] :=
    fun qc ↦ restartFourPhaseFactorProduct qc.2.1 (A qc) (B qc)
  have ha : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficientState ↦ qc.2.1) p := by
    change AnalyticAt ℝ (Prod.fst ∘ Prod.snd) p
    exact analyticAt_fst.comp analyticAt_snd
  have hc (j : Fin 4) : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficientState ↦ qc.2.2 j) p := by
    let proj : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    change AnalyticAt ℝ (proj ∘ Prod.snd ∘ Prod.snd) p
    exact (proj.analyticAt _).comp (analyticAt_snd.comp analyticAt_snd)
  have hBcoeff (n : ℕ) : AnalyticAt ℝ
      (fun qc ↦ (B qc).coeff n) p := by
    simpa [B, A] using hpartner.coeff n
  have hAcoeff (n : ℕ) : AnalyticAt ℝ
      (fun qc ↦ (A qc).coeff n) p := by
    simp only [A, generalMonicPolynomial, coeff_add, coeff_X_pow,
      finsetSum_coeff, coeff_C_mul]
    apply analyticAt_const.add
    apply Finset.univ.analyticAt_fun_sum
    intro j _hj
    exact (hc j).mul analyticAt_const
  have hrecoveryCoeff (n : ℕ) : AnalyticAt ℝ
      (fun qc ↦ (X - C qc.2.1 : ℝ[X]).coeff n) p := by
    have hCcoeff : AnalyticAt ℝ
        (fun qc ↦ (C qc.2.1 : ℝ[X]).coeff n) p := by
      simp only [coeff_C]
      split_ifs
      · exact ha
      · exact analyticAt_const
    have hX : AnalyticAt ℝ
        (fun _ : RestartFourParameterCoefficientState ↦ (X : ℝ[X]).coeff n) p :=
      analyticAt_const
    convert hX.sub hCcoeff using 1
    funext qc
    simp only [coeff_sub, Pi.sub_apply]
  have hproductCoeff (n : ℕ) : AnalyticAt ℝ
      (fun qc ↦ (product qc).coeff n) p := by
    unfold product restartFourPhaseFactorProduct
    simp only [coeff_mul]
    apply Finset.analyticAt_fun_sum
    intro jk _hjk
    apply AnalyticAt.mul
    · apply Finset.analyticAt_fun_sum
      intro uv _huv
      exact (hrecoveryCoeff uv.1).mul (hAcoeff uv.2)
    · exact hBcoeff jk.2
  refine ⟨?_⟩
  intro n
  simpa [product, A, B] using hproductCoeff n

end

end ProofProject
