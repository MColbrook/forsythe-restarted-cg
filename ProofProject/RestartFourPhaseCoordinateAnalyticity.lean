module

public import ProofProject.RestartFourPhaseCoordinateMap

@[expose] public section


/-!
# Analyticity of the restart-four phase coordinates

All four intrinsic coordinates are expressed through finitely many scalar
coefficients. This file proves analyticity of the actual canonical-partner
map at the certified fixed sheet directly from those formulas.
-/

namespace ProofProject

noncomputable section

open Polynomial

set_option maxHeartbeats 2000000

/-- Every coefficient of the incoming monic quartic is analytic in its
four coefficient parameters. -/
private theorem incoming_coefficient_analyticAt
    (n : ℕ) (c : RestartFourPhaseCoefficientState) :
    AnalyticAt ℝ
      (fun x : RestartFourPhaseCoefficientState ↦
        (generalMonicPolynomial 4 x.2).coeff n) c := by
  have hc (j : Fin 4) : AnalyticAt ℝ
      (fun x : RestartFourPhaseCoefficientState ↦ x.2 j) c := by
    let proj : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    change AnalyticAt ℝ (proj ∘ fun x ↦ x.2) c
    exact (proj.analyticAt c.2).comp analyticAt_snd
  simp only [generalMonicPolynomial, coeff_add, coeff_X_pow,
    finsetSum_coeff, coeff_C_mul]
  apply analyticAt_const.add
  apply Finset.univ.analyticAt_fun_sum
  intro j _hj
  exact (hc j).mul analyticAt_const

/-- The actual coefficient-to-factor map is analytic at the displayed
fixed sheet. -/
theorem restartFourPhaseCoordinateMap_analyticAt_base
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0) :
    AnalyticAt ℝ (restartFourPhaseCoordinateMap d q)
      (restartFourPhaseCoefficientBase a) := by
  let c0 := restartFourPhaseCoefficientBase a
  let incoming : RestartFourPhaseCoefficientState → ℝ[X] :=
    fun c ↦ generalMonicPolynomial 4 c.2
  let raw : RestartFourPhaseCoefficientState → Fin 6 → ℝ :=
    fun c ↦ restartFourPhasePartnerRawWeight d q c.1 (incoming c)
  let partner : RestartFourPhaseCoefficientState → ℝ[X] :=
    fun c ↦ restartFourPhaseCoefficientPartner d q c
  let factorProduct : RestartFourPhaseCoefficientState → ℝ[X] :=
    fun c ↦ restartFourPhaseFactorProduct c.1 (incoming c) (partner c)
  have hc0poly : incoming c0 = restartFourP := by
    simp [incoming, c0]
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  have hPeval (i : Fin 6) :
      restartFourP.eval (restartFourCoreRoot d q i) ≠ 0 := by
    intro hp
    have hprod := restartFour_coreRoot_product_eq_C hfactor i
    rw [hp, zero_mul] at hprod
    exact hC hprod.symm
  have hdelta (i : Fin 6) :
      (restartFourDelta d q).derivative.eval
          (restartFourCoreRoot d q i) ≠ 0 :=
    restartFourDelta_derivative_coreRoot_ne_zero hcore i
  have hinEval (i : Fin 6) : AnalyticAt ℝ
      (fun c : RestartFourPhaseCoefficientState ↦
        (incoming c).eval (restartFourCoreRoot d q i)) c0 := by
    simp only [incoming, generalMonicPolynomial_eval, generalMonicEval,
      lowerPolynomialEval]
    apply analyticAt_const.add
    apply Finset.univ.analyticAt_fun_sum
    intro j _hj
    let proj : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    have hcoord : AnalyticAt ℝ
        (fun c : RestartFourPhaseCoefficientState ↦ c.2 j) c0 := by
      change AnalyticAt ℝ (proj ∘ fun c ↦ c.2) c0
      exact (proj.analyticAt c0.2).comp analyticAt_snd
    exact hcoord.mul analyticAt_const
  have hraw (i : Fin 6) : AnalyticAt ℝ
      (fun c : RestartFourPhaseCoefficientState ↦ raw c i) c0 := by
    have hden :
        (incoming c0).eval (restartFourCoreRoot d q i) *
          (restartFourDelta d q).derivative.eval
            (restartFourCoreRoot d q i) ≠ 0 := by
      rw [hc0poly]
      exact mul_ne_zero (hPeval i) (hdelta i)
    change AnalyticAt ℝ
      (fun c : RestartFourPhaseCoefficientState ↦
        ((restartFourCoreRoot d q i - c.1) /
            ((incoming c).eval (restartFourCoreRoot d q i) *
              (restartFourDelta d q).derivative.eval
                (restartFourCoreRoot d q i))) *
          (incoming c).eval (restartFourCoreRoot d q i) ^ 2) c0
    exact ((analyticAt_const.sub analyticAt_fst).div
      ((hinEval i).mul analyticAt_const) hden).mul ((hinEval i).pow 2)
  have hrawVec : AnalyticAt ℝ raw c0 := by
    apply AnalyticAt.pi
    exact hraw
  have hrawBase : raw c0 = restartFourWeightQ d q a := by
    dsimp only [raw]
    rw [hc0poly]
    change restartFourPhasePartnerRawWeight d q a restartFourP =
        restartFourWeightQ d q a
    exact restartFourPhasePartnerRawWeight_P_eq_weightQ hfactor hcore
  have hdetRaw :
      (finiteMomentGram 4 (restartFourCoreRoot d q) (raw c0)).det ≠ 0 := by
    rw [hrawBase]
    exact hdetQ
  have hpartnerCoefficients : AnalyticAt ℝ
      (fun c : RestartFourPhaseCoefficientState ↦
        generalMonicCoefficients 4 (restartFourCoreRoot d q) (raw c)) c0 := by
    exact analyticAt_generalMonicCoefficients_comp 4
      (fun _ : RestartFourPhaseCoefficientState ↦ restartFourCoreRoot d q)
      raw (fun _ ↦ analyticAt_const) hraw hdetRaw
  have hpartnerCoeffVector (j : Fin 4) : AnalyticAt ℝ
      (fun c : RestartFourPhaseCoefficientState ↦
        generalMonicCoefficients 4 (restartFourCoreRoot d q) (raw c) j) c0 := by
    let proj : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    change AnalyticAt ℝ
      (proj ∘ fun c : RestartFourPhaseCoefficientState ↦
        generalMonicCoefficients 4 (restartFourCoreRoot d q) (raw c)) c0
    exact (proj.analyticAt _).comp hpartnerCoefficients
  have hpartnerCoeff (n : ℕ) : AnalyticAt ℝ
      (fun c : RestartFourPhaseCoefficientState ↦ (partner c).coeff n) c0 := by
    change AnalyticAt ℝ
      (fun c : RestartFourPhaseCoefficientState ↦
        (generalMonicPolynomial 4
          (generalMonicCoefficients 4 (restartFourCoreRoot d q) (raw c))).coeff n) c0
    simp only [generalMonicPolynomial, coeff_add, coeff_X_pow,
      finsetSum_coeff, coeff_C_mul]
    apply analyticAt_const.add
    apply Finset.univ.analyticAt_fun_sum
    intro j _hj
    exact (hpartnerCoeffVector j).mul analyticAt_const
  have hincomingCoeff (n : ℕ) : AnalyticAt ℝ
      (fun c : RestartFourPhaseCoefficientState ↦ (incoming c).coeff n) c0 := by
    exact incoming_coefficient_analyticAt n c0
  have hrecoveryCoeff (n : ℕ) : AnalyticAt ℝ
      (fun c : RestartFourPhaseCoefficientState ↦
        (X - C c.1 : ℝ[X]).coeff n) c0 := by
    have ha : AnalyticAt ℝ
        (fun c : RestartFourPhaseCoefficientState ↦ c.1) c0 :=
      analyticAt_fst
    have hCc : AnalyticAt ℝ
        (fun c : RestartFourPhaseCoefficientState ↦ (C c.1 : ℝ[X]).coeff n) c0 := by
      simp only [coeff_C]
      split_ifs
      · exact ha
      · exact analyticAt_const
    have hX : AnalyticAt ℝ
        (fun _ : RestartFourPhaseCoefficientState ↦ (X : ℝ[X]).coeff n) c0 :=
      analyticAt_const
    convert hX.sub hCc using 1
    funext c
    simp only [coeff_sub, Pi.sub_apply]
  have hfactorCoeff (n : ℕ) : AnalyticAt ℝ
      (fun c : RestartFourPhaseCoefficientState ↦
        (factorProduct c).coeff n) c0 := by
    unfold factorProduct restartFourPhaseFactorProduct
    simp only [coeff_mul]
    apply Finset.analyticAt_fun_sum
    intro jk _hjk
    apply AnalyticAt.mul
    · apply Finset.analyticAt_fun_sum
      intro uv _huv
      exact (hrecoveryCoeff uv.1).mul (hincomingCoeff uv.2)
    · exact hpartnerCoeff jk.2
  have hq2 : AnalyticAt ℝ
      (fun c : RestartFourPhaseCoefficientState ↦
        restartFourPhaseExplicitQ2 d q c.1 (incoming c) (partner c)) c0 := by
    unfold restartFourPhaseExplicitQ2
    exact (hfactorCoeff 8).sub analyticAt_const
  have hq1 : AnalyticAt ℝ
      (fun c : RestartFourPhaseCoefficientState ↦
        restartFourPhaseExplicitQ1 d q c.1 (incoming c) (partner c)) c0 := by
    unfold restartFourPhaseExplicitQ1
    fun_prop
  have hq0 : AnalyticAt ℝ
      (fun c : RestartFourPhaseCoefficientState ↦
        restartFourPhaseExplicitQ0 d q c.1 (incoming c) (partner c)) c0 := by
    unfold restartFourPhaseExplicitQ0
    fun_prop
  have hU : AnalyticAt ℝ
      (fun c : RestartFourPhaseCoefficientState ↦
        restartFourPhaseExplicitU d q c.1 (incoming c) (partner c)) c0 := by
    unfold restartFourPhaseExplicitU
    have ha : AnalyticAt ℝ
        (fun c : RestartFourPhaseCoefficientState ↦ c.1) c0 :=
      analyticAt_fst
    exact hq0.add (ha.mul (hq1.add (ha.mul (hq2.add ha))))
  have hH0 : AnalyticAt ℝ
      (fun c : RestartFourPhaseCoefficientState ↦
        (restartFourPhaseExplicitH d q c.1 (incoming c) (partner c)).coeff 0) c0 := by
    simp only [restartFourPhaseExplicitH]
    simp
    have ha : AnalyticAt ℝ
        (fun c : RestartFourPhaseCoefficientState ↦ c.1) c0 :=
      analyticAt_fst
    exact hq1.add (ha.mul (hq2.add ha))
  have hH1 : AnalyticAt ℝ
      (fun c : RestartFourPhaseCoefficientState ↦
        (restartFourPhaseExplicitH d q c.1 (incoming c) (partner c)).coeff 1) c0 := by
    simp only [restartFourPhaseExplicitH]
    simp
    have ha : AnalyticAt ℝ
        (fun c : RestartFourPhaseCoefficientState ↦ c.1) c0 :=
      analyticAt_fst
    exact hq2.add ha
  have hQ0 : AnalyticAt ℝ
      (fun c : RestartFourPhaseCoefficientState ↦
        (restartFourPhaseExplicitQuotient d q c.1
          (incoming c) (partner c)).coeff 0) c0 := by
    simpa [restartFourPhaseExplicitQuotient,
      restartFourPhaseExplicitQ0, restartFourPhaseExplicitQ1,
      restartFourPhaseExplicitQ2] using hq0
  have hQ1 : AnalyticAt ℝ
      (fun c : RestartFourPhaseCoefficientState ↦
        (restartFourPhaseExplicitQuotient d q c.1
          (incoming c) (partner c)).coeff 1) c0 := by
    simpa [restartFourPhaseExplicitQuotient,
      restartFourPhaseExplicitQ1, restartFourPhaseExplicitQ2] using hq1
  have hCcoord : AnalyticAt ℝ
      (fun c : RestartFourPhaseCoefficientState ↦
        restartFourPhaseExplicitC d q c.1 (incoming c) (partner c)) c0 := by
    rw [show (fun c : RestartFourPhaseCoefficientState ↦
        restartFourPhaseExplicitC d q c.1 (incoming c) (partner c)) =
      fun c ↦ (factorProduct c).coeff 1 -
        ((restartFourDelta d q).coeff 0 *
            (restartFourPhaseExplicitQuotient d q c.1
              (incoming c) (partner c)).coeff 1 +
          (restartFourDelta d q).coeff 1 *
            (restartFourPhaseExplicitQuotient d q c.1
              (incoming c) (partner c)).coeff 0) by
      funext c
      unfold restartFourPhaseExplicitC restartFourPhaseExplicitRemainder
      rw [coeff_sub, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      norm_num [Finset.sum_range_succ, factorProduct]]
    exact (hfactorCoeff 1).sub
      ((analyticAt_const.mul hQ1).add (analyticAt_const.mul hQ0))
  have hcoordinates : AnalyticAt ℝ
      (fun c : RestartFourPhaseCoefficientState ↦
        restartFourPhaseExplicitCoordinates d q c.1
          (incoming c) (partner c)) c0 := by
    apply AnalyticAt.pi
    intro j
    fin_cases j
    · simpa [restartFourPhaseExplicitCoordinates] using hU
    · simpa [restartFourPhaseExplicitCoordinates] using hCcoord
    · simpa [restartFourPhaseExplicitCoordinates] using hH0
    · simpa [restartFourPhaseExplicitCoordinates] using hH1
  change AnalyticAt ℝ
    (fun c : RestartFourPhaseCoefficientState ↦
      (c.1, restartFourPhaseExplicitCoordinates d q c.1
        (incoming c) (partner c))) c0
  exact analyticAt_fst.prod hcoordinates

end

end ProofProject
