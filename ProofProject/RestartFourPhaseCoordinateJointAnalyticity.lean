module

public import ProofProject.RestartFourIntrinsicCoefficientJointAnalyticity
public import ProofProject.FiniteNodalPolynomialAnalyticity

@[expose] public section


/-!
# Joint parameter analyticity of the intrinsic phase map

The source uses a chart depending on the current spectral parameter.  This
module proves joint analyticity of the actual map

`(q,(a,A)) ↦ (q,(a,U,C,H₀,H₁))`

at the specified restart-four point.  It is the input to one parameter-dependent
inverse-function theorem, avoiding a frozen-chart conjugacy off `qStar`.
-/

namespace ProofProject

noncomputable section

open Polynomial

local notation "RestartFourParameterCoefficient" =>
  (ℝ × RestartFourPhaseCoefficientState)

/-- Parameter bundled with the coefficient-to-factor map. -/
def restartFourPhaseCoordinateJointMap
    (d : RestartFourAlgebraicData)
    (qc : RestartFourParameterCoefficient) :
    RestartFourParameterCoefficient :=
  (qc.1, restartFourPhaseCoordinateMap d qc.1 qc.2)

set_option maxHeartbeats 2400000 in
/-- The bundled current-parameter phase map is analytic at the certified
fixed-sheet point. -/
theorem restartFourPhaseCoordinateJointMap_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ (restartFourPhaseCoordinateJointMap d)
      (d.qStar,
        restartFourPhaseCoefficientBase (d.alpha d.qStar)) := by
  let q₀ := d.qStar
  let a₀ := d.alpha q₀
  let c₀ := restartFourPhaseCoefficientBase a₀
  let p : RestartFourParameterCoefficient := (q₀, c₀)
  let incoming : RestartFourParameterCoefficient → ℝ[X] :=
    fun qc ↦ generalMonicPolynomial 4 qc.2.2
  let raw : RestartFourParameterCoefficient → Fin 6 → ℝ :=
    fun qc ↦ restartFourPhasePartnerRawWeight d qc.1 qc.2.1 (incoming qc)
  let partner : RestartFourParameterCoefficient → ℝ[X] :=
    fun qc ↦ generalMonicPolynomial 4
      (generalMonicCoefficients 4 (restartFourCoreRoot d qc.1) (raw qc))
  let factorProduct : RestartFourParameterCoefficient → ℝ[X] :=
    fun qc ↦ restartFourPhaseFactorProduct qc.2.1
      (incoming qc) (partner qc)
  have hq₀ : q₀ ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  have hdata := hd.2.2.2.2.2.1 q₀ hq₀
  have hfactor : restartFourFminus q₀ =
      restartFourH d q₀ * restartFourDelta d q₀ := hdata.2.2.1
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d q₀) :=
    (hdata.1.1.comp hcoreIndex).injective
  have hq : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦ qc.1) p := analyticAt_fst
  have ha : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦ qc.2.1) p := by
    change AnalyticAt ℝ (Prod.fst ∘ Prod.snd) p
    exact analyticAt_fst.comp analyticAt_snd
  have hc (j : Fin 4) : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦ qc.2.2 j) p := by
    let proj : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    change AnalyticAt ℝ (proj ∘ Prod.snd ∘ Prod.snd) p
    exact (proj.analyticAt _).comp (analyticAt_snd.comp analyticAt_snd)
  have hroot (i : Fin 6) : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦
        restartFourCoreRoot d qc.1 i) p := by
    change AnalyticAt ℝ
      ((fun q ↦ restartFourCoreRoot d q i) ∘
        fun qc : RestartFourParameterCoefficient ↦ qc.1) p
    exact (restartFourCoreRoot_analyticAt_of_certificate hd i).comp
      (f := fun qc : RestartFourParameterCoefficient ↦ qc.1) hq
  have hinEval (i : Fin 6) : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦
        (incoming qc).eval (restartFourCoreRoot d qc.1 i)) p := by
    simp only [incoming, generalMonicPolynomial_eval, generalMonicEval,
      lowerPolynomialEval]
    apply ((hroot i).pow 4).add
    apply Finset.univ.analyticAt_fun_sum
    intro j _hj
    exact (hc j).mul ((hroot i).pow (j : ℕ))
  have hdeltaEval (i : Fin 6) : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦
        (restartFourDelta d qc.1).derivative.eval
          (restartFourCoreRoot d qc.1 i)) p := by
    rw [show (fun qc : RestartFourParameterCoefficient ↦
        (restartFourDelta d qc.1).derivative.eval
          (restartFourCoreRoot d qc.1 i)) =
      fun qc ↦ ∏ j ∈ (Finset.univ.erase i),
        (restartFourCoreRoot d qc.1 i -
          restartFourCoreRoot d qc.1 j) by
      funext qc
      simpa only [restartFourDelta, Lagrange.nodal,
        eval_prod, eval_sub, eval_X, eval_C] using
        (Lagrange.eval_nodal_derivative_eval_node_eq
          (R := ℝ) (s := (Finset.univ : Finset (Fin 6)))
          (v := restartFourCoreRoot d qc.1) (Finset.mem_univ i))]
    apply Finset.analyticAt_fun_prod
    intro j _hj
    exact (hroot i).sub (hroot j)
  have hc₀poly : incoming p = restartFourP := by
    simp [incoming, p, c₀]
  have hPeval (i : Fin 6) :
      restartFourP.eval (restartFourCoreRoot d q₀ i) ≠ 0 := by
    intro hzero
    have hprod := restartFour_coreRoot_product_eq_C hfactor i
    rw [hzero, zero_mul] at hprod
    norm_num [restartFourC] at hprod
  have hdeltaNe (i : Fin 6) :
      (restartFourDelta d q₀).derivative.eval
        (restartFourCoreRoot d q₀ i) ≠ 0 :=
    restartFourDelta_derivative_coreRoot_ne_zero hcore i
  have hraw (i : Fin 6) : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦ raw qc i) p := by
    change AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦
        ((restartFourCoreRoot d qc.1 i - qc.2.1) /
          ((incoming qc).eval (restartFourCoreRoot d qc.1 i) *
            (restartFourDelta d qc.1).derivative.eval
              (restartFourCoreRoot d qc.1 i))) *
          (incoming qc).eval (restartFourCoreRoot d qc.1 i) ^ 2) p
    have hden :
        (incoming p).eval (restartFourCoreRoot d p.1 i) *
          (restartFourDelta d p.1).derivative.eval
            (restartFourCoreRoot d p.1 i) ≠ 0 := by
      dsimp only [p]
      rw [hc₀poly]
      exact mul_ne_zero (hPeval i) (hdeltaNe i)
    exact (((hroot i).sub ha).div
      ((hinEval i).mul (hdeltaEval i)) hden).mul ((hinEval i).pow 2)
  have hrawBase : raw p = restartFourWeightQ d q₀ a₀ := by
    dsimp only [raw, p, c₀]
    rw [hc₀poly]
    exact restartFourPhasePartnerRawWeight_P_eq_weightQ hfactor hcore
  have hdetRaw :
      (finiteMomentGram 4 (restartFourCoreRoot d p.1) (raw p)).det ≠ 0 := by
    dsimp only [p]
    rw [hrawBase]
    exact restartFourWeightQ_momentGram_det_ne_zero_of_certificate hd hq₀
  have hpartnerCoefficients : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦
        generalMonicCoefficients 4 (restartFourCoreRoot d qc.1) (raw qc)) p :=
    analyticAt_generalMonicCoefficients_comp 4
      (fun qc : RestartFourParameterCoefficient ↦
        restartFourCoreRoot d qc.1) raw hroot hraw hdetRaw
  have hpartnerCoeffVector (j : Fin 4) : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦
        generalMonicCoefficients 4 (restartFourCoreRoot d qc.1)
          (raw qc) j) p := by
    let proj : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    change AnalyticAt ℝ
      (proj ∘ fun qc : RestartFourParameterCoefficient ↦
        generalMonicCoefficients 4 (restartFourCoreRoot d qc.1) (raw qc)) p
    exact (proj.analyticAt _).comp hpartnerCoefficients
  have hpartnerCoeff (n : ℕ) : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦ (partner qc).coeff n) p := by
    change AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦
        (generalMonicPolynomial 4
          (generalMonicCoefficients 4 (restartFourCoreRoot d qc.1)
            (raw qc))).coeff n) p
    simp only [generalMonicPolynomial, coeff_add, coeff_X_pow,
      finsetSum_coeff, coeff_C_mul]
    apply analyticAt_const.add
    apply Finset.univ.analyticAt_fun_sum
    intro j _hj
    exact (hpartnerCoeffVector j).mul analyticAt_const
  have hincomingCoeff (n : ℕ) : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦ (incoming qc).coeff n) p := by
    simp only [incoming, generalMonicPolynomial, coeff_add, coeff_X_pow,
      finsetSum_coeff, coeff_C_mul]
    apply analyticAt_const.add
    apply Finset.univ.analyticAt_fun_sum
    intro j _hj
    exact (hc j).mul analyticAt_const
  have hrecoveryCoeff (n : ℕ) : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦
        (X - C qc.2.1 : ℝ[X]).coeff n) p := by
    have hCcoeff : AnalyticAt ℝ
        (fun qc : RestartFourParameterCoefficient ↦
          (C qc.2.1 : ℝ[X]).coeff n) p := by
      simp only [coeff_C]
      split_ifs
      · exact ha
      · exact analyticAt_const
    have hX : AnalyticAt ℝ
        (fun _ : RestartFourParameterCoefficient ↦ (X : ℝ[X]).coeff n) p :=
      analyticAt_const
    convert hX.sub hCcoeff using 1
    funext qc
    simp only [coeff_sub, Pi.sub_apply]
  have hfactorCoeff (n : ℕ) : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦
        (factorProduct qc).coeff n) p := by
    unfold factorProduct restartFourPhaseFactorProduct
    simp only [coeff_mul]
    apply Finset.analyticAt_fun_sum
    intro jk _hjk
    apply AnalyticAt.mul
    · apply Finset.analyticAt_fun_sum
      intro uv _huv
      exact (hrecoveryCoeff uv.1).mul (hincomingCoeff uv.2)
    · exact hpartnerCoeff jk.2
  have hdeltaCoeff (n : ℕ) : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦
        (restartFourDelta d qc.1).coeff n) p := by
    change AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦
        (∏ i : Fin 6,
          (X - C (restartFourCoreRoot d qc.1 i) : ℝ[X])).coeff n) p
    exact analyticAt_coeff_prod_X_sub_C hroot n
  have hq2 : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦
        restartFourPhaseExplicitQ2 d qc.1 qc.2.1
          (incoming qc) (partner qc)) p := by
    unfold restartFourPhaseExplicitQ2
    exact (hfactorCoeff 8).sub (hdeltaCoeff 5)
  have hq1 : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦
        restartFourPhaseExplicitQ1 d qc.1 qc.2.1
          (incoming qc) (partner qc)) p := by
    unfold restartFourPhaseExplicitQ1
    exact ((hfactorCoeff 7).sub ((hdeltaCoeff 5).mul hq2)).sub
      (hdeltaCoeff 4)
  have hq0 : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦
        restartFourPhaseExplicitQ0 d qc.1 qc.2.1
          (incoming qc) (partner qc)) p := by
    unfold restartFourPhaseExplicitQ0
    exact (((hfactorCoeff 6).sub ((hdeltaCoeff 5).mul hq1)).sub
      ((hdeltaCoeff 4).mul hq2)).sub (hdeltaCoeff 3)
  have hU : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦
        restartFourPhaseExplicitU d qc.1 qc.2.1
          (incoming qc) (partner qc)) p := by
    unfold restartFourPhaseExplicitU
    exact hq0.add (ha.mul (hq1.add (ha.mul (hq2.add ha))))
  have hH0 : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦
        (restartFourPhaseExplicitH d qc.1 qc.2.1
          (incoming qc) (partner qc)).coeff 0) p := by
    simp only [restartFourPhaseExplicitH]
    simp
    exact hq1.add (ha.mul (hq2.add ha))
  have hH1 : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦
        (restartFourPhaseExplicitH d qc.1 qc.2.1
          (incoming qc) (partner qc)).coeff 1) p := by
    simp only [restartFourPhaseExplicitH]
    simp
    exact hq2.add ha
  have hQ0 : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦
        (restartFourPhaseExplicitQuotient d qc.1 qc.2.1
          (incoming qc) (partner qc)).coeff 0) p := by
    simpa [restartFourPhaseExplicitQuotient,
      restartFourPhaseExplicitQ0, restartFourPhaseExplicitQ1,
      restartFourPhaseExplicitQ2] using hq0
  have hQ1 : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦
        (restartFourPhaseExplicitQuotient d qc.1 qc.2.1
          (incoming qc) (partner qc)).coeff 1) p := by
    simpa [restartFourPhaseExplicitQuotient,
      restartFourPhaseExplicitQ1, restartFourPhaseExplicitQ2] using hq1
  have hCcoord : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦
        restartFourPhaseExplicitC d qc.1 qc.2.1
          (incoming qc) (partner qc)) p := by
    rw [show (fun qc : RestartFourParameterCoefficient ↦
        restartFourPhaseExplicitC d qc.1 qc.2.1
          (incoming qc) (partner qc)) =
      fun qc ↦ (factorProduct qc).coeff 1 -
        ((restartFourDelta d qc.1).coeff 0 *
            (restartFourPhaseExplicitQuotient d qc.1 qc.2.1
              (incoming qc) (partner qc)).coeff 1 +
          (restartFourDelta d qc.1).coeff 1 *
            (restartFourPhaseExplicitQuotient d qc.1 qc.2.1
              (incoming qc) (partner qc)).coeff 0) by
      funext qc
      unfold restartFourPhaseExplicitC restartFourPhaseExplicitRemainder
      rw [coeff_sub, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      norm_num [Finset.sum_range_succ, factorProduct]]
    exact (hfactorCoeff 1).sub
      (((hdeltaCoeff 0).mul hQ1).add ((hdeltaCoeff 1).mul hQ0))
  have hcoordinates : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficient ↦
        restartFourPhaseExplicitCoordinates d qc.1 qc.2.1
          (incoming qc) (partner qc)) p := by
    apply AnalyticAt.pi
    intro j
    fin_cases j
    · simpa [restartFourPhaseExplicitCoordinates] using hU
    · simpa [restartFourPhaseExplicitCoordinates] using hCcoord
    · simpa [restartFourPhaseExplicitCoordinates] using hH0
    · simpa [restartFourPhaseExplicitCoordinates] using hH1
  change AnalyticAt ℝ
    (fun qc : RestartFourParameterCoefficient ↦
      (qc.1, (qc.2.1,
        restartFourPhaseExplicitCoordinates d qc.1 qc.2.1
          (incoming qc) (partner qc)))) p
  exact hq.prod (ha.prod hcoordinates)

end

end ProofProject
