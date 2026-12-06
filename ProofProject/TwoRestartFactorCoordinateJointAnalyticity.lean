module

public import ProofProject.TwoRestartFactorCoordinateAnalyticity
public import ProofProject.TwoRestartCoefficientChartJointAnalyticity
public import ProofProject.FiniteNodalPolynomialAnalyticity

@[expose] public section


/-!
# Joint parameter analyticity of the arbitrary-restart factor chart

This is the parameter-dependent version of the nonlinear map
`(a,A) ↦ (a,U,C,H)`. Polynomial division is performed coefficientwise in
the local analytic-function ring, uniformly in the restart length.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 3000000

/-- Bundle the current spectral parameter with the phase factor
coordinate map. -/
def twoRestartPhaseCoordinateJointMap
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (qc : TwoRestartParameterCoefficientState r) :
    TwoRestartParameterCoefficientState r :=
  (qc.1, twoRestartPhaseCoordinateMap source qc.1 qc.2)

private theorem generalMonicPolynomial_joint_coeff_analyticAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {b : E → Fin r → ℝ} {x : E}
    (hb : AnalyticAt ℝ b x) :
    SpectralPolynomialCoeffAnalyticAt
      (fun y ↦ generalMonicPolynomial r (b y)) x := by
  intro n
  have hbcoord (j : Fin r) : AnalyticAt ℝ (fun y ↦ b y j) x := by
    let proj : (Fin r → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    change AnalyticAt ℝ (proj ∘ b) x
    exact (proj.analyticAt (b x)).comp hb
  simp only [generalMonicPolynomial, coeff_add, coeff_X_pow,
    finsetSum_coeff, coeff_C_mul]
  apply analyticAt_const.add
  apply Finset.univ.analyticAt_fun_sum
  intro j _
  exact (hbcoord j).mul analyticAt_const

/-- The bundled current-parameter phase factor map is analytic at the
retained positive `P` sheet. -/
theorem twoRestartPhaseCoordinateJointMap_analyticAt_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    AnalyticAt ℝ (twoRestartPhaseCoordinateJointMap source)
      (source.parameter,
        twoRestartPhaseCoefficientBase source source.parameter
          (source.germ.recovery source.parameter)) := by
  let q₀ := source.parameter
  let a₀ := source.germ.recovery q₀
  let c₀ := twoRestartPhaseCoefficientBase source q₀ a₀
  let p : TwoRestartParameterCoefficientState r := (q₀, c₀)
  let incoming : TwoRestartParameterCoefficientState r → ℝ[X] :=
    fun qc ↦ twoRestartPhaseIncomingPolynomial qc.2
  let raw : TwoRestartParameterCoefficientState r → Fin (r + 2) → ℝ :=
    fun qc ↦ twoRestartPhasePartnerRawWeight source qc.1 qc.2.1
      (incoming qc)
  let partnerLower : TwoRestartParameterCoefficientState r → Fin r → ℝ :=
    fun qc ↦ generalMonicCoefficients r (source.germ.coreRoot qc.1) (raw qc)
  let partner : TwoRestartParameterCoefficientState r → ℝ[X] :=
    fun qc ↦ twoRestartPhaseCoefficientPartner source qc.1 qc.2
  let Delta : TwoRestartParameterCoefficientState r → ℝ[X] :=
    fun qc ↦ scalarHopfDelta source.germ.coreRoot qc.1
  let factorProduct : TwoRestartParameterCoefficientState r → ℝ[X] :=
    fun qc ↦ twoRestartPhaseFactorProduct qc.2.1
      (incoming qc) (partner qc)
  let quotient : TwoRestartParameterCoefficientState r → ℝ[X] :=
    fun qc ↦ factorProduct qc /ₘ Delta qc
  let remainder : TwoRestartParameterCoefficientState r → ℝ[X] :=
    fun qc ↦ factorProduct qc %ₘ Delta qc
  let recovery : TwoRestartParameterCoefficientState r → ℝ[X] :=
    fun qc ↦ X - C qc.2.1
  let tail : TwoRestartParameterCoefficientState r → ℝ[X] :=
    fun qc ↦ quotient qc /ₘ recovery qc
  have hq : AnalyticAt ℝ
      (fun qc : TwoRestartParameterCoefficientState r ↦ qc.1) p :=
    analyticAt_fst
  have ha : AnalyticAt ℝ
      (fun qc : TwoRestartParameterCoefficientState r ↦ qc.2.1) p := by
    change AnalyticAt ℝ (Prod.fst ∘ Prod.snd) p
    exact analyticAt_fst.comp analyticAt_snd
  have hc : AnalyticAt ℝ
      (fun qc : TwoRestartParameterCoefficientState r ↦ qc.2.2) p :=
    analyticAt_snd.comp analyticAt_snd
  have hcCoord (j : Fin r) : AnalyticAt ℝ
      (fun qc : TwoRestartParameterCoefficientState r ↦ qc.2.2 j) p := by
    let proj : (Fin r → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    change AnalyticAt ℝ (proj ∘ Prod.snd ∘ Prod.snd) p
    exact (proj.analyticAt _).comp hc
  have hroot (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qc : TwoRestartParameterCoefficientState r ↦
        source.germ.coreRoot qc.1 i) p := by
    change AnalyticAt ℝ ((fun q ↦ source.germ.coreRoot q i) ∘ Prod.fst) p
    exact (source.coreRoot_analyticAt i).comp
      (f := fun qc : TwoRestartParameterCoefficientState r ↦ qc.1) hq
  have hinEval (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qc : TwoRestartParameterCoefficientState r ↦
        (incoming qc).eval (source.germ.coreRoot qc.1 i)) p := by
    simp only [incoming, twoRestartPhaseIncomingPolynomial,
      generalMonicPolynomial_eval, generalMonicEval, lowerPolynomialEval]
    exact ((hroot i).pow r).add
      (Finset.univ.analyticAt_fun_sum fun j _ ↦
        (hcCoord j).mul ((hroot i).pow (j : ℕ)))
  have hdeltaEval (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qc : TwoRestartParameterCoefficientState r ↦
        (Delta qc).derivative.eval (source.germ.coreRoot qc.1 i)) p := by
    rw [show (fun qc : TwoRestartParameterCoefficientState r ↦
        (Delta qc).derivative.eval (source.germ.coreRoot qc.1 i)) =
      fun qc ↦ ∏ j ∈ (Finset.univ.erase i),
        (source.germ.coreRoot qc.1 i - source.germ.coreRoot qc.1 j) by
      funext qc
      simpa only [Delta, scalarHopfDelta, Lagrange.nodal,
        eval_prod, eval_sub, eval_X, eval_C] using
        (Lagrange.eval_nodal_derivative_eval_node_eq
          (R := ℝ) (s := (Finset.univ : Finset (Fin (r + 2))))
          (v := source.germ.coreRoot qc.1) (Finset.mem_univ i))]
    apply Finset.analyticAt_fun_prod
    intro j _
    exact (hroot i).sub (hroot j)
  have hc₀poly : incoming p = source.P q₀ := by
    dsimp only [incoming, p, c₀, q₀]
    exact twoRestartPhaseCoefficientBase_incoming source
      source.parameter_mem a₀
  have hraw (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qc : TwoRestartParameterCoefficientState r ↦ raw qc i) p := by
    have hden :
        (incoming p).eval (source.germ.coreRoot p.1 i) *
          (Delta p).derivative.eval (source.germ.coreRoot p.1 i) ≠ 0 := by
      dsimp only [p, Delta]
      rw [hc₀poly]
      exact mul_ne_zero
        (source.core_P_eval_ne_zero source.parameter_mem i)
        (source.core_delta_derivative_ne_zero source.parameter_mem i)
    change AnalyticAt ℝ
      (fun qc : TwoRestartParameterCoefficientState r ↦
        ((source.germ.coreRoot qc.1 i - qc.2.1) /
            ((incoming qc).eval (source.germ.coreRoot qc.1 i) *
              (Delta qc).derivative.eval (source.germ.coreRoot qc.1 i))) *
          (incoming qc).eval (source.germ.coreRoot qc.1 i) ^ 2) p
    exact (((hroot i).sub ha).div
      ((hinEval i).mul (hdeltaEval i)) hden).mul ((hinEval i).pow 2)
  have hrawBase : raw p =
      scalarHopfPhaseWeightQ source.P source.germ.coreRoot q₀ a₀ := by
    dsimp only [raw, p, c₀]
    rw [hc₀poly]
    exact twoRestartPhasePartnerRawWeight_P_eq_phaseQ source
      source.parameter_mem a₀
  have hdetRaw :
      (finiteMomentGram r (source.germ.coreRoot p.1) (raw p)).det ≠ 0 := by
    dsimp only [p]
    rw [hrawBase]
    apply finiteMomentGram_det_ne_zero_of_positive_subsystem
      (source.germ.coreRoot source.parameter)
      (scalarHopfPhaseWeightQ source.P source.germ.coreRoot
        source.parameter (source.germ.recovery source.parameter))
      (Fin.castAdd 2)
    · exact (source.coreRoot_injective_on source.parameter
        source.parameter_mem).comp (Fin.castAdd_injective r 2)
    · exact fun i ↦ (source.phaseQ_pos i).le
    · exact fun j ↦ source.phaseQ_pos _
  have hpartnerLower : AnalyticAt ℝ partnerLower p := by
    exact analyticAt_generalMonicCoefficients_comp r
      (fun qc : TwoRestartParameterCoefficientState r ↦
        source.germ.coreRoot qc.1) raw hroot hraw hdetRaw
  have hincomingCoeff :
      SpectralPolynomialCoeffAnalyticAt incoming p := by
    dsimp only [incoming, twoRestartPhaseIncomingPolynomial]
    exact generalMonicPolynomial_joint_coeff_analyticAt hc
  have hpartnerCoeff :
      SpectralPolynomialCoeffAnalyticAt partner p := by
    have hgeneral := generalMonicPolynomial_joint_coeff_analyticAt hpartnerLower
    intro n
    simpa [partner, partnerLower, raw, incoming,
      twoRestartPhaseCoefficientPartner,
      twoRestartPhaseIncomingPolynomial,
      twoRestartPhasePartnerLowerCoefficients,
      twoRestartPhasePartnerPolynomial_eq_generalMonicPolynomial]
      using hgeneral n
  have hrecoveryCoeff :
      SpectralPolynomialCoeffAnalyticAt recovery p := by
    intro n
    have hC : AnalyticAt ℝ
        (fun qc : TwoRestartParameterCoefficientState r ↦
          (C qc.2.1 : ℝ[X]).coeff n) p := by
      simp only [coeff_C]
      split_ifs
      · exact ha
      · exact analyticAt_const
    change AnalyticAt ℝ
      (fun qc : TwoRestartParameterCoefficientState r ↦
        (X - C qc.2.1 : ℝ[X]).coeff n) p
    have hX : AnalyticAt ℝ
        (fun _ : TwoRestartParameterCoefficientState r ↦ (X : ℝ[X]).coeff n) p :=
      analyticAt_const
    apply (hX.sub hC).congr
    filter_upwards [] with qc
    simp only [coeff_sub, Pi.sub_apply]
  have hfactorCoeff :
      SpectralPolynomialCoeffAnalyticAt factorProduct p := by
    have h := (hrecoveryCoeff.mul hincomingCoeff).mul hpartnerCoeff
    simpa [factorProduct, recovery, twoRestartPhaseFactorProduct]
      using h
  have hDeltaCoeff :
      SpectralPolynomialCoeffAnalyticAt Delta p := by
    intro n
    change AnalyticAt ℝ
      (fun qc : TwoRestartParameterCoefficientState r ↦
        (∏ i : Fin (r + 2),
          (X - C (source.germ.coreRoot qc.1 i) : ℝ[X])).coeff n) p
    exact analyticAt_coeff_prod_X_sub_C hroot n
  have hfactorMonic (qc : TwoRestartParameterCoefficientState r) :
      IsMonicOfDegree (factorProduct qc) ((1 + r) + r) := by
    dsimp only [factorProduct, twoRestartPhaseFactorProduct,
      incoming, twoRestartPhaseIncomingPolynomial, partner,
      twoRestartPhaseCoefficientPartner]
    exact ((isMonicOfDegree_X_sub_one qc.2.1).mul
      (generalMonicPolynomial_isMonicOfDegree
        (lt_of_lt_of_le (by norm_num) source.restart_ge_four) qc.2.2)).mul
      (twoRestartPhasePartnerPolynomial_isMonicOfDegree
        source qc.1 qc.2.1 (generalMonicPolynomial r qc.2.2))
  have hfactorDegree : ∀ᶠ qc in nhds p,
      (factorProduct qc).natDegree < ((1 + r) + r) + 1 :=
    Filter.Eventually.of_forall fun qc ↦ by
      rw [(hfactorMonic qc).natDegree_eq]
      omega
  have hparameter : ∀ᶠ qc in nhds p, qc.1 ∈ source.parameterDomain :=
    hq.continuousAt.eventually source.parameterDomain_mem_nhds
  have hDeltaMonic : ∀ᶠ qc in nhds p,
      IsMonicOfDegree (Delta qc) (r + 2) := by
    filter_upwards [hparameter] with qc hqc
    dsimp only [Delta]
    rw [← twoRestartScalarFactorAt_delta source hqc]
    exact (twoRestartScalarFactorAt source qc.1 hqc).delta_isMonicOfDegree
      source.restart_ge_two
  have hquotientCoeff :
      SpectralPolynomialCoeffAnalyticAt quotient p := by
    dsimp only [quotient]
    exact hfactorCoeff.divByMonic hDeltaCoeff hfactorDegree hDeltaMonic
  have hquotientDegree : ∀ᶠ qc in nhds p,
      (quotient qc).natDegree < ((1 + r) + r) + 1 := by
    filter_upwards [hDeltaMonic] with qc hmonic
    dsimp only [quotient]
    rw [natDegree_divByMonic _ hmonic.monic]
    exact (Nat.sub_le _ _).trans_lt (by
      rw [(hfactorMonic qc).natDegree_eq]
      omega)
  have hremainderCoeff :
      SpectralPolynomialCoeffAnalyticAt remainder p := by
    dsimp only [remainder]
    exact hfactorCoeff.modByMonic hDeltaCoeff hfactorDegree hDeltaMonic
  have hrecoveryMonic : ∀ᶠ qc in nhds p,
      IsMonicOfDegree (recovery qc) 1 :=
    Filter.Eventually.of_forall fun qc ↦ by
      dsimp only [recovery]
      exact isMonicOfDegree_X_sub_one qc.2.1
  have htailCoeff :
      SpectralPolynomialCoeffAnalyticAt tail p := by
    dsimp only [tail]
    exact hquotientCoeff.divByMonic hrecoveryCoeff
      hquotientDegree hrecoveryMonic
  have hU : AnalyticAt ℝ
      (fun qc ↦ (quotient qc).eval qc.2.1) p :=
    hquotientCoeff.eval hquotientDegree ha
  have hcoordinates : AnalyticAt ℝ
      (fun qc : TwoRestartParameterCoefficientState r ↦
        twoRestartPhaseFactorCoordinates source.restart_ge_two
          (Delta qc) qc.2.1 (incoming qc) (partner qc)) p := by
    apply AnalyticAt.pi
    intro j
    simp only [twoRestartPhaseFactorCoordinates]
    split_ifs with hzero hone
    · change AnalyticAt ℝ (fun qc ↦ (quotient qc).eval qc.2.1) p
      exact hU
    · change AnalyticAt ℝ (fun qc ↦ (remainder qc).coeff 1) p
      exact hremainderCoeff 1
    · change AnalyticAt ℝ (fun qc ↦ (tail qc).coeff (j.1 - 2)) p
      exact htailCoeff (j.1 - 2)
  change AnalyticAt ℝ
    (fun qc : TwoRestartParameterCoefficientState r ↦
      (qc.1, (qc.2.1,
        twoRestartPhaseFactorCoordinates source.restart_ge_two
          (Delta qc) qc.2.1 (incoming qc) (partner qc)))) p
  exact hq.prod (ha.prod hcoordinates)

end

end ProofProject
