module

public import ProofProject.TwoRestartFactorCoordinateAnalyticity

@[expose] public section


/-!
# Analyticity on an arbitrary regular phase sheet

The inverse-function chart is centred at the retained `P,Q` sheet, but the
mixed weighted Taylor column differentiates the pure-normal column while
the zero-normal factor coordinates move. This module gives the local
analyticity and reconstruction facts at such an arbitrary regular phase.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

private theorem generalMonicPolynomial_coeff_analyticAt'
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

/-- The canonical partner raw weight is analytic at every phase whose
incoming monic polynomial is nonzero on the core nodes. -/
theorem twoRestartPhasePartnerRawWeight_analyticAt_of_eval_ne
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    (c₀ : TwoRestartPhaseCoefficientState r)
    (hAeval : ∀ i : Fin (r + 2),
      (generalMonicPolynomial r c₀.2).eval
        (source.germ.coreRoot q i) ≠ 0) :
    AnalyticAt ℝ
      (fun c : TwoRestartPhaseCoefficientState r ↦
        twoRestartPhasePartnerRawWeight source q c.1
          (generalMonicPolynomial r c.2)) c₀ := by
  let incoming : TwoRestartPhaseCoefficientState r → ℝ[X] :=
    fun c ↦ generalMonicPolynomial r c.2
  have hinEval (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun c : TwoRestartPhaseCoefficientState r ↦
        (incoming c).eval (source.germ.coreRoot q i)) c₀ := by
    simp only [incoming, generalMonicPolynomial_eval, generalMonicEval,
      lowerPolynomialEval]
    apply analyticAt_const.add
    apply Finset.univ.analyticAt_fun_sum
    intro j _
    let proj : (Fin r → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    have hcoord : AnalyticAt ℝ
        (fun c : TwoRestartPhaseCoefficientState r ↦ c.2 j) c₀ := by
      change AnalyticAt ℝ (proj ∘ fun c ↦ c.2) c₀
      exact (proj.analyticAt c₀.2).comp analyticAt_snd
    exact hcoord.mul analyticAt_const
  apply AnalyticAt.pi
  intro i
  have hden :
      (incoming c₀).eval (source.germ.coreRoot q i) *
        (scalarHopfDelta source.germ.coreRoot q).derivative.eval
          (source.germ.coreRoot q i) ≠ 0 :=
    mul_ne_zero (by simpa only [incoming] using hAeval i)
      (source.core_delta_derivative_ne_zero hq i)
  change AnalyticAt ℝ
    (fun c : TwoRestartPhaseCoefficientState r ↦
      ((source.germ.coreRoot q i - c.1) /
          ((incoming c).eval (source.germ.coreRoot q i) *
            (scalarHopfDelta source.germ.coreRoot q).derivative.eval
              (source.germ.coreRoot q i))) *
        (incoming c).eval (source.germ.coreRoot q i) ^ 2) c₀
  exact ((analyticAt_const.sub analyticAt_fst).div
    ((hinEval i).mul analyticAt_const) hden).mul ((hinEval i).pow 2)

/-- The partner lower coefficients are analytic at every regular phase. -/
theorem twoRestartPhasePartnerLowerCoefficients_analyticAt_of_regular
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    (c₀ : TwoRestartPhaseCoefficientState r)
    (hAeval : ∀ i : Fin (r + 2),
      (generalMonicPolynomial r c₀.2).eval
        (source.germ.coreRoot q i) ≠ 0)
    (hdet :
      (finiteMomentGram r (source.germ.coreRoot q)
        (twoRestartPhasePartnerRawWeight source q c₀.1
          (generalMonicPolynomial r c₀.2))).det ≠ 0) :
    AnalyticAt ℝ (twoRestartPhasePartnerLowerCoefficients source q)
      c₀ := by
  let incoming : TwoRestartPhaseCoefficientState r → ℝ[X] :=
    fun c ↦ generalMonicPolynomial r c.2
  let raw : TwoRestartPhaseCoefficientState r → Fin (r + 2) → ℝ :=
    fun c ↦ twoRestartPhasePartnerRawWeight source q c.1 (incoming c)
  have hinEval (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun c : TwoRestartPhaseCoefficientState r ↦
        (incoming c).eval (source.germ.coreRoot q i)) c₀ := by
    simp only [incoming, generalMonicPolynomial_eval, generalMonicEval,
      lowerPolynomialEval]
    apply analyticAt_const.add
    apply Finset.univ.analyticAt_fun_sum
    intro j _
    let proj : (Fin r → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    have hcoord : AnalyticAt ℝ
        (fun c : TwoRestartPhaseCoefficientState r ↦ c.2 j) c₀ := by
      change AnalyticAt ℝ (proj ∘ fun c ↦ c.2) c₀
      exact (proj.analyticAt c₀.2).comp analyticAt_snd
    exact hcoord.mul analyticAt_const
  have hraw (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun c : TwoRestartPhaseCoefficientState r ↦ raw c i) c₀ := by
    have hden :
        (incoming c₀).eval (source.germ.coreRoot q i) *
          (scalarHopfDelta source.germ.coreRoot q).derivative.eval
            (source.germ.coreRoot q i) ≠ 0 :=
      mul_ne_zero (by simpa only [incoming] using hAeval i)
        (source.core_delta_derivative_ne_zero hq i)
    change AnalyticAt ℝ
      (fun c : TwoRestartPhaseCoefficientState r ↦
        ((source.germ.coreRoot q i - c.1) /
            ((incoming c).eval (source.germ.coreRoot q i) *
              (scalarHopfDelta source.germ.coreRoot q).derivative.eval
                (source.germ.coreRoot q i))) *
          (incoming c).eval (source.germ.coreRoot q i) ^ 2) c₀
    exact ((analyticAt_const.sub analyticAt_fst).div
      ((hinEval i).mul analyticAt_const) hden).mul ((hinEval i).pow 2)
  change AnalyticAt ℝ
    (fun c : TwoRestartPhaseCoefficientState r ↦
      generalMonicCoefficients r (source.germ.coreRoot q) (raw c)) c₀
  exact analyticAt_generalMonicCoefficients_comp r
    (fun _ : TwoRestartPhaseCoefficientState r ↦
      source.germ.coreRoot q) raw (fun _ ↦ analyticAt_const) hraw hdet

/-- The nonlinear coefficient-to-factor map is analytic at every regular
phase, not only at the retained `P,Q` base. -/
theorem twoRestartPhaseCoordinateMap_analyticAt_of_regular
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    (c₀ : TwoRestartPhaseCoefficientState r)
    (hAeval : ∀ i : Fin (r + 2),
      (generalMonicPolynomial r c₀.2).eval
        (source.germ.coreRoot q i) ≠ 0)
    (hdet :
      (finiteMomentGram r (source.germ.coreRoot q)
        (twoRestartPhasePartnerRawWeight source q c₀.1
          (generalMonicPolynomial r c₀.2))).det ≠ 0) :
    AnalyticAt ℝ (twoRestartPhaseCoordinateMap source q) c₀ := by
  let Delta := scalarHopfDelta source.germ.coreRoot q
  let incoming : TwoRestartPhaseCoefficientState r → ℝ[X] :=
    twoRestartPhaseIncomingPolynomial
  let partner : TwoRestartPhaseCoefficientState r → ℝ[X] :=
    twoRestartPhaseCoefficientPartner source q
  let factorProduct : TwoRestartPhaseCoefficientState r → ℝ[X] :=
    fun c ↦ twoRestartPhaseFactorProduct c.1 (incoming c) (partner c)
  let quotient : TwoRestartPhaseCoefficientState r → ℝ[X] :=
    fun c ↦ factorProduct c /ₘ Delta
  let remainder : TwoRestartPhaseCoefficientState r → ℝ[X] :=
    fun c ↦ factorProduct c %ₘ Delta
  let recovery : TwoRestartPhaseCoefficientState r → ℝ[X] :=
    fun c ↦ X - C c.1
  let tail : TwoRestartPhaseCoefficientState r → ℝ[X] :=
    fun c ↦ quotient c /ₘ recovery c
  have hDelta : IsMonicOfDegree Delta (r + 2) := by
    dsimp only [Delta]
    rw [← twoRestartScalarFactorAt_delta source hq]
    exact (twoRestartScalarFactorAt source q hq).delta_isMonicOfDegree
      source.restart_ge_two
  have hincomingCoeff :
      SpectralPolynomialCoeffAnalyticAt incoming c₀ := by
    dsimp only [incoming, twoRestartPhaseIncomingPolynomial]
    exact generalMonicPolynomial_coeff_analyticAt'
      (analyticAt_snd : AnalyticAt ℝ
        (fun c : TwoRestartPhaseCoefficientState r ↦ c.2) c₀)
  have hpartnerLower : AnalyticAt ℝ
      (twoRestartPhasePartnerLowerCoefficients source q) c₀ :=
    twoRestartPhasePartnerLowerCoefficients_analyticAt_of_regular
      source hq c₀ hAeval hdet
  have hpartnerCoeff :
      SpectralPolynomialCoeffAnalyticAt partner c₀ := by
    have hgeneral := generalMonicPolynomial_coeff_analyticAt' hpartnerLower
    intro n
    simpa [partner, twoRestartPhaseCoefficientPartner,
      twoRestartPhaseIncomingPolynomial,
      twoRestartPhasePartnerPolynomial_eq_generalMonicPolynomial]
      using hgeneral n
  have hrecoveryCoeff :
      SpectralPolynomialCoeffAnalyticAt recovery c₀ := by
    intro n
    have ha : AnalyticAt ℝ
        (fun c : TwoRestartPhaseCoefficientState r ↦ c.1) c₀ :=
      analyticAt_fst
    have hC : AnalyticAt ℝ
        (fun c : TwoRestartPhaseCoefficientState r ↦
          (C c.1 : ℝ[X]).coeff n) c₀ := by
      simp only [coeff_C]
      split_ifs
      · exact ha
      · exact analyticAt_const
    change AnalyticAt ℝ
      (fun c : TwoRestartPhaseCoefficientState r ↦
        (X - C c.1 : ℝ[X]).coeff n) c₀
    have hX : AnalyticAt ℝ
        (fun _ : TwoRestartPhaseCoefficientState r ↦ (X : ℝ[X]).coeff n) c₀ :=
      analyticAt_const
    apply (hX.sub hC).congr
    filter_upwards [] with c
    simp only [coeff_sub, Pi.sub_apply]
  have hfactorCoeff :
      SpectralPolynomialCoeffAnalyticAt factorProduct c₀ := by
    have h := (hrecoveryCoeff.mul hincomingCoeff).mul hpartnerCoeff
    simpa [factorProduct, recovery, twoRestartPhaseFactorProduct]
      using h
  have hfactorMonic (c : TwoRestartPhaseCoefficientState r) :
      IsMonicOfDegree (factorProduct c) ((1 + r) + r) := by
    dsimp only [factorProduct, twoRestartPhaseFactorProduct,
      incoming, twoRestartPhaseIncomingPolynomial, partner,
      twoRestartPhaseCoefficientPartner]
    exact ((isMonicOfDegree_X_sub_one c.1).mul
      (generalMonicPolynomial_isMonicOfDegree
        (lt_of_lt_of_le (by norm_num) source.restart_ge_four) c.2)).mul
      (twoRestartPhasePartnerPolynomial_isMonicOfDegree
        source q c.1 (generalMonicPolynomial r c.2))
  have hfactorDegree : ∀ᶠ c in nhds c₀,
      (factorProduct c).natDegree < ((1 + r) + r) + 1 :=
    Filter.Eventually.of_forall fun c ↦ by
      rw [(hfactorMonic c).natDegree_eq]
      omega
  have hDeltaCoeff : SpectralPolynomialCoeffAnalyticAt
      (fun _ : TwoRestartPhaseCoefficientState r ↦ Delta) c₀ := by
    intro n
    exact analyticAt_const
  have hDeltaMonic : ∀ᶠ _c in nhds c₀,
      IsMonicOfDegree Delta (r + 2) :=
    Filter.Eventually.of_forall fun _ ↦ hDelta
  have hquotientCoeff :
      SpectralPolynomialCoeffAnalyticAt quotient c₀ := by
    dsimp only [quotient]
    exact hfactorCoeff.divByMonic hDeltaCoeff hfactorDegree hDeltaMonic
  have hquotientDegree : ∀ᶠ c in nhds c₀,
      (quotient c).natDegree < ((1 + r) + r) + 1 :=
    Filter.Eventually.of_forall fun c ↦ by
      dsimp only [quotient]
      rw [natDegree_divByMonic _ hDelta.monic]
      exact (Nat.sub_le _ _).trans_lt (by
        rw [(hfactorMonic c).natDegree_eq]
        omega)
  have hremainderCoeff :
      SpectralPolynomialCoeffAnalyticAt remainder c₀ := by
    dsimp only [remainder]
    exact hfactorCoeff.modByMonic hDeltaCoeff hfactorDegree hDeltaMonic
  have hrecoveryMonic : ∀ᶠ c in nhds c₀,
      IsMonicOfDegree (recovery c) 1 :=
    Filter.Eventually.of_forall fun c ↦ by
      dsimp only [recovery]
      exact isMonicOfDegree_X_sub_one c.1
  have htailCoeff : SpectralPolynomialCoeffAnalyticAt tail c₀ := by
    dsimp only [tail]
    exact hquotientCoeff.divByMonic hrecoveryCoeff
      hquotientDegree hrecoveryMonic
  have hU : AnalyticAt ℝ (fun c ↦ (quotient c).eval c.1) c₀ :=
    hquotientCoeff.eval hquotientDegree analyticAt_fst
  have hcoordinates : AnalyticAt ℝ
      (fun c : TwoRestartPhaseCoefficientState r ↦
        twoRestartPhaseFactorCoordinates source.restart_ge_two
          Delta c.1 (incoming c) (partner c)) c₀ := by
    apply AnalyticAt.pi
    intro j
    simp only [twoRestartPhaseFactorCoordinates]
    split_ifs with hzero hone
    · exact hU
    · exact hremainderCoeff 1
    · exact htailCoeff (j.1 - 2)
  change AnalyticAt ℝ
    (fun c : TwoRestartPhaseCoefficientState r ↦
      (c.1, twoRestartPhaseFactorCoordinates source.restart_ge_two
        Delta c.1 (incoming c) (partner c))) c₀
  exact analyticAt_fst.prod hcoordinates

/-- Near every regular phase, the exact factor coordinates reconstruct the
incoming-times-partner product. -/
theorem eventually_twoRestartPhaseFactorCoordinateReconstruction_coordinateMap_of_regular
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    (c₀ : TwoRestartPhaseCoefficientState r)
    (hAeval : ∀ i : Fin (r + 2),
      (generalMonicPolynomial r c₀.2).eval
        (source.germ.coreRoot q i) ≠ 0)
    (hdet :
      (finiteMomentGram r (source.germ.coreRoot q)
        (twoRestartPhasePartnerRawWeight source q c₀.1
          (generalMonicPolynomial r c₀.2))).det ≠ 0) :
    ∀ᶠ c in nhds c₀,
      twoRestartPhaseFactorCoordinateReconstruction
          source.restart_ge_two (scalarHopfDelta source.germ.coreRoot q)
          (twoRestartPhaseCoordinateMap source q c) =
        twoRestartPhaseFactorProduct c.1
          (generalMonicPolynomial r c.2)
          (twoRestartPhasePartnerPolynomial source q c.1
            (generalMonicPolynomial r c.2)) := by
  have eincoming : ∀ᶠ c in nhds c₀, ∀ i : Fin (r + 2),
      (generalMonicPolynomial r c.2).eval
        (source.germ.coreRoot q i) ≠ 0 := by
    rw [eventually_all]
    intro i
    have ha : AnalyticAt ℝ
        (fun c : TwoRestartPhaseCoefficientState r ↦
          (generalMonicPolynomial r c.2).eval
            (source.germ.coreRoot q i)) c₀ := by
      simp only [generalMonicPolynomial_eval, generalMonicEval,
        lowerPolynomialEval]
      apply analyticAt_const.add
      apply Finset.univ.analyticAt_fun_sum
      intro j _
      let proj : (Fin r → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) j
      have hc : AnalyticAt ℝ
          (fun c : TwoRestartPhaseCoefficientState r ↦ c.2 j) c₀ := by
        change AnalyticAt ℝ (proj ∘ fun c ↦ c.2) c₀
        exact (proj.analyticAt c₀.2).comp analyticAt_snd
      exact hc.mul analyticAt_const
    exact ha.continuousAt.eventually_ne (hAeval i)
  have epartner : ∀ᶠ c in nhds c₀,
      (finiteMomentGram r (source.germ.coreRoot q)
        (twoRestartPhasePartnerRawWeight source q c.1
          (generalMonicPolynomial r c.2))).det ≠ 0 := by
    let raw := fun c : TwoRestartPhaseCoefficientState r ↦
      twoRestartPhasePartnerRawWeight source q c.1
        (generalMonicPolynomial r c.2)
    have hraw : AnalyticAt ℝ raw c₀ := by
      simpa only [raw] using
        twoRestartPhasePartnerRawWeight_analyticAt_of_eval_ne
          source hq c₀ hAeval
    have hcoord (i : Fin (r + 2)) : AnalyticAt ℝ
        (fun c ↦ raw c i) c₀ := by
      let proj : (Fin (r + 2) → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) i
      exact (proj.analyticAt _).comp hraw
    have hdetAnalytic : AnalyticAt ℝ
        (fun c ↦ (finiteMomentGram r (source.germ.coreRoot q)
          (raw c)).det) c₀ :=
      analyticAt_finiteMomentGram_comp_det r
        (fun _ ↦ source.germ.coreRoot q) raw
        (fun _ ↦ analyticAt_const) hcoord
    exact hdetAnalytic.continuousAt.eventually_ne (by
      simpa only [raw] using hdet)
  filter_upwards [eincoming, epartner] with c hc hdetc
  let A := generalMonicPolynomial r c.2
  let B := twoRestartPhasePartnerPolynomial source q c.1 A
  have hrem := twoRestartPhasePartner_remainder_natDegree_le_one
    hq (by simpa only [A] using hc) (by simpa only [A] using hdetc)
  exact twoRestartPhaseFactorCoordinateReconstruction_exact_of_monicDegrees
    source.restart_ge_four
    (by
      rw [← twoRestartScalarFactorAt_delta source hq]
      exact (twoRestartScalarFactorAt source q hq).delta_isMonicOfDegree
        source.restart_ge_two)
    (generalMonicPolynomial_isMonicOfDegree
      (lt_of_lt_of_le (by norm_num) source.restart_ge_four) c.2)
    (twoRestartPhasePartnerPolynomial_isMonicOfDegree
      source q c.1 A) c.1 hrem

end

end ProofProject
