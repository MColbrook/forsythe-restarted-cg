module

public import ProofProject.TwoRestartFactorCoordinateMap
public import ProofProject.SpectralAnalyticPolynomialFamilies

@[expose] public section


/-!
# Analyticity of the arbitrary-restart factor coordinates

The proof treats polynomial families coefficientwise. Both monic divisions
are performed over the local ring of analytic functions, so the result is
uniform in the restart length and does not use explicit quotient formulas.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 2000000

private theorem twoRestart_generalMonicPolynomial_coeff_analyticAt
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

/-- The nonlinear phase-coordinate map `(a,A) ↦ (a,U,C,H)` is
analytic at every certified fixed `P` sheet. -/
theorem twoRestartPhaseCoordinateMap_analyticAt_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (a : ℝ)
    (hdetQ :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0) :
    AnalyticAt ℝ (twoRestartPhaseCoordinateMap source q)
      (twoRestartPhaseCoefficientBase source q a) := by
  let c₀ := twoRestartPhaseCoefficientBase source q a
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
    exact twoRestart_generalMonicPolynomial_coeff_analyticAt
      (analyticAt_snd : AnalyticAt ℝ
        (fun c : TwoRestartPhaseCoefficientState r ↦ c.2) c₀)
  have hpartnerLower : AnalyticAt ℝ
      (twoRestartPhasePartnerLowerCoefficients source q) c₀ :=
    twoRestartPhasePartnerLowerCoefficients_analyticAt_base
      source hq a hdetQ
  have hpartnerCoeff :
      SpectralPolynomialCoeffAnalyticAt partner c₀ := by
    have hgeneral :=
      twoRestart_generalMonicPolynomial_coeff_analyticAt hpartnerLower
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
    · change AnalyticAt ℝ (fun c ↦ (quotient c).eval c.1) c₀
      exact hU
    · change AnalyticAt ℝ (fun c ↦ (remainder c).coeff 1) c₀
      exact hremainderCoeff 1
    · change AnalyticAt ℝ
        (fun c ↦ (tail c).coeff (j.1 - 2)) c₀
      exact htailCoeff (j.1 - 2)
  change AnalyticAt ℝ
    (fun c : TwoRestartPhaseCoefficientState r ↦
      (c.1, twoRestartPhaseFactorCoordinates source.restart_ge_two
        Delta c.1 (incoming c) (partner c))) c₀
  exact analyticAt_fst.prod hcoordinates

end

end ProofProject
