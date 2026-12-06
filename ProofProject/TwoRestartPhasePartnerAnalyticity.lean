module

public import ProofProject.TwoRestartNonlinearFactorChart

@[expose] public section


/-!
# Analyticity of the arbitrary-restart phase partner

This module gives the fixed-parameter analytic coefficient map for the
squared-phase partner. It is the degree-uniform analogue of the
restart-four phase-partner chart used by the factor coordinates.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- The lower coefficients of the canonical squared-phase partner. -/
def twoRestartPhasePartnerLowerCoefficients
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (c : TwoRestartPhaseCoefficientState r) : Fin r → ℝ :=
  generalMonicCoefficients r (source.germ.coreRoot q)
    (twoRestartPhasePartnerRawWeight source q c.1
      (generalMonicPolynomial r c.2))

/-- The actual canonical phase partner is obtained by adjoining the monic
top coefficient to `twoRestartPhasePartnerLowerCoefficients`. -/
theorem twoRestartPhasePartnerPolynomial_eq_generalMonicPolynomial
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (c : TwoRestartPhaseCoefficientState r) :
    twoRestartPhasePartnerPolynomial source q c.1
        (generalMonicPolynomial r c.2) =
      generalMonicPolynomial r
        (twoRestartPhasePartnerLowerCoefficients source q c) := by
  rfl

/-- The unnormalised squared-phase weight is analytic at every certified
fixed `P` sheet. -/
theorem twoRestartPhasePartnerRawWeight_analyticAt_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (a : ℝ) :
    AnalyticAt ℝ
      (fun c : TwoRestartPhaseCoefficientState r ↦
        twoRestartPhasePartnerRawWeight source q c.1
          (generalMonicPolynomial r c.2))
      (twoRestartPhaseCoefficientBase source q a) := by
  let c₀ := twoRestartPhaseCoefficientBase source q a
  let incoming : TwoRestartPhaseCoefficientState r → ℝ[X] :=
    fun c ↦ generalMonicPolynomial r c.2
  have hc₀poly : incoming c₀ = source.P q := by
    dsimp only [incoming, c₀, twoRestartPhaseCoefficientBase]
    exact twoRestart_generalMonicPolynomial_lowerCoefficients_eq
      (lt_of_lt_of_le (by norm_num) source.restart_ge_four)
      (source.P_monic_on q hq)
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
          (source.germ.coreRoot q i) ≠ 0 := by
    rw [hc₀poly]
    exact mul_ne_zero (source.core_P_eval_ne_zero hq i)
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

/-- At a certified fixed `P` sheet, the lower-coefficient vector of the
squared-phase partner varies analytically with the recovery root and
incoming lower coefficients. -/
theorem twoRestartPhasePartnerLowerCoefficients_analyticAt_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (a : ℝ)
    (hdetQ :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0) :
    AnalyticAt ℝ (twoRestartPhasePartnerLowerCoefficients source q)
      (twoRestartPhaseCoefficientBase source q a) := by
  let c₀ := twoRestartPhaseCoefficientBase source q a
  let incoming : TwoRestartPhaseCoefficientState r → ℝ[X] :=
    fun c ↦ generalMonicPolynomial r c.2
  let raw : TwoRestartPhaseCoefficientState r → Fin (r + 2) → ℝ :=
    fun c ↦ twoRestartPhasePartnerRawWeight source q c.1 (incoming c)
  have hc₀poly : incoming c₀ = source.P q := by
    dsimp only [incoming, c₀, twoRestartPhaseCoefficientBase]
    exact twoRestart_generalMonicPolynomial_lowerCoefficients_eq
      (lt_of_lt_of_le (by norm_num) source.restart_ge_four)
      (source.P_monic_on q hq)
  have hPeval (i : Fin (r + 2)) :
      (source.P q).eval (source.germ.coreRoot q i) ≠ 0 :=
    source.core_P_eval_ne_zero hq i
  have hdelta (i : Fin (r + 2)) :
      (scalarHopfDelta source.germ.coreRoot q).derivative.eval
          (source.germ.coreRoot q i) ≠ 0 :=
    source.core_delta_derivative_ne_zero hq i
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
            (source.germ.coreRoot q i) ≠ 0 := by
      rw [hc₀poly]
      exact mul_ne_zero (hPeval i) (hdelta i)
    change AnalyticAt ℝ
      (fun c : TwoRestartPhaseCoefficientState r ↦
        ((source.germ.coreRoot q i - c.1) /
            ((incoming c).eval (source.germ.coreRoot q i) *
              (scalarHopfDelta source.germ.coreRoot q).derivative.eval
                (source.germ.coreRoot q i))) *
          (incoming c).eval (source.germ.coreRoot q i) ^ 2) c₀
    exact ((analyticAt_const.sub analyticAt_fst).div
      ((hinEval i).mul analyticAt_const) hden).mul ((hinEval i).pow 2)
  have hrawBase :
      raw c₀ = scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a := by
    dsimp only [raw]
    rw [hc₀poly]
    exact twoRestartPhasePartnerRawWeight_P_eq_phaseQ source hq a
  have hdetRaw :
      (finiteMomentGram r (source.germ.coreRoot q) (raw c₀)).det ≠ 0 := by
    rw [hrawBase]
    exact hdetQ
  change AnalyticAt ℝ
    (fun c : TwoRestartPhaseCoefficientState r ↦
      generalMonicCoefficients r (source.germ.coreRoot q) (raw c)) c₀
  exact analyticAt_generalMonicCoefficients_comp r
    (fun _ : TwoRestartPhaseCoefficientState r ↦
      source.germ.coreRoot q)
    raw (fun _ ↦ analyticAt_const) hraw hdetRaw

end

end ProofProject
