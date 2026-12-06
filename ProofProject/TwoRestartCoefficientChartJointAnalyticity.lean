module

public import ProofProject.TwoRestartNonlinearCoefficientChart

@[expose] public section


/-!
# Joint parameter analyticity of the arbitrary-restart coefficient chart

This is the parameter-dependent forward half of the affine nodal identity. All denominators
are checked at the retained positive `P` sheet.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

abbrev TwoRestartParameterCoefficientState (r : ℕ) :=
  ℝ × TwoRestartPhaseCoefficientState r

set_option maxHeartbeats 1200000 in
/-- The coefficient-to-core-weight formula is jointly analytic in
the spectral parameter and coefficient state at the retained `P` sheet. -/
theorem twoRestartPhaseCoefficientChartToWeight_joint_analyticAt_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    AnalyticAt ℝ
      (fun qc : TwoRestartParameterCoefficientState r ↦
        twoRestartPhaseCoefficientChartToWeight source qc.1 qc.2)
      (source.parameter,
        twoRestartPhaseCoefficientBase source source.parameter
          (source.germ.recovery source.parameter)) := by
  let q₀ := source.parameter
  let a₀ := source.germ.recovery q₀
  let c₀ := twoRestartPhaseCoefficientBase source q₀ a₀
  let p : TwoRestartParameterCoefficientState r := (q₀, c₀)
  have hq : AnalyticAt ℝ
      (fun qc : TwoRestartParameterCoefficientState r ↦ qc.1) p :=
    analyticAt_fst
  have ha : AnalyticAt ℝ
      (fun qc : TwoRestartParameterCoefficientState r ↦ qc.2.1) p := by
    change AnalyticAt ℝ (Prod.fst ∘ Prod.snd) p
    exact analyticAt_fst.comp analyticAt_snd
  have hc (j : Fin r) : AnalyticAt ℝ
      (fun qc : TwoRestartParameterCoefficientState r ↦ qc.2.2 j) p := by
    let proj : (Fin r → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    change AnalyticAt ℝ (proj ∘ Prod.snd ∘ Prod.snd) p
    exact (proj.analyticAt _).comp (analyticAt_snd.comp analyticAt_snd)
  have hroot (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qc : TwoRestartParameterCoefficientState r ↦
        source.germ.coreRoot qc.1 i) p := by
    change AnalyticAt ℝ
      ((fun q ↦ source.germ.coreRoot q i) ∘
        fun qc : TwoRestartParameterCoefficientState r ↦ qc.1) p
    exact (source.coreRoot_analyticAt i).comp
      (f := fun qc : TwoRestartParameterCoefficientState r ↦ qc.1) hq
  have hpolyEval (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qc : TwoRestartParameterCoefficientState r ↦
        (generalMonicPolynomial r qc.2.2).eval
          (source.germ.coreRoot qc.1 i)) p := by
    simp only [generalMonicPolynomial_eval, generalMonicEval,
      lowerPolynomialEval]
    apply ((hroot i).pow r).add
    apply Finset.univ.analyticAt_fun_sum
    intro j _
    exact (hc j).mul ((hroot i).pow (j : ℕ))
  have hdelta (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qc : TwoRestartParameterCoefficientState r ↦
        (scalarHopfDelta source.germ.coreRoot qc.1).derivative.eval
          (source.germ.coreRoot qc.1 i)) p := by
    rw [show (fun qc : TwoRestartParameterCoefficientState r ↦
        (scalarHopfDelta source.germ.coreRoot qc.1).derivative.eval
          (source.germ.coreRoot qc.1 i)) =
      fun qc ↦ ∏ j ∈ (Finset.univ.erase i),
        (source.germ.coreRoot qc.1 i -
          source.germ.coreRoot qc.1 j) by
      funext qc
      simpa only [scalarHopfDelta, Lagrange.nodal,
        eval_prod, eval_sub, eval_X, eval_C] using
        (Lagrange.eval_nodal_derivative_eval_node_eq
          (R := ℝ) (s := (Finset.univ : Finset (Fin (r + 2))))
          (v := source.germ.coreRoot qc.1) (Finset.mem_univ i))]
    apply Finset.analyticAt_fun_prod
    intro j _
    exact (hroot i).sub (hroot j)
  have hbasePoly : generalMonicPolynomial r p.2.2 = source.P q₀ := by
    dsimp only [p, c₀, q₀]
    exact twoRestart_generalMonicPolynomial_lowerCoefficients_eq
      (lt_of_lt_of_le (by norm_num) source.restart_ge_four)
      (source.P_monic_on source.parameter source.parameter_mem)
  have hdenNe (i : Fin (r + 2)) :
      (generalMonicPolynomial r p.2.2).eval
          (source.germ.coreRoot p.1 i) *
        (scalarHopfDelta source.germ.coreRoot p.1).derivative.eval
          (source.germ.coreRoot p.1 i) ≠ 0 := by
    rw [hbasePoly]
    exact mul_ne_zero
      (source.core_P_eval_ne_zero source.parameter_mem i)
      (source.core_delta_derivative_ne_zero source.parameter_mem i)
  have hraw (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qc : TwoRestartParameterCoefficientState r ↦
        twoRestartPhaseCoefficientRawWeight source qc.1 qc.2.1
          (generalMonicPolynomial r qc.2.2) i) p := by
    unfold twoRestartPhaseCoefficientRawWeight
    exact ((hroot i).sub ha).div
      ((hpolyEval i).mul (hdelta i)) (hdenNe i)
  have hrawSumNe :
      (∑ i : Fin (r + 2),
        twoRestartPhaseCoefficientRawWeight source p.1 p.2.1
          (generalMonicPolynomial r p.2.2) i) ≠ 0 := by
    change (∑ i : Fin (r + 2),
      twoRestartPhaseCoefficientRawWeight source source.parameter
        (source.germ.recovery source.parameter)
        (generalMonicPolynomial r
          (fun j : Fin r ↦ (source.P source.parameter).coeff (j : ℕ))) i) ≠ 0
    rw [twoRestart_generalMonicPolynomial_lowerCoefficients_eq
      (lt_of_lt_of_le (by norm_num) source.restart_ge_four)
      (source.P_monic_on source.parameter source.parameter_mem)]
    exact twoRestartPhaseCoefficientRawWeight_P_sum_ne_zero source
      source.parameter_mem (source.germ.recovery source.parameter)
  have hsum : AnalyticAt ℝ
      (fun qc : TwoRestartParameterCoefficientState r ↦
        ∑ i : Fin (r + 2),
          twoRestartPhaseCoefficientRawWeight source qc.1 qc.2.1
            (generalMonicPolynomial r qc.2.2) i) p :=
    Finset.univ.analyticAt_fun_sum fun i _ ↦ hraw i
  have hnormalizer : AnalyticAt ℝ
      (fun qc : TwoRestartParameterCoefficientState r ↦
        twoRestartPhaseCoefficientNormalizer source qc.1 qc.2.1
          (generalMonicPolynomial r qc.2.2)) p := by
    unfold twoRestartPhaseCoefficientNormalizer
    exact hsum.inv hrawSumNe
  apply AnalyticAt.pi
  intro i
  change AnalyticAt ℝ
    (fun qc : TwoRestartParameterCoefficientState r ↦
      twoRestartPhaseCoefficientNormalizer source qc.1 qc.2.1
          (generalMonicPolynomial r qc.2.2) *
        twoRestartPhaseCoefficientRawWeight source qc.1 qc.2.1
          (generalMonicPolynomial r qc.2.2) i) p
  exact hnormalizer.mul (hraw i)

end

end ProofProject
