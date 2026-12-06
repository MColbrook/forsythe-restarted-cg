module

public import ProofProject.TwoRestartCoefficientChartJointAnalyticity

@[expose] public section


/-!
# Joint parameter analyticity of the coefficient decoder
-/

namespace ProofProject

noncomputable section

open Polynomial

abbrev TwoRestartParameterCoreWeight (r : ℕ) :=
  ℝ × (Fin (r + 2) → ℝ)

set_option maxHeartbeats 1200000 in
/-- The finite-moment coefficient decoder is jointly analytic in the current
core nodes and normalized core weight at the retained positive `P` phase. -/
theorem twoRestartPhaseWeightToCoefficientChart_joint_analyticAt_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    AnalyticAt ℝ
      (fun qw : TwoRestartParameterCoreWeight r ↦
        twoRestartPhaseWeightToCoefficientChart source qw.1 qw.2)
      (source.parameter,
        twoRestartPhasePWeight source source.parameter
          (source.germ.recovery source.parameter)) := by
  let q₀ := source.parameter
  let a₀ := source.germ.recovery q₀
  let wP := twoRestartPhasePWeight source q₀ a₀
  let p : TwoRestartParameterCoreWeight r := (q₀, wP)
  have hq : AnalyticAt ℝ
      (fun qw : TwoRestartParameterCoreWeight r ↦ qw.1) p :=
    analyticAt_fst
  have hlam (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qw : TwoRestartParameterCoreWeight r ↦
        source.germ.coreRoot qw.1 i) p := by
    change AnalyticAt ℝ
      ((fun q ↦ source.germ.coreRoot q i) ∘
        fun qw : TwoRestartParameterCoreWeight r ↦ qw.1) p
    exact (source.coreRoot_analyticAt i).comp
      (f := fun qw : TwoRestartParameterCoreWeight r ↦ qw.1) hq
  have hw (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qw : TwoRestartParameterCoreWeight r ↦ qw.2 i) p := by
    let proj : (Fin (r + 2) → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ Prod.snd) p
    exact (proj.analyticAt _).comp analyticAt_snd
  have hdet :
      (finiteMomentGram r (source.germ.coreRoot q₀) wP).det ≠ 0 := by
    dsimp only [q₀, wP]
    rw [← twoRestartPhaseCoefficientChartToWeight_base source
      source.parameter_mem (source.germ.recovery source.parameter)]
    exact twoRestartPhaseCoefficientChartToWeight_base_det_ne_zero source
  have hcoeff : AnalyticAt ℝ
      (fun qw : TwoRestartParameterCoreWeight r ↦
        generalMonicCoefficients r (source.germ.coreRoot qw.1) qw.2) p :=
    analyticAt_generalMonicCoefficients_comp r
      (fun qw : TwoRestartParameterCoreWeight r ↦
        source.germ.coreRoot qw.1) (fun qw ↦ qw.2) hlam hw hdet
  have heval (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qw : TwoRestartParameterCoreWeight r ↦
        (canonicalMonicPolynomial r (source.germ.coreRoot qw.1) qw.2).eval
          (source.germ.coreRoot qw.1 i)) p :=
    analyticAt_canonicalMonicPolynomial_comp_eval r
      (fun qw : TwoRestartParameterCoreWeight r ↦
        source.germ.coreRoot qw.1) (fun qw ↦ qw.2)
      (fun qw ↦ source.germ.coreRoot qw.1 i) hlam hw (hlam i) hdet
  have hdelta (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qw : TwoRestartParameterCoreWeight r ↦
        (scalarHopfDelta source.germ.coreRoot qw.1).derivative.eval
          (source.germ.coreRoot qw.1 i)) p := by
    rw [show (fun qw : TwoRestartParameterCoreWeight r ↦
        (scalarHopfDelta source.germ.coreRoot qw.1).derivative.eval
          (source.germ.coreRoot qw.1 i)) =
      fun qw ↦ ∏ j ∈ (Finset.univ.erase i),
        (source.germ.coreRoot qw.1 i - source.germ.coreRoot qw.1 j) by
      funext qw
      simpa only [scalarHopfDelta, Lagrange.nodal,
        eval_prod, eval_sub, eval_X, eval_C] using
        (Lagrange.eval_nodal_derivative_eval_node_eq
          (R := ℝ) (s := (Finset.univ : Finset (Fin (r + 2))))
          (v := source.germ.coreRoot qw.1) (Finset.mem_univ i))]
    apply Finset.analyticAt_fun_prod
    intro j _
    exact (hlam i).sub (hlam j)
  have hord (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qw : TwoRestartParameterCoreWeight r ↦
        twoRestartWeightedPhaseOrdinate source qw.1 qw.2
          (canonicalMonicPolynomial r (source.germ.coreRoot qw.1) qw.2) i) p := by
    unfold twoRestartWeightedPhaseOrdinate
    exact ((hw i).mul (heval i)).mul (hdelta i)
  have hrootDiff :
      source.germ.coreRoot p.1 (1 : Fin (r + 2)) -
        source.germ.coreRoot p.1 (0 : Fin (r + 2)) ≠ 0 := by
    apply sub_ne_zero.mpr
    apply (source.coreRoot_injective_on source.parameter
      source.parameter_mem).ne
    intro h
    have := congrArg Fin.val h
    norm_num at this
  have hscaleAnalytic : AnalyticAt ℝ
      (fun qw : TwoRestartParameterCoreWeight r ↦
        twoRestartRecoveredCoefficientScale source qw.1 qw.2
          (canonicalMonicPolynomial r (source.germ.coreRoot qw.1) qw.2)) p := by
    unfold twoRestartRecoveredCoefficientScale
    exact ((hord 1).sub (hord 0)).div ((hlam 1).sub (hlam 0)) hrootDiff
  have hPeval (i : Fin (r + 2)) :
      (source.P q₀).eval (source.germ.coreRoot q₀ i) ≠ 0 :=
    source.core_P_eval_ne_zero source.parameter_mem i
  have hweight :=
    (twoRestartPhaseCoefficientWeight_P_eq_phaseP source
      source.parameter_mem a₀).2
  have hnormalizer :=
    (twoRestartPhaseCoefficientWeight_P_eq_phaseP source
      source.parameter_mem a₀).1
  have hdetPhase :
      (finiteMomentGram r (source.germ.coreRoot q₀)
        (twoRestartPhaseCoefficientWeight source q₀ a₀
          (source.P q₀))).det ≠ 0 := by
    rw [hweight]
    exact hdet
  have hcanonical : source.P q₀ =
      canonicalMonicPolynomial r (source.germ.coreRoot q₀) wP := by
    have hcanonical' : source.P source.parameter =
        canonicalMonicPolynomial r (source.germ.coreRoot source.parameter)
          (twoRestartPhasePWeight source source.parameter
            (source.germ.recovery source.parameter)) := by
      rw [← hweight]
      exact twoRestartPhaseCoefficientPolynomial_eq_canonical
        source.parameter_mem
          (source.P_monic_on source.parameter source.parameter_mem)
          hPeval hdetPhase
    simpa only [q₀, wP, a₀] using hcanonical'
  have hscaleEq :=
    twoRestartRecoveredCoefficientScale_coefficientWeight
      (a := a₀) (A := source.P q₀) source.parameter_mem hPeval
  have hscaleBase :
      twoRestartRecoveredCoefficientScale source p.1 p.2
        (canonicalMonicPolynomial r (source.germ.coreRoot p.1) p.2) ≠ 0 := by
    dsimp only [p, q₀, wP]
    rw [← hcanonical, ← hweight, hscaleEq, hnormalizer]
    exact source.C0_pos.ne'
  have hrootAnalytic : AnalyticAt ℝ
      (fun qw : TwoRestartParameterCoreWeight r ↦
        twoRestartRecoveredCoefficientRoot source qw.1 qw.2
          (canonicalMonicPolynomial r (source.germ.coreRoot qw.1) qw.2)) p := by
    unfold twoRestartRecoveredCoefficientRoot
    exact (hlam 0).sub ((hord 0).div hscaleAnalytic hscaleBase)
  change AnalyticAt ℝ
    (fun qw : TwoRestartParameterCoreWeight r ↦
      (twoRestartRecoveredCoefficientRoot source qw.1 qw.2
          (canonicalMonicPolynomial r (source.germ.coreRoot qw.1) qw.2),
        generalMonicCoefficients r (source.germ.coreRoot qw.1) qw.2)) p
  exact hrootAnalytic.prod hcoeff

end

end ProofProject
