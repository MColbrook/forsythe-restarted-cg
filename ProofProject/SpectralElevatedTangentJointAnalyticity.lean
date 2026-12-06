module

public import ProofProject.SpectralGenericTangentAnalyticity

@[expose] public section


/-!
# Joint analyticity of the elevated tangent columns

The generic analytic theorem is instantiated here with the actual
one-step elevated phase polynomials, analytic core factor, and the two
opposite-sheet external root germs. The result is the `tangent_analyticAt`
field required by the successor configuration.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 1000000

theorem SpectralElevatedStateBoundary.elevatedP_monic_eventually_joint
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (state : SpectralElevatedStateBoundary source) :
    ∀ᶠ qa in nhds
        (source.parameter, source.germ.recovery source.parameter),
      IsMonicOfDegree (state.elevatedP qa.1) (r + 1) := by
  have hfst : Tendsto Prod.fst
      (nhds (source.parameter, source.germ.recovery source.parameter))
      (nhds source.parameter) := continuousAt_fst
  filter_upwards [hfst.eventually source.parameterDomain_mem_nhds] with qa hqa
  exact oneStepElevatedP_isMonicOfDegree
    (source.P_monic_on qa.1 hqa) state.roots.scalar.distance

theorem SpectralElevatedStateBoundary.elevatedQ_monic_eventually_joint
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (state : SpectralElevatedStateBoundary source) :
    ∀ᶠ qa in nhds
        (source.parameter, source.germ.recovery source.parameter),
      IsMonicOfDegree (state.elevatedQ qa.1) (r + 1) := by
  have hfst : Tendsto Prod.fst
      (nhds (source.parameter, source.germ.recovery source.parameter))
      (nhds source.parameter) := continuousAt_fst
  filter_upwards [hfst.eventually source.parameterDomain_mem_nhds] with qa hqa
  exact oneStepElevatedQ_isMonicOfDegree
    (source.Q_monic_on qa.1 hqa) state.roots.scalar.distance

theorem SpectralElevatedStateBoundary.elevatedP_coeffAnalyticAt_joint
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (state : SpectralElevatedStateBoundary source) :
    SpectralPolynomialCoeffAnalyticAt
      (fun qa : ℝ × ℝ ↦ state.elevatedP qa.1)
      (source.parameter, source.germ.recovery source.parameter) := by
  intro j
  apply polynomial_coeff_analyticAt_of_fixed_degree_evaluation (r + 1) j
  · intro t
    have harg : AnalyticAt ℝ (fun qa : ℝ × ℝ ↦ (qa.1, t))
        (source.parameter, source.germ.recovery source.parameter) :=
      analyticAt_fst.prod analyticAt_const
    change AnalyticAt ℝ
      (spectralElevatedEvalP source state.roots.scalar.distance ∘
        fun qa : ℝ × ℝ ↦ (qa.1, t))
      (source.parameter, source.germ.recovery source.parameter)
    exact (spectralElevatedEvalP_analyticAt source
      state.roots.scalar.distance t).comp
        (f := fun qa : ℝ × ℝ ↦ (qa.1, t)) harg
  · filter_upwards [state.elevatedP_monic_eventually_joint] with qa hqa
    exact hqa.natDegree_eq.le

theorem SpectralElevatedStateBoundary.elevatedQ_coeffAnalyticAt_joint
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (state : SpectralElevatedStateBoundary source) :
    SpectralPolynomialCoeffAnalyticAt
      (fun qa : ℝ × ℝ ↦ state.elevatedQ qa.1)
      (source.parameter, source.germ.recovery source.parameter) := by
  intro j
  apply polynomial_coeff_analyticAt_of_fixed_degree_evaluation (r + 1) j
  · intro t
    have harg : AnalyticAt ℝ (fun qa : ℝ × ℝ ↦ (qa.1, t))
        (source.parameter, source.germ.recovery source.parameter) :=
      analyticAt_fst.prod analyticAt_const
    change AnalyticAt ℝ
      (spectralElevatedEvalQ source state.roots.scalar.distance ∘
        fun qa : ℝ × ℝ ↦ (qa.1, t))
      (source.parameter, source.germ.recovery source.parameter)
    exact (spectralElevatedEvalQ_analyticAt source
      state.roots.scalar.distance t).comp
        (f := fun qa : ℝ × ℝ ↦ (qa.1, t)) harg
  · filter_upwards [state.elevatedQ_monic_eventually_joint] with qa hqa
    exact hqa.natDegree_eq.le

theorem SpectralElevatedStateBoundary.delta_coeffAnalyticAt_joint
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (state : SpectralElevatedStateBoundary source) :
    SpectralPolynomialCoeffAnalyticAt
      (fun qa : ℝ × ℝ ↦ state.roots.delta qa.1)
      (source.parameter, source.germ.recovery source.parameter) := by
  intro j
  apply polynomial_coeff_analyticAt_of_fixed_degree_evaluation
    ((r + 1) + 2) j
  · intro t
    have hfst : AnalyticAt ℝ (fun qa : ℝ × ℝ ↦ qa.1)
        (source.parameter, source.germ.recovery source.parameter) :=
      analyticAt_fst
    have hroot (i : Fin ((r + 1) + 2)) : AnalyticAt ℝ
        (fun qa : ℝ × ℝ ↦ state.roots.coreRoot qa.1 i)
        (source.parameter, source.germ.recovery source.parameter) := by
      change AnalyticAt ℝ
        ((fun q : ℝ ↦ state.roots.coreRoot q i) ∘
          fun qa : ℝ × ℝ ↦ qa.1)
        (source.parameter, source.germ.recovery source.parameter)
      exact (state.roots.coreRoot_analyticAt i).comp
        (f := fun qa : ℝ × ℝ ↦ qa.1) hfst
    have hprod : AnalyticAt ℝ
        (fun qa : ℝ × ℝ ↦
          ∏ i : Fin ((r + 1) + 2),
            (t - state.roots.coreRoot qa.1 i))
        (source.parameter, source.germ.recovery source.parameter) := by
      apply Finset.univ.analyticAt_fun_prod
      intro i _hi
      have hconst : AnalyticAt ℝ (fun _ : ℝ × ℝ ↦ t)
          (source.parameter, source.germ.recovery source.parameter) :=
        analyticAt_const
      apply (hconst.sub (hroot i)).congr
      filter_upwards [] with qa
      rfl
    simpa [SpectralAnalyticQRootGerm.delta, scalarHopfDelta,
      eval_prod] using hprod
  · filter_upwards [] with qa
    exact (isMonicOfDegree_finprod_X_sub_C
      ((r + 1) + 2) (state.roots.coreRoot qa.1)).natDegree_eq.le

theorem SpectralElevatedStateBoundary.delta_monic_eventually_joint
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (state : SpectralElevatedStateBoundary source) :
    ∀ᶠ qa in nhds
        (source.parameter, source.germ.recovery source.parameter),
      IsMonicOfDegree (state.roots.delta qa.1) ((r + 1) + 2) := by
  filter_upwards [] with qa
  exact isMonicOfDegree_finprod_X_sub_C _ _

theorem SpectralElevatedStateBoundary.externalRoot_analyticAt_joint
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (state : SpectralElevatedStateBoundary source) (g : Fin 2) :
    AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ state.roots.externalRoot qa.1 g)
      (source.parameter, source.germ.recovery source.parameter) := by
  let proj : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) g
  have hq : AnalyticAt ℝ (fun q ↦ state.roots.externalRoot q g)
      source.parameter := by
    change AnalyticAt ℝ (proj ∘ state.roots.externalRoot) source.parameter
    exact (proj.analyticAt (state.roots.externalRoot source.parameter)).comp
      state.roots.externalRoot_analyticAt
  have hfst : AnalyticAt ℝ (fun qa : ℝ × ℝ ↦ qa.1)
      (source.parameter, source.germ.recovery source.parameter) :=
    analyticAt_fst
  change AnalyticAt ℝ
    ((fun q : ℝ ↦ state.roots.externalRoot q g) ∘
      fun qa : ℝ × ℝ ↦ qa.1)
    (source.parameter, source.germ.recovery source.parameter)
  exact hq.comp (f := fun qa : ℝ × ℝ ↦ qa.1) hfst

/-- Joint analyticity theorem for the exact elevated tangent
coordinate selected in `SpectralElevatedStateBoundary.tangent`. -/
theorem SpectralElevatedStateBoundary.tangent_analyticAt_joint
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (state : SpectralElevatedStateBoundary source)
    (g : Fin 2) (j : Fin ((r + 1) - 1)) :
    AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ state.tangent qa.1 qa.2 g j)
      (source.parameter, source.germ.recovery source.parameter) := by
  have hPa : (state.elevatedP source.parameter).eval
      (source.germ.recovery source.parameter) ≠ 0 := by
    simpa [SpectralElevatedStateBoundary.elevatedP,
      spectralElevatedRecoveryEvalP] using
        state.roots.recoveryEvalP_ne_zero
  have hQa : (state.elevatedQ source.parameter).eval
      (source.germ.recovery source.parameter) ≠ 0 := by
    simpa [SpectralElevatedStateBoundary.elevatedQ,
      spectralElevatedRecoveryEvalQ] using
        state.roots.recoveryEvalQ_ne_zero
  have hza : state.roots.externalRoot source.parameter g ≠
      source.germ.recovery source.parameter :=
    state.roots.external_recovery_ne_at_parameter g
  have h := scalarConstructedTangent_analyticAt
    (n := r + 1) (C0 := state.elevatedC0)
    (P := fun qa : ℝ × ℝ ↦ state.elevatedP qa.1)
    (Q := fun qa : ℝ × ℝ ↦ state.elevatedQ qa.1)
    (Delta := fun qa : ℝ × ℝ ↦ state.roots.delta qa.1)
    (a := fun qa : ℝ × ℝ ↦ qa.2)
    (z := fun qa : ℝ × ℝ ↦ state.roots.externalRoot qa.1 g)
    (origin := (source.parameter, source.germ.recovery source.parameter))
    (by
      have hr := source.restart_ge_four
      omega)
    state.elevatedP_coeffAnalyticAt_joint
    state.elevatedQ_coeffAnalyticAt_joint
    state.delta_coeffAnalyticAt_joint
    state.elevatedP_monic_eventually_joint
    state.elevatedQ_monic_eventually_joint
    state.delta_monic_eventually_joint
    analyticAt_snd (state.externalRoot_analyticAt_joint g) hPa hQa hza j
  simpa [SpectralElevatedStateBoundary.tangent] using h

end

end ProofProject
