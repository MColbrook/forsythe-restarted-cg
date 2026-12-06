module

public import ProofProject.SpectralGenericTangentColumn

@[expose] public section


/-!
# Tangent columns from the analytic elevated state boundary

The generic polynomial construction is applied here to the actual
one-step elevated polynomial/root germs. The output is the exact tangent
column required by `IsScalarHopfTangentConstruction`, locally in the family
parameter and at the continued recovery root.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 1000000

def SpectralElevatedStateBoundary.elevatedP
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (state : SpectralElevatedStateBoundary source) (q : ℝ) : ℝ[X] :=
  oneStepElevatedP state.roots.scalar.distance (source.P q)

def SpectralElevatedStateBoundary.elevatedQ
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (state : SpectralElevatedStateBoundary source) (q : ℝ) : ℝ[X] :=
  oneStepElevatedQ state.roots.scalar.distance (source.Q q)

def SpectralElevatedStateBoundary.elevatedC0
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (state : SpectralElevatedStateBoundary source) : ℝ :=
  oneStepElevatedC state.roots.scalar.distance source.C0

/-- The constructed factor-normal column for one continued external node. -/
def SpectralElevatedStateBoundary.tangent
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (state : SpectralElevatedStateBoundary source)
    (q a : ℝ) (g : Fin 2) : Fin ((r + 1) - 1) → ℝ :=
  scalarConstructedTangent (by
      have hr := source.restart_ge_four
      omega)
    (state.elevatedP q) (state.elevatedQ q) state.elevatedC0
    (state.roots.delta q) a (state.roots.externalRoot q g)

theorem SpectralElevatedStateBoundary.elevatedC0_pos
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (state : SpectralElevatedStateBoundary source) :
    0 < state.elevatedC0 := by
  unfold SpectralElevatedStateBoundary.elevatedC0 oneStepElevatedC
  exact mul_pos
    (mul_pos state.roots.scalar.distance_pos
      (by linarith [state.roots.scalar.distance_pos]))
    source.C0_pos

theorem SpectralElevatedStateBoundary.core_sheet_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (state : SpectralElevatedStateBoundary source) :
    ∀ᶠ q in nhds source.parameter, ∀ i,
      (state.elevatedP q).eval (state.roots.coreRoot q i) *
          (state.elevatedQ q).eval (state.roots.coreRoot q i) =
        state.elevatedC0 := by
  filter_upwards [state.roots.sheet_eventually] with q hq
  intro i
  let split : ((r + 1) + 2) + ((r + 1) - 2) = 2 * (r + 1) := by
    have hr := source.restart_ge_four
    omega
  have hi := hq (Fin.cast split (Fin.castAdd ((r + 1) - 2) i))
  simpa [SpectralElevatedStateBoundary.elevatedP,
    SpectralElevatedStateBoundary.elevatedQ,
    SpectralElevatedStateBoundary.elevatedC0,
    SpectralAnalyticQRootGerm.coreRoot] using hi

theorem SpectralElevatedStateBoundary.external_sheet_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (state : SpectralElevatedStateBoundary source) :
    ∀ᶠ q in nhds source.parameter, ∀ g,
      (state.elevatedP q).eval (state.roots.externalRoot q g) *
          (state.elevatedQ q).eval (state.roots.externalRoot q g) =
        -state.elevatedC0 := by
  simpa [SpectralElevatedStateBoundary.elevatedP,
    SpectralElevatedStateBoundary.elevatedQ,
    SpectralElevatedStateBoundary.elevatedC0] using
      state.roots.external_sheet_eventually

/-- The first reusable bridge: the analytic elevated state boundary
canonically produces both exact tangent/Floquet columns at the continued
recovery root. -/
theorem SpectralElevatedStateBoundary.tangentConstruction_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (state : SpectralElevatedStateBoundary source) :
    ∀ᶠ q in nhds source.parameter, ∀ g : Fin 2,
      IsScalarHopfTangentConstruction
        (by
          have hr := source.restart_ge_four
          omega : 2 ≤ r + 1)
        (state.elevatedP q) (state.elevatedQ q) state.elevatedC0
        (state.roots.delta q) (source.germ.recovery q)
        (state.roots.externalRoot q g)
        (scalarHopfNormalCoeff state.elevatedP state.elevatedQ
          state.roots.externalRoot q (source.germ.recovery q) g)
        (state.tangent q (source.germ.recovery q) g) := by
  have hC0 : state.elevatedC0 ≠ 0 := state.elevatedC0_pos.ne'
  filter_upwards [source.parameterDomain_mem_nhds,
    state.roots.coreRoot_injective_eventually,
    state.core_sheet_eventually, state.external_sheet_eventually,
    state.recoveryEvalP_ne_eventually,
    state.recoveryEvalQ_ne_eventually,
    state.core_recovery_ne_eventually,
    state.external_recovery_ne_eventually] with q hdomain hcoreInjective
      hcoreSheet hexternalSheet hPRecovery hQRecovery hcoreRecovery
      hexternalRecovery
  intro g
  have hP : IsMonicOfDegree (state.elevatedP q) (r + 1) := by
    exact oneStepElevatedP_isMonicOfDegree
      (source.P_monic_on q hdomain) state.roots.scalar.distance
  have hQ : IsMonicOfDegree (state.elevatedQ q) (r + 1) := by
    exact oneStepElevatedQ_isMonicOfDegree
      (source.Q_monic_on q hdomain) state.roots.scalar.distance
  have hPRecovery' :
      (state.elevatedP q).eval (source.germ.recovery q) ≠ 0 := by
    simpa [SpectralElevatedStateBoundary.elevatedP,
      spectralElevatedRecoveryEvalP] using hPRecovery
  have hQRecovery' :
      (state.elevatedQ q).eval (source.germ.recovery q) ≠ 0 := by
    simpa [SpectralElevatedStateBoundary.elevatedQ,
      spectralElevatedRecoveryEvalQ] using hQRecovery
  have hconstruction := exists_scalarConstructedTangentConstruction
    (n := r + 1) (by
      have hr := source.restart_ge_four
      omega)
    hP hQ hC0 hcoreInjective hcoreSheet (hexternalSheet g)
    hPRecovery' hQRecovery' hcoreRecovery (hexternalRecovery g)
  simpa [SpectralAnalyticQRootGerm.delta, scalarHopfDelta,
    SpectralElevatedStateBoundary.tangent,
    scalarHopfNormalCoeff, scalarTangentNormal] using hconstruction

/-! ## The joint `(q,a)` boundary -/

/-- The elevated incoming phase denominator stays nonzero on a joint neighborhood parameter and recovery root. -/
theorem SpectralElevatedStateBoundary.elevatedP_eval_ne_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (state : SpectralElevatedStateBoundary source) :
    ∀ᶠ qa in nhds
        (source.parameter, source.germ.recovery source.parameter),
      (state.elevatedP qa.1).eval qa.2 ≠ 0 := by
  have h := (spectralElevatedEvalP_analyticAt source
    state.roots.scalar.distance
    (source.germ.recovery source.parameter)).continuousAt.eventually_ne
      state.roots.recoveryEvalP_ne_zero
  simpa [SpectralElevatedStateBoundary.elevatedP,
    spectralElevatedEvalP] using h

/-- The elevated partner phase denominator stays nonzero on the same joint
neighborhood. -/
theorem SpectralElevatedStateBoundary.elevatedQ_eval_ne_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (state : SpectralElevatedStateBoundary source) :
    ∀ᶠ qa in nhds
        (source.parameter, source.germ.recovery source.parameter),
      (state.elevatedQ qa.1).eval qa.2 ≠ 0 := by
  have h := (spectralElevatedEvalQ_analyticAt source
    state.roots.scalar.distance
    (source.germ.recovery source.parameter)).continuousAt.eventually_ne
      state.roots.recoveryEvalQ_ne_zero
  simpa [SpectralElevatedStateBoundary.elevatedQ,
    spectralElevatedEvalQ] using h

/-- Every retained equality-sheet root remains separated from an independent
nearby recovery coordinate.  This is stronger than separation merely along
the recovery graph. -/
theorem SpectralElevatedStateBoundary.core_eval_ne_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (state : SpectralElevatedStateBoundary source) :
    ∀ᶠ qa in nhds
        (source.parameter, source.germ.recovery source.parameter),
      ∀ i, state.roots.coreRoot qa.1 i ≠ qa.2 := by
  rw [Filter.eventually_all]
  intro i
  have hcorePair : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ state.roots.coreRoot qa.1 i)
      (source.parameter, source.germ.recovery source.parameter) :=
    by
      have hfst : AnalyticAt ℝ (fun qa : ℝ × ℝ ↦ qa.1)
          (source.parameter, source.germ.recovery source.parameter) :=
        analyticAt_fst
      change AnalyticAt ℝ
        ((fun q : ℝ ↦ state.roots.coreRoot q i) ∘ Prod.fst)
          (source.parameter, source.germ.recovery source.parameter)
      exact (state.roots.coreRoot_analyticAt i).comp
        (f := fun qa : ℝ × ℝ ↦ qa.1) hfst
  have hbase : state.roots.coreRoot source.parameter i ≠
      source.germ.recovery source.parameter :=
    state.core_recovery_ne_eventually.self_of_nhds i
  have hdiff := (hcorePair.sub analyticAt_snd).continuousAt
  filter_upwards [hdiff.eventually_ne (sub_ne_zero.mpr hbase)] with qa hqa
  exact sub_ne_zero.mp hqa

/-- Both continued opposite-sheet roots remain separated from an independent
nearby recovery coordinate. -/
theorem SpectralElevatedStateBoundary.external_eval_ne_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (state : SpectralElevatedStateBoundary source) :
    ∀ᶠ qa in nhds
        (source.parameter, source.germ.recovery source.parameter),
      ∀ g, state.roots.externalRoot qa.1 g ≠ qa.2 := by
  rw [Filter.eventually_all]
  intro g
  let proj : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) g
  have hexternalQ : AnalyticAt ℝ
      (fun q ↦ state.roots.externalRoot q g) source.parameter := by
    change AnalyticAt ℝ (proj ∘ state.roots.externalRoot) source.parameter
    exact (proj.analyticAt (state.roots.externalRoot source.parameter)).comp
      state.roots.externalRoot_analyticAt
  have hexternalPair : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ state.roots.externalRoot qa.1 g)
      (source.parameter, source.germ.recovery source.parameter) :=
    by
      have hfst : AnalyticAt ℝ (fun qa : ℝ × ℝ ↦ qa.1)
          (source.parameter, source.germ.recovery source.parameter) :=
        analyticAt_fst
      change AnalyticAt ℝ
        ((fun q : ℝ ↦ state.roots.externalRoot q g) ∘ Prod.fst)
          (source.parameter, source.germ.recovery source.parameter)
      exact hexternalQ.comp (f := fun qa : ℝ × ℝ ↦ qa.1) hfst
  have hbase : state.roots.externalRoot source.parameter g ≠
      source.germ.recovery source.parameter :=
    state.roots.external_recovery_ne_at_parameter g
  have hdiff := (hexternalPair.sub analyticAt_snd).continuousAt
  filter_upwards [hdiff.eventually_ne (sub_ne_zero.mpr hbase)] with qa hqa
  exact sub_ne_zero.mp hqa

/-- Joint bridge. The exact constructed tangent columns satisfy the
full scalar tangent construction throughout a neighborhood in which the
family parameter and recovery coordinate vary independently. -/
theorem SpectralElevatedStateBoundary.tangentConstruction_eventually_joint
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (state : SpectralElevatedStateBoundary source) :
    ∀ᶠ qa in nhds
        (source.parameter, source.germ.recovery source.parameter),
      ∀ g : Fin 2,
        IsScalarHopfTangentConstruction
          (by
            have hr := source.restart_ge_four
            omega : 2 ≤ r + 1)
          (state.elevatedP qa.1) (state.elevatedQ qa.1) state.elevatedC0
          (state.roots.delta qa.1) qa.2
          (state.roots.externalRoot qa.1 g)
          (scalarHopfNormalCoeff state.elevatedP state.elevatedQ
            state.roots.externalRoot qa.1 qa.2 g)
          (state.tangent qa.1 qa.2 g) := by
  have hfst : Tendsto Prod.fst
      (nhds (source.parameter, source.germ.recovery source.parameter))
      (nhds source.parameter) := continuousAt_fst
  have hC0 : state.elevatedC0 ≠ 0 := state.elevatedC0_pos.ne'
  filter_upwards [hfst.eventually source.parameterDomain_mem_nhds,
    hfst.eventually state.roots.coreRoot_injective_eventually,
    hfst.eventually state.core_sheet_eventually,
    hfst.eventually state.external_sheet_eventually,
    state.elevatedP_eval_ne_eventually,
    state.elevatedQ_eval_ne_eventually,
    state.core_eval_ne_eventually,
    state.external_eval_ne_eventually] with qa hdomain hcoreInjective
      hcoreSheet hexternalSheet hPRecovery hQRecovery hcoreRecovery
      hexternalRecovery
  intro g
  have hP : IsMonicOfDegree (state.elevatedP qa.1) (r + 1) :=
    oneStepElevatedP_isMonicOfDegree
      (source.P_monic_on qa.1 hdomain) state.roots.scalar.distance
  have hQ : IsMonicOfDegree (state.elevatedQ qa.1) (r + 1) :=
    oneStepElevatedQ_isMonicOfDegree
      (source.Q_monic_on qa.1 hdomain) state.roots.scalar.distance
  have hconstruction := exists_scalarConstructedTangentConstruction
    (n := r + 1) (by
      have hr := source.restart_ge_four
      omega)
    hP hQ hC0 hcoreInjective hcoreSheet (hexternalSheet g)
    hPRecovery hQRecovery hcoreRecovery (hexternalRecovery g)
  simpa [SpectralAnalyticQRootGerm.delta, scalarHopfDelta,
    SpectralElevatedStateBoundary.tangent,
    scalarHopfNormalCoeff, scalarTangentNormal] using hconstruction

end

end ProofProject
