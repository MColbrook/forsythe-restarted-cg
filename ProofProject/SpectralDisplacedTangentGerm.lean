module

public import ProofProject.SpectralDisplacedParametricRootIdentification
public import ProofProject.SpectralGenericTangentAnalyticity

@[expose] public section


/-!
# Actual tangent columns at the displaced Hopf point

The normalized Hopf construction selects a parameter different from the
incoming carrier parameter. This file applies the generic polynomial
constructor to the recentered equality/opposite-sheet root germs. Thus the
successor tangent is an actual coefficientwise analytic tangent construction
for the elevated polynomials, not merely a normalized limiting jet.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set

set_option maxHeartbeats 2000000

def SpectralDisplacedAnalyticFullRootGerm.elevatedP
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (_germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (q : ℝ) : ℝ[X] :=
  oneStepElevatedP point.epsilon⁻¹ (source.P q)

def SpectralDisplacedAnalyticFullRootGerm.elevatedQ
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (_germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (q : ℝ) : ℝ[X] :=
  oneStepElevatedQ point.epsilon⁻¹ (source.Q q)

def SpectralDisplacedAnalyticFullRootGerm.elevatedC0
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (_germ : SpectralDisplacedAnalyticFullRootGerm source point) : ℝ :=
  oneStepElevatedC point.epsilon⁻¹ source.C0

def SpectralDisplacedAnalyticFullRootGerm.recovery
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (_germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (q : ℝ) : ℝ :=
  point.critical (q, point.epsilon) 0

def SpectralDisplacedAnalyticFullRootGerm.amplitude
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (_germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (q : ℝ) : Fin 2 → ℝ :=
  spectralCriticalAmplitudes (point.critical (q, point.epsilon))

/-- The tangent vector obtained from polynomial division. -/
def SpectralDisplacedAnalyticFullRootGerm.tangent
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (q a : ℝ) (g : Fin 2) : Fin ((r + 1) - 1) → ℝ :=
  scalarConstructedTangent (by
      have hr := source.restart_ge_four
      omega)
    (germ.elevatedP q) (germ.elevatedQ q) germ.elevatedC0
    (germ.delta q) a (germ.externalRoot q g)

theorem SpectralDisplacedAnalyticFullRootGerm.elevatedC0_pos
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point) :
    0 < germ.elevatedC0 := by
  unfold SpectralDisplacedAnalyticFullRootGerm.elevatedC0
    oneStepElevatedC
  have hR : 0 < point.epsilon⁻¹ := inv_pos.mpr point.epsilon_pos
  exact mul_pos (mul_pos hR (by linarith)) source.C0_pos

theorem SpectralDisplacedAnalyticFullRootGerm.recovery_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point) :
    AnalyticAt ℝ germ.recovery point.parameter := by
  let proj : SpectralCriticalVariable →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)
  have hpair : AnalyticAt ℝ (fun q : ℝ ↦ (q, point.epsilon))
      point.parameter := analyticAt_id.prod analyticAt_const
  change AnalyticAt ℝ
    ((proj ∘ point.critical) ∘ fun q : ℝ ↦ (q, point.epsilon))
      point.parameter
  exact ((proj.analyticAt _).comp point.critical_analyticAt_at_point).comp
    (f := fun q : ℝ ↦ (q, point.epsilon)) hpair

theorem SpectralDisplacedAnalyticFullRootGerm.amplitude_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (g : Fin 2) :
    AnalyticAt ℝ (fun q ↦ germ.amplitude q g) point.parameter := by
  have hpair : AnalyticAt ℝ (fun q : ℝ ↦ (q, point.epsilon))
      point.parameter := analyticAt_id.prod analyticAt_const
  fin_cases g
  · let proj : SpectralCriticalVariable →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)
    change AnalyticAt ℝ
      ((proj ∘ point.critical) ∘ fun q : ℝ ↦ (q, point.epsilon))
        point.parameter
    exact ((proj.analyticAt _).comp point.critical_analyticAt_at_point).comp
      (f := fun q : ℝ ↦ (q, point.epsilon)) hpair
  · let proj : SpectralCriticalVariable →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)
    change AnalyticAt ℝ
      ((proj ∘ point.critical) ∘ fun q : ℝ ↦ (q, point.epsilon))
        point.parameter
    exact ((proj.analyticAt _).comp point.critical_analyticAt_at_point).comp
      (f := fun q : ℝ ↦ (q, point.epsilon)) hpair

theorem SpectralDisplacedAnalyticFullRootGerm.elevatedP_monic_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point) :
    ∀ᶠ q in nhds point.parameter,
      IsMonicOfDegree (germ.elevatedP q) (r + 1) := by
  filter_upwards [isOpen_interior.mem_nhds point.parameter_interior] with q hq
  exact oneStepElevatedP_isMonicOfDegree
    (source.P_monic_on q (interior_subset hq)) point.epsilon⁻¹

theorem SpectralDisplacedAnalyticFullRootGerm.elevatedQ_monic_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point) :
    ∀ᶠ q in nhds point.parameter,
      IsMonicOfDegree (germ.elevatedQ q) (r + 1) := by
  filter_upwards [isOpen_interior.mem_nhds point.parameter_interior] with q hq
  exact oneStepElevatedQ_isMonicOfDegree
    (source.Q_monic_on q (interior_subset hq)) point.epsilon⁻¹

theorem SpectralDisplacedAnalyticFullRootGerm.elevatedP_coeffAnalyticAt_joint
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point) :
    SpectralPolynomialCoeffAnalyticAt
      (fun qa : ℝ × ℝ ↦ germ.elevatedP qa.1)
      (point.parameter, germ.recovery point.parameter) := by
  intro j
  apply polynomial_coeff_analyticAt_of_fixed_degree_evaluation (r + 1) j
  · intro t
    have harg : AnalyticAt ℝ (fun qa : ℝ × ℝ ↦ (qa.1, t))
        (point.parameter, germ.recovery point.parameter) :=
      analyticAt_fst.prod analyticAt_const
    change AnalyticAt ℝ
      (spectralElevatedEvalP source point.epsilon⁻¹ ∘
        fun qa : ℝ × ℝ ↦ (qa.1, t))
      (point.parameter, germ.recovery point.parameter)
    exact (point.elevatedEvalP_analyticAt t).comp
      (f := fun qa : ℝ × ℝ ↦ (qa.1, t)) harg
  · have hfst : Tendsto Prod.fst
        (nhds (point.parameter, germ.recovery point.parameter))
        (nhds point.parameter) := continuousAt_fst
    filter_upwards [hfst.eventually germ.elevatedP_monic_eventually] with qa hqa
    exact hqa.natDegree_eq.le

theorem SpectralDisplacedAnalyticFullRootGerm.elevatedQ_coeffAnalyticAt_joint
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point) :
    SpectralPolynomialCoeffAnalyticAt
      (fun qa : ℝ × ℝ ↦ germ.elevatedQ qa.1)
      (point.parameter, germ.recovery point.parameter) := by
  intro j
  apply polynomial_coeff_analyticAt_of_fixed_degree_evaluation (r + 1) j
  · intro t
    have harg : AnalyticAt ℝ (fun qa : ℝ × ℝ ↦ (qa.1, t))
        (point.parameter, germ.recovery point.parameter) :=
      analyticAt_fst.prod analyticAt_const
    change AnalyticAt ℝ
      (spectralElevatedEvalQ source point.epsilon⁻¹ ∘
        fun qa : ℝ × ℝ ↦ (qa.1, t))
      (point.parameter, germ.recovery point.parameter)
    exact (point.elevatedEvalQ_analyticAt t).comp
      (f := fun qa : ℝ × ℝ ↦ (qa.1, t)) harg
  · have hfst : Tendsto Prod.fst
        (nhds (point.parameter, germ.recovery point.parameter))
        (nhds point.parameter) := continuousAt_fst
    filter_upwards [hfst.eventually germ.elevatedQ_monic_eventually] with qa hqa
    exact hqa.natDegree_eq.le

theorem SpectralDisplacedAnalyticFullRootGerm.delta_coeffAnalyticAt_joint
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point) :
    SpectralPolynomialCoeffAnalyticAt
      (fun qa : ℝ × ℝ ↦ germ.delta qa.1)
      (point.parameter, germ.recovery point.parameter) := by
  intro j
  apply polynomial_coeff_analyticAt_of_fixed_degree_evaluation
    ((r + 1) + 2) j
  · intro t
    have hroot (i : Fin ((r + 1) + 2)) : AnalyticAt ℝ
        (fun qa : ℝ × ℝ ↦ germ.coreRoot qa.1 i)
        (point.parameter, germ.recovery point.parameter) := by
      change AnalyticAt ℝ
        ((fun q : ℝ ↦ germ.coreRoot q i) ∘ Prod.fst)
          (point.parameter, germ.recovery point.parameter)
      exact (germ.coreRoot_analyticAt i).comp
        (f := Prod.fst) analyticAt_fst
    have hprod : AnalyticAt ℝ
        (fun qa : ℝ × ℝ ↦
          ∏ i : Fin ((r + 1) + 2), (t - germ.coreRoot qa.1 i))
        (point.parameter, germ.recovery point.parameter) := by
      apply Finset.univ.analyticAt_fun_prod
      intro i _hi
      exact analyticAt_const.sub (hroot i)
    simpa [SpectralDisplacedAnalyticRootGerm.delta, scalarHopfDelta,
      eval_prod] using hprod
  · filter_upwards [] with qa
    exact (isMonicOfDegree_finprod_X_sub_C
      ((r + 1) + 2) (germ.coreRoot qa.1)).natDegree_eq.le

theorem SpectralDisplacedAnalyticFullRootGerm.delta_monic_eventually_joint
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point) :
    ∀ᶠ qa in nhds (point.parameter, germ.recovery point.parameter),
      IsMonicOfDegree (germ.delta qa.1) ((r + 1) + 2) := by
  filter_upwards [] with qa
  exact isMonicOfDegree_finprod_X_sub_C _ _

theorem SpectralDisplacedAnalyticFullRootGerm.externalRoot_analyticAt_joint
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (g : Fin 2) :
    AnalyticAt ℝ (fun qa : ℝ × ℝ ↦ germ.externalRoot qa.1 g)
      (point.parameter, germ.recovery point.parameter) := by
  let proj : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) g
  have hq : AnalyticAt ℝ (fun q ↦ germ.externalRoot q g)
      point.parameter := by
    change AnalyticAt ℝ (proj ∘ germ.externalRoot) point.parameter
    exact (proj.analyticAt _).comp germ.externalRoot_analyticAt
  change AnalyticAt ℝ
    ((fun q ↦ germ.externalRoot q g) ∘ Prod.fst)
      (point.parameter, germ.recovery point.parameter)
  exact hq.comp (f := Prod.fst) analyticAt_fst

theorem SpectralDisplacedAnalyticFullRootGerm.elevatedP_eval_ne_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point) :
    ∀ᶠ qa in nhds (point.parameter, germ.recovery point.parameter),
      (germ.elevatedP qa.1).eval qa.2 ≠ 0 := by
  have h := (point.elevatedEvalP_analyticAt
    (germ.recovery point.parameter)).continuousAt.eventually_ne
      point.elevated_P_recovery_ne
  simpa [SpectralDisplacedAnalyticFullRootGerm.elevatedP,
    spectralElevatedEvalP,
    SpectralDisplacedAnalyticFullRootGerm.recovery] using h

theorem SpectralDisplacedAnalyticFullRootGerm.elevatedQ_eval_ne_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point) :
    ∀ᶠ qa in nhds (point.parameter, germ.recovery point.parameter),
      (germ.elevatedQ qa.1).eval qa.2 ≠ 0 := by
  have h := (point.elevatedEvalQ_analyticAt
    (germ.recovery point.parameter)).continuousAt.eventually_ne
      point.elevated_Q_recovery_ne
  simpa [SpectralDisplacedAnalyticFullRootGerm.elevatedQ,
    spectralElevatedEvalQ,
    SpectralDisplacedAnalyticFullRootGerm.recovery] using h

theorem SpectralDisplacedAnalyticFullRootGerm.core_eval_ne_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point) :
    ∀ᶠ qa in nhds (point.parameter, germ.recovery point.parameter),
      ∀ i, germ.coreRoot qa.1 i ≠ qa.2 := by
  rw [Filter.eventually_all]
  intro i
  have hcore : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ germ.coreRoot qa.1 i)
      (point.parameter, germ.recovery point.parameter) := by
    change AnalyticAt ℝ
      ((fun q ↦ germ.coreRoot q i) ∘ Prod.fst)
        (point.parameter, germ.recovery point.parameter)
    exact (germ.coreRoot_analyticAt i).comp
      (f := Prod.fst) analyticAt_fst
  have hbase : germ.coreRoot point.parameter i ≠
      germ.recovery point.parameter := by
    intro heq
    have hpos := point.positiveScalarPhase.phaseP_pos i
    change 0 < point.scalarFactor.phaseWeightP source.restart_succ_ge_two
      (point.critical (point.parameter, point.epsilon) 0) i at hpos
    unfold ScalarEqualityFactorConfiguration.phaseWeightP at hpos
    rw [point.scalarFactor_coreRoot i] at hpos
    rw [germ.coreRoot_at_parameter] at heq
    change point.elevatedCoreRoot i =
      point.critical (point.parameter, point.epsilon) 0 at heq
    rw [heq] at hpos
    simp at hpos
  have hdiff := (hcore.sub analyticAt_snd).continuousAt
  filter_upwards [hdiff.eventually_ne (sub_ne_zero.mpr hbase)] with qa hqa
  exact sub_ne_zero.mp hqa

theorem SpectralDisplacedAnalyticFullRootGerm.external_eval_ne_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point) :
    ∀ᶠ qa in nhds (point.parameter, germ.recovery point.parameter),
      ∀ g, germ.externalRoot qa.1 g ≠ qa.2 := by
  rw [Filter.eventually_all]
  intro g
  have hext := germ.externalRoot_analyticAt_joint g
  have hbase : germ.externalRoot point.parameter g ≠
      germ.recovery point.parameter := by
    simpa [SpectralDisplacedAnalyticFullRootGerm.recovery] using
      germ.external_recovery_ne_at_parameter g
  have hdiff := (hext.sub analyticAt_snd).continuousAt
  filter_upwards [hdiff.eventually_ne (sub_ne_zero.mpr hbase)] with qa hqa
  exact sub_ne_zero.mp hqa

theorem SpectralDisplacedAnalyticFullRootGerm.core_sheet_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point) :
    ∀ᶠ q in nhds point.parameter, ∀ i,
      (germ.elevatedP q).eval (germ.coreRoot q i) *
          (germ.elevatedQ q).eval (germ.coreRoot q i) = germ.elevatedC0 := by
  filter_upwards [germ.sheet_eventually] with q hq
  intro i
  let split : ((r + 1) + 2) + ((r + 1) - 2) = 2 * (r + 1) := by
    have hr := source.restart_ge_four
    omega
  have hi := hq (Fin.cast split (Fin.castAdd ((r + 1) - 2) i))
  simpa [SpectralDisplacedAnalyticFullRootGerm.elevatedP,
    SpectralDisplacedAnalyticFullRootGerm.elevatedQ,
    SpectralDisplacedAnalyticFullRootGerm.elevatedC0,
    SpectralDisplacedAnalyticRootGerm.coreRoot] using hi

theorem SpectralDisplacedAnalyticFullRootGerm.tangentConstruction_eventually_joint
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point) :
    ∀ᶠ qa in nhds (point.parameter, germ.recovery point.parameter),
      ∀ g : Fin 2,
        IsScalarHopfTangentConstruction source.restart_succ_ge_two
          (germ.elevatedP qa.1) (germ.elevatedQ qa.1) germ.elevatedC0
          (germ.delta qa.1) qa.2 (germ.externalRoot qa.1 g)
          (scalarHopfNormalCoeff germ.elevatedP germ.elevatedQ
            germ.externalRoot qa.1 qa.2 g)
          (germ.tangent qa.1 qa.2 g) := by
  have hfst : Tendsto Prod.fst
      (nhds (point.parameter, germ.recovery point.parameter))
      (nhds point.parameter) := continuousAt_fst
  have hC0 : germ.elevatedC0 ≠ 0 := germ.elevatedC0_pos.ne'
  filter_upwards [hfst.eventually germ.elevatedP_monic_eventually,
    hfst.eventually germ.elevatedQ_monic_eventually,
    hfst.eventually germ.coreRoot_injective_eventually,
    hfst.eventually germ.core_sheet_eventually,
    hfst.eventually germ.external_sheet_eventually,
    germ.elevatedP_eval_ne_eventually,
    germ.elevatedQ_eval_ne_eventually,
    germ.core_eval_ne_eventually,
    germ.external_eval_ne_eventually] with qa hP hQ hcoreInjective
      hcoreSheet hexternalSheet hPa hQa hcoreA hexternalA
  intro g
  have hconstruction := exists_scalarConstructedTangentConstruction
    (n := r + 1) (by
      have hr := source.restart_ge_four
      omega)
    hP hQ hC0 hcoreInjective hcoreSheet (hexternalSheet g)
    hPa hQa hcoreA (hexternalA g)
  simpa [SpectralDisplacedAnalyticRootGerm.delta,
    scalarHopfDelta,
    SpectralDisplacedAnalyticFullRootGerm.tangent,
    scalarHopfNormalCoeff, scalarTangentNormal] using hconstruction

/-- The displaced tangent vector is jointly analytic in family and
recovery parameters. -/
theorem SpectralDisplacedAnalyticFullRootGerm.tangent_analyticAt_joint
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (g : Fin 2) (j : Fin ((r + 1) - 1)) :
    AnalyticAt ℝ (fun qa : ℝ × ℝ ↦ germ.tangent qa.1 qa.2 g j)
      (point.parameter, germ.recovery point.parameter) := by
  have hPa : (germ.elevatedP point.parameter).eval
      (germ.recovery point.parameter) ≠ 0 :=
    germ.elevatedP_eval_ne_eventually.self_of_nhds
  have hQa : (germ.elevatedQ point.parameter).eval
      (germ.recovery point.parameter) ≠ 0 :=
    germ.elevatedQ_eval_ne_eventually.self_of_nhds
  have hza : germ.externalRoot point.parameter g ≠
      germ.recovery point.parameter :=
    germ.external_eval_ne_eventually.self_of_nhds g
  have h := scalarConstructedTangent_analyticAt
    (n := r + 1) (C0 := germ.elevatedC0)
    (P := fun qa : ℝ × ℝ ↦ germ.elevatedP qa.1)
    (Q := fun qa : ℝ × ℝ ↦ germ.elevatedQ qa.1)
    (Delta := fun qa : ℝ × ℝ ↦ germ.delta qa.1)
    (a := fun qa : ℝ × ℝ ↦ qa.2)
    (z := fun qa : ℝ × ℝ ↦ germ.externalRoot qa.1 g)
    (origin := (point.parameter, germ.recovery point.parameter))
    (by have hr := source.restart_ge_four; omega)
    germ.elevatedP_coeffAnalyticAt_joint
    germ.elevatedQ_coeffAnalyticAt_joint germ.delta_coeffAnalyticAt_joint
    (by
      have hfst : Tendsto Prod.fst
          (nhds (point.parameter, germ.recovery point.parameter))
          (nhds point.parameter) := continuousAt_fst
      exact hfst.eventually germ.elevatedP_monic_eventually)
    (by
      have hfst : Tendsto Prod.fst
          (nhds (point.parameter, germ.recovery point.parameter))
          (nhds point.parameter) := continuousAt_fst
      exact hfst.eventually germ.elevatedQ_monic_eventually)
    germ.delta_monic_eventually_joint analyticAt_snd
    (germ.externalRoot_analyticAt_joint g) hPa hQa hza j
  simpa [SpectralDisplacedAnalyticFullRootGerm.tangent] using h

end

end ProofProject
