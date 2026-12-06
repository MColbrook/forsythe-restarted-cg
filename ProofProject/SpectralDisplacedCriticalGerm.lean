module

public import ProofProject.SpectralDisplacedRecoveryRate
public import ProofProject.SpectralDisplacedLeadingAnalyticity
public import ProofProject.SpectralRawExpectedHopfPackaging

@[expose] public section


/-!
# The actual displaced critical germ and positive-scale row normalization

The normalized critical equations differ from the successor
critical equations by the single invertible row scaling
`diag(-epsilon,1,1)`. This module proves that identity on a full joint
neighbourhood in the parameter and all three critical variables.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

set_option maxHeartbeats 4000000

namespace SpectralDisplacedAnalyticFullRootGerm

def rawLeadingData
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ) :
    SpectralRawLeadingData (r + 1) where
  restart_ge_two := source.restart_succ_ge_two
  P := germ.elevatedP
  Q := germ.elevatedQ
  C0 := germ.elevatedC0
  germ := germ.leadingGerm beta qTwo

/-- The successor critical equations with the family parameter left
free. -/
def actualCriticalMapAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (z : ℝ × SpectralCriticalVariable) :
    SpectralCriticalVariable :=
  let q := z.1
  let x := z.2
  let a := x 0
  let c := spectralCriticalAmplitudes x
  ![∑ g : Fin 2, c g *
      scalarHopfNormalCoeff germ.elevatedP germ.elevatedQ
        germ.externalRoot q a g,
    (∑ g : Fin 2, c g *
      scalarHopfDApply source.restart_succ_ge_two germ.coreRoot
        germ.externalRoot germ.elevatedC0 q 0 (germ.tangent q a g)) - 2,
    (∑ g : Fin 2, c g *
      scalarHopfDApply source.restart_succ_ge_two germ.coreRoot
        germ.externalRoot germ.elevatedC0 q 1 (germ.tangent q a g)) - 2]

/-- The selected normalized branch, packed in the coordinate order of the
successor critical map. -/
def criticalCurve
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (q : ℝ) : SpectralCriticalVariable :=
  point.critical (q, point.epsilon)

@[simp] theorem criticalCurve_zero
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (q : ℝ) : germ.criticalCurve q 0 = germ.recovery q := rfl

@[simp] theorem criticalCurve_amplitude
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (q : ℝ) (g : Fin 2) :
    spectralCriticalAmplitudes (germ.criticalCurve q) g =
      germ.amplitude q g := rfl

theorem actualRate_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (h g : Fin 2) :
    AnalyticAt ℝ (fun qa : ℝ × ℝ ↦
      scalarHopfDApply source.restart_succ_ge_two germ.coreRoot
        germ.externalRoot germ.elevatedC0 qa.1 h
        (germ.tangent qa.1 qa.2 g))
      (point.parameter, germ.recovery point.parameter) := by
  let qa₀ : ℝ × ℝ :=
    (point.parameter, germ.recovery point.parameter)
  have hc := germ.leadingCoefficients_analyticAt
  have hH : AnalyticAt ℝ (fun qa : ℝ × ℝ ↦
      (scalarHopfHVariation source.restart_succ_ge_two
        (germ.tangent qa.1 qa.2 g)).eval (germ.externalRoot qa.1 h)) qa₀ := by
    unfold scalarHopfHVariation
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact Finset.univ.analyticAt_fun_sum fun j _ ↦
      (hc.tangent g (scalarHopfHIndex source.restart_succ_ge_two j)).mul
        ((hc.externalRoot h).pow (j : ℕ))
  unfold scalarHopfDApply
  exact analyticAt_const.mul
    ((hc.deltaExternal h).mul hH |>.add
      (analyticAt_const.mul
        (hc.tangent g (scalarHopfCIndex source.restart_succ_ge_two))))

theorem actualCriticalMapAt_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point) :
    AnalyticAt ℝ germ.actualCriticalMapAt
      (point.parameter, germ.criticalCurve point.parameter) := by
  let base : ℝ × SpectralCriticalVariable :=
    (point.parameter, germ.criticalCurve point.parameter)
  let qa₀ : ℝ × ℝ :=
    (point.parameter, germ.recovery point.parameter)
  have hcoord (i : Fin 3) : AnalyticAt ℝ
      (fun z : ℝ × SpectralCriticalVariable ↦ z.2 i) base := by
    let proj : SpectralCriticalVariable →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ Prod.snd) base
    exact (proj.analyticAt _).comp analyticAt_snd
  have hqa : AnalyticAt ℝ
      (fun z : ℝ × SpectralCriticalVariable ↦ (z.1, z.2 0))
      base := analyticAt_fst.prod (hcoord 0)
  have hqaBase :
      (base.1, base.2 0) = qa₀ := by
    simp [base, qa₀]
  have hamp (g : Fin 2) : AnalyticAt ℝ
      (fun z : ℝ × SpectralCriticalVariable ↦
        spectralCriticalAmplitudes z.2 g) base := by
    fin_cases g
    · simpa [spectralCriticalAmplitudes] using hcoord 1
    · simpa [spectralCriticalAmplitudes] using hcoord 2
  have hnormal (g : Fin 2) : AnalyticAt ℝ
      (fun z : ℝ × SpectralCriticalVariable ↦
        scalarHopfNormalCoeff germ.elevatedP germ.elevatedQ
          germ.externalRoot z.1 (z.2 0) g) base := by
    change AnalyticAt ℝ
      ((fun qa : ℝ × ℝ ↦ scalarHopfNormalCoeff germ.elevatedP
        germ.elevatedQ germ.externalRoot qa.1 qa.2 g) ∘
          fun z : ℝ × SpectralCriticalVariable ↦ (z.1, z.2 0)) base
    exact (germ.leadingCoefficients_analyticAt.normal g).comp_of_eq
      hqa hqaBase
  have hrate (h g : Fin 2) : AnalyticAt ℝ
      (fun z : ℝ × SpectralCriticalVariable ↦
        scalarHopfDApply source.restart_succ_ge_two germ.coreRoot
          germ.externalRoot germ.elevatedC0 z.1 h
          (germ.tangent z.1 (z.2 0) g)) base := by
    change AnalyticAt ℝ
      ((fun qa : ℝ × ℝ ↦ scalarHopfDApply
        source.restart_succ_ge_two germ.coreRoot germ.externalRoot
          germ.elevatedC0 qa.1 h (germ.tangent qa.1 qa.2 g)) ∘
        fun z : ℝ × SpectralCriticalVariable ↦ (z.1, z.2 0)) base
    exact (germ.actualRate_analyticAt h g).comp_of_eq hqa hqaBase
  have htwo : AnalyticAt ℝ
      (fun _ : ℝ × SpectralCriticalVariable ↦ (2 : ℝ)) base :=
    analyticAt_const
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · simpa [actualCriticalMapAt] using
      (Finset.univ.analyticAt_fun_sum fun g _ ↦
        (hamp g).mul (hnormal g))
  · let f : (ℝ × SpectralCriticalVariable) → ℝ := fun z ↦
      ∑ g : Fin 2, spectralCriticalAmplitudes z.2 g *
        scalarHopfDApply source.restart_succ_ge_two germ.coreRoot
          germ.externalRoot germ.elevatedC0 z.1 0
          (germ.tangent z.1 (z.2 0) g)
    have hs : AnalyticAt ℝ f base :=
      Finset.univ.analyticAt_fun_sum fun g _ ↦
        (hamp g).mul (hrate 0 g)
    have hd := hs.sub htwo
    have hfun : f - (fun _ ↦ (2 : ℝ)) = fun z ↦ f z - 2 := by
      funext z
      rfl
    rw [hfun] at hd
    simpa [actualCriticalMapAt, f] using hd
  · let f : (ℝ × SpectralCriticalVariable) → ℝ := fun z ↦
      ∑ g : Fin 2, spectralCriticalAmplitudes z.2 g *
        scalarHopfDApply source.restart_succ_ge_two germ.coreRoot
          germ.externalRoot germ.elevatedC0 z.1 1
          (germ.tangent z.1 (z.2 0) g)
    have hs : AnalyticAt ℝ f base :=
      Finset.univ.analyticAt_fun_sum fun g _ ↦
        (hamp g).mul (hrate 1 g)
    have hd := hs.sub htwo
    have hfun : f - (fun _ ↦ (2 : ℝ)) = fun z ↦ f z - 2 := by
      funext z
      rfl
    rw [hfun] at hd
    simpa [actualCriticalMapAt, f] using hd

end SpectralDisplacedAnalyticFullRootGerm

/-- The exact positive-scale row normalization of the three critical
equations. -/
def spectralPositiveScaleCriticalRowCLM (epsilon : ℝ) :
    SpectralCriticalVariable →L[ℝ] SpectralCriticalVariable :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ ![-epsilon * y 0, y 1, y 2]
      map_add' := by
        intro x y
        funext i
        fin_cases i <;> simp <;> ring
      map_smul' := by
        intro c x
        funext i
        fin_cases i <;> simp <;> ring }

@[simp] theorem spectralPositiveScaleCriticalRowCLM_apply
    (epsilon : ℝ) (y : SpectralCriticalVariable) :
    spectralPositiveScaleCriticalRowCLM epsilon y =
      ![-epsilon * y 0, y 1, y 2] := rfl

theorem SpectralDisplacedAnalyticFullRootGerm.normalizedNormal_eq_actual_eventually_joint
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point) :
    ∀ᶠ qa in nhds (point.parameter, germ.recovery point.parameter),
      ∀ g : Fin 2,
      spectralParametricNormalizedNormalCoeff source
          ((qa.1, qa.2), point.epsilon) g =
        -point.epsilon * scalarHopfNormalCoeff germ.elevatedP germ.elevatedQ
          germ.externalRoot qa.1 qa.2 g := by
  have hfst : Tendsto Prod.fst
      (nhds (point.parameter, germ.recovery point.parameter))
      (nhds point.parameter) := continuousAt_fst
  have hext : ∀ᶠ qa in
      nhds (point.parameter, germ.recovery point.parameter), ∀ g,
      germ.externalRoot qa.1 g =
        spectralParametricExternalRoot source
          (qa.1, point.epsilon) g := by
    rw [Filter.eventually_all]
    intro g
    exact hfst.eventually (germ.externalRoot_eventuallyEq_parametric g)
  filter_upwards [hext] with qa hext
  intro g
  have h := spectralParametricNormalizedNormalCoeff_eq_elevated
    source qa.1 qa.2 point.epsilon g point.epsilon_pos.ne'
      (by linarith [point.epsilon_pos])
  calc
    _ = -point.epsilon * scalarHopfNormalCoeff
        (fun q' ↦ oneStepElevatedP point.epsilon⁻¹ (source.P q'))
        (fun q' ↦ oneStepElevatedQ point.epsilon⁻¹ (source.Q q'))
        (fun q' g' ↦ spectralParametricExternalRoot source
          (q', point.epsilon) g') qa.1 qa.2 g := h
    _ = _ := by
      unfold scalarHopfNormalCoeff
      dsimp [SpectralDisplacedAnalyticFullRootGerm.elevatedP,
        SpectralDisplacedAnalyticFullRootGerm.elevatedQ]
      rw [← hext g]

/-- Joint germ identity between the normalized critical equations and the
successor equations. -/
theorem SpectralDisplacedAnalyticFullRootGerm.normalizedCriticalMap_eventuallyEq_rowScale_actual
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point) :
    (fun z : ℝ × SpectralCriticalVariable ↦
      spectralNormalizedCriticalMap
        (spectralParametricNormalizedTangentJetCarrier source)
        ((z.1, point.epsilon), z.2)) =ᶠ[
      nhds (point.parameter, germ.criticalCurve point.parameter)]
      fun z ↦ spectralPositiveScaleCriticalRowCLM point.epsilon
        (germ.actualCriticalMapAt z) := by
  let base : ℝ × SpectralCriticalVariable :=
    (point.parameter, germ.criticalCurve point.parameter)
  have hqa : Tendsto
      (fun z : ℝ × SpectralCriticalVariable ↦ (z.1, z.2 0))
      (nhds base)
      (nhds (point.parameter, germ.recovery point.parameter)) := by
    have hmap : ContinuousAt
        (fun z : ℝ × SpectralCriticalVariable ↦ (z.1, z.2 0))
        base := by fun_prop
    simpa [base] using hmap.tendsto
  have hnormal := hqa.eventually germ.normalizedNormal_eq_actual_eventually_joint
  have hrate := hqa.eventually germ.normalizedRate_eq_actual_eventually_joint
  filter_upwards [hnormal, hrate] with z hnormal hrate
  funext i
  fin_cases i
  · simp [spectralNormalizedCriticalMap,
      spectralNormalizedCriticalMapValue,
      spectralCriticalQAE, spectralCriticalAmplitudes,
      SpectralDisplacedAnalyticFullRootGerm.actualCriticalMapAt,
      hnormal, Fin.sum_univ_two]
    ring
  · simp [spectralNormalizedCriticalMap,
      spectralNormalizedCriticalMapValue,
      spectralCriticalQAE, spectralCriticalAmplitudes,
      SpectralDisplacedAnalyticFullRootGerm.actualCriticalMapAt,
      hrate, Fin.sum_univ_two]
  · simp [spectralNormalizedCriticalMap,
      spectralNormalizedCriticalMapValue,
      spectralCriticalQAE, spectralCriticalAmplitudes,
      SpectralDisplacedAnalyticFullRootGerm.actualCriticalMapAt,
      hrate, Fin.sum_univ_two]

end

end ProofProject
