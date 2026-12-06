module

public import ProofProject.SpectralDisplacedAnalyticRootGerm
public import ProofProject.SpectralAnalyticExternalRootGerm

@[expose] public section


/-!
# Equality and external root germs at the displaced Hopf point

This extends the displaced equality-root germ by analytically continuing the
two opposite-sheet roots at the same selected parameter and the same
positive inverse distance.

-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 2000000

theorem SpectralPositiveHopfElevationPoint.normalizedElevatedEvalP_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) (t : ℝ) :
    AnalyticAt ℝ
      (spectralNormalizedElevatedEvalP source point.epsilon⁻¹)
      (point.parameter, t) := by
  unfold spectralNormalizedElevatedEvalP
    oneStepNormalizedElevatedP
  simp only [eval_mul, eval_C]
  exact analyticAt_const.mul (point.elevatedEvalP_analyticAt t)

theorem SpectralPositiveHopfElevationPoint.normalizedElevatedEvalQ_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) (t : ℝ) :
    AnalyticAt ℝ
      (spectralNormalizedElevatedEvalQ source point.epsilon⁻¹)
      (point.parameter, t) := by
  unfold spectralNormalizedElevatedEvalQ
    oneStepNormalizedElevatedQ
  simp only [eval_mul, eval_C]
  exact analyticAt_const.mul (point.elevatedEvalQ_analyticAt t)

theorem normalizedSheetResidual_deriv_eq_normalizedElevatedProduct_deriv
    {P Q : ℝ[X]} {C0 sheet epsilon x : ℝ}
    (hepsilon : epsilon ≠ 0)
    (hRone : epsilon⁻¹ + 1 ≠ 0) :
    deriv (fun t ↦
      oneStepNormalizedElevationSheetResidual P Q C0 sheet (epsilon, t)) x =
      deriv (fun t ↦
        (oneStepNormalizedElevatedP epsilon⁻¹ P).eval t *
          (oneStepNormalizedElevatedQ epsilon⁻¹ Q).eval t) x := by
  have hR : epsilon⁻¹ ≠ 0 := inv_ne_zero hepsilon
  have hfun :
      (fun t ↦ oneStepNormalizedElevationSheetResidual
        P Q C0 sheet (epsilon, t)) =
      fun t ↦
        (oneStepNormalizedElevatedP epsilon⁻¹ P).eval t *
          (oneStepNormalizedElevatedQ epsilon⁻¹ Q).eval t -
            sheet * C0 := by
    funext t
    rw [show epsilon = (epsilon⁻¹)⁻¹ by simp [hepsilon],
      oneStepNormalizedElevationSheetResidual_inv_eq_elevated_eval
        hR hRone P Q]
    simp
  rw [hfun]
  simpa using
    (HasDerivAt.sub_const
      ((oneStepNormalizedElevatedP epsilon⁻¹ P *
        oneStepNormalizedElevatedQ epsilon⁻¹ Q).hasDerivAt x)
      (sheet * C0)).deriv

theorem SpectralPositiveHopfElevationPoint.external_normalized_root_eq
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) (g : Fin 2) :
    spectralNormalizedElevatedEvalP source point.epsilon⁻¹
          (point.parameter,
            spectralParametricExternalRoot source
              (point.parameter, point.epsilon) g) *
        spectralNormalizedElevatedEvalQ source point.epsilon⁻¹
          (point.parameter,
            spectralParametricExternalRoot source
              (point.parameter, point.epsilon) g) =
      (-1 : ℝ) * source.C0 := by
  let x := spectralParametricExternalRoot source
    (point.parameter, point.epsilon) g
  have hnormalized : oneStepNormalizedElevationSheetResidual
      (source.P point.parameter) (source.Q point.parameter) source.C0 (-1)
      (point.epsilon, x) = 0 := by
    simpa [oneStepParametricElevationSheetResidual,
      oneStepNormalizedElevationSheetResidual, parameterizedPolynomialEval,
      x] using point.external_sheet g
  have hR : point.epsilon⁻¹ ≠ 0 := inv_ne_zero point.epsilon_pos.ne'
  have hRone : point.epsilon⁻¹ + 1 ≠ 0 := by
    have hRpos : 0 < point.epsilon⁻¹ := inv_pos.mpr point.epsilon_pos
    linarith
  have hzero :
      (oneStepNormalizedElevatedP point.epsilon⁻¹
          (source.P point.parameter) *
        oneStepNormalizedElevatedQ point.epsilon⁻¹
          (source.Q point.parameter) - C ((-1 : ℝ) * source.C0)).eval x =
        0 := by
    rw [← oneStepNormalizedElevationSheetResidual_inv_eq_elevated_eval
      hR hRone]
    simpa [point.epsilon_pos.ne'] using hnormalized
  apply sub_eq_zero.mp
  simpa [spectralNormalizedElevatedEvalP,
    spectralNormalizedElevatedEvalQ, x] using hzero

theorem SpectralPositiveHopfElevationPoint.external_normalized_product_simple
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) (g : Fin 2) :
    deriv (fun t ↦
      spectralNormalizedElevatedEvalP source point.epsilon⁻¹
          (point.parameter, t) *
        spectralNormalizedElevatedEvalQ source point.epsilon⁻¹
          (point.parameter, t))
      (spectralParametricExternalRoot source
        (point.parameter, point.epsilon) g) ≠ 0 := by
  have hRone : point.epsilon⁻¹ + 1 ≠ 0 := by
    have hRpos : 0 < point.epsilon⁻¹ := inv_pos.mpr point.epsilon_pos
    linarith
  unfold spectralNormalizedElevatedEvalP
    spectralNormalizedElevatedEvalQ
  simp only [Prod.fst, Prod.snd]
  rw [← normalizedSheetResidual_deriv_eq_normalizedElevatedProduct_deriv
    (C0 := source.C0) (sheet := (-1 : ℝ))
    (epsilon := point.epsilon)
    (x := spectralParametricExternalRoot source
      (point.parameter, point.epsilon) g)
    point.epsilon_pos.ne' hRone]
  simpa [oneStepParametricElevationSheetResidual,
    oneStepNormalizedElevationSheetResidual, parameterizedPolynomialEval,
    spectralNormalizedElevatedEvalP,
    spectralNormalizedElevatedEvalQ] using
      point.external_normalized_simple g

/-- Canonical analytic continuation of the two external roots at the
displaced positive Hopf point. -/
def spectralDisplacedElevatedExternalRoot
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (point : SpectralPositiveHopfElevationPoint source) :
    ℝ → Fin 2 → ℝ :=
  analyticParameterizedSheetRootFamily
    (spectralNormalizedElevatedEvalP source point.epsilon⁻¹)
    (spectralNormalizedElevatedEvalQ source point.epsilon⁻¹)
    source.C0 (-1) point.parameter
    (spectralParametricExternalRoot source
      (point.parameter, point.epsilon))
    (fun g ↦ point.normalizedElevatedEvalP_analyticAt _)
    (fun g ↦ point.normalizedElevatedEvalQ_analyticAt _)
    point.external_normalized_product_simple

theorem SpectralPositiveHopfElevationPoint.successor_external_ne
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source)
    (i : Fin (2 * (r + 1))) (g : Fin 2) :
    point.successorEqualityRoot i ≠
      spectralParametricExternalRoot source
        (point.parameter, point.epsilon) g := by
  intro heq
  have hequality := point.successorRoot_eq i
  rw [heq] at hequality
  simp only [spectralElevatedEvalP,
    spectralElevatedEvalQ] at hequality
  have hexternal := point.literal_external_sheet g
  have hC : 0 < oneStepElevatedC point.epsilon⁻¹ source.C0 :=
    point.scalarFactor.C0_pos
  linarith

/-- Full equality/opposite-sheet analytic root data, centered at the actual
displaced Hopf parameter. -/
structure SpectralDisplacedAnalyticFullRootGerm {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (point : SpectralPositiveHopfElevationPoint source)
    extends SpectralDisplacedAnalyticRootGerm source point where
  externalRoot : ℝ → Fin 2 → ℝ
  externalRoot_analyticAt : AnalyticAt ℝ externalRoot point.parameter
  externalRoot_at_parameter : externalRoot point.parameter =
    spectralParametricExternalRoot source
      (point.parameter, point.epsilon)
  external_recovery_ne_at_parameter : ∀ g,
    externalRoot point.parameter g ≠ point.critical
      (point.parameter, point.epsilon) 0
  external_sheet_eventually : ∀ᶠ q in nhds point.parameter, ∀ g,
    (oneStepElevatedP point.epsilon⁻¹ (source.P q)).eval
          (externalRoot q g) *
        (oneStepElevatedQ point.epsilon⁻¹ (source.Q q)).eval
          (externalRoot q g) =
      -oneStepElevatedC point.epsilon⁻¹ source.C0
  externalRoot_injective_eventually : ∀ᶠ q in nhds point.parameter,
    Function.Injective (externalRoot q)
  equality_external_ne_eventually : ∀ᶠ q in nhds point.parameter,
    ∀ i g, toSpectralDisplacedAnalyticRootGerm.root q i ≠
      externalRoot q g

def spectralDisplacedAnalyticFullRootGermOfPoint
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (point : SpectralPositiveHopfElevationPoint source) :
    SpectralDisplacedAnalyticFullRootGerm source point := by
  let equality := spectralDisplacedAnalyticRootGermOfPoint source point
  let hP : ∀ g : Fin 2, AnalyticAt ℝ
      (spectralNormalizedElevatedEvalP source point.epsilon⁻¹)
      (point.parameter, spectralParametricExternalRoot source
        (point.parameter, point.epsilon) g) :=
    fun g ↦ point.normalizedElevatedEvalP_analyticAt _
  let hQ : ∀ g : Fin 2, AnalyticAt ℝ
      (spectralNormalizedElevatedEvalQ source point.epsilon⁻¹)
      (point.parameter, spectralParametricExternalRoot source
        (point.parameter, point.epsilon) g) :=
    fun g ↦ point.normalizedElevatedEvalQ_analyticAt _
  let externalRoot := spectralDisplacedElevatedExternalRoot source point
  have hexternalAnalytic : AnalyticAt ℝ externalRoot point.parameter :=
    analyticParameterizedSheetRootFamily_analyticAt
      _ _ _ _ _ _ hP hQ point.external_normalized_product_simple
  have hexternalBase : externalRoot point.parameter =
      spectralParametricExternalRoot source
        (point.parameter, point.epsilon) :=
    analyticParameterizedSheetRootFamily_base
      _ _ _ _ _ _ hP hQ point.external_normalized_product_simple
  have hnormalized := analyticParameterizedSheetRootFamily_eventually_eq_zero
    (C0 := source.C0) (sheet := (-1 : ℝ)) hP hQ
    point.external_normalized_root_eq
    point.external_normalized_product_simple
  have hR : point.epsilon⁻¹ ≠ 0 := inv_ne_zero point.epsilon_pos.ne'
  have hRone : point.epsilon⁻¹ + 1 ≠ 0 := by
    have hRpos : 0 < point.epsilon⁻¹ := inv_pos.mpr point.epsilon_pos
    linarith
  have hexternalSheet : ∀ᶠ q in nhds point.parameter, ∀ g,
      (oneStepElevatedP point.epsilon⁻¹ (source.P q)).eval
            (externalRoot q g) *
          (oneStepElevatedQ point.epsilon⁻¹ (source.Q q)).eval
            (externalRoot q g) =
        -oneStepElevatedC point.epsilon⁻¹ source.C0 := by
    filter_upwards [hnormalized] with q hq
    intro g
    have hnormalizedZero :
        (oneStepNormalizedElevatedP point.epsilon⁻¹ (source.P q) *
          oneStepNormalizedElevatedQ point.epsilon⁻¹ (source.Q q) -
          C ((-1 : ℝ) * source.C0)).eval (externalRoot q g) = 0 := by
      simpa [analyticParameterizedSheetResidual,
        spectralNormalizedElevatedEvalP,
        spectralNormalizedElevatedEvalQ,
        externalRoot, spectralDisplacedElevatedExternalRoot] using hq g
    have hactualZero :=
      (oneStepNormalizedElevated_sheet_eval_eq_zero_iff
        (C0 := source.C0) (sheet := (-1 : ℝ))
        (t := externalRoot q g) hR hRone (source.P q) (source.Q q)).mp
        hnormalizedZero
    apply sub_eq_zero.mp
    simpa only [eval_sub, eval_mul, eval_C, neg_mul, one_mul] using
      hactualZero
  have hexternalInjective : ∀ᶠ q in nhds point.parameter,
      Function.Injective (externalRoot q) := by
    simpa [externalRoot, spectralDisplacedElevatedExternalRoot] using
      (analyticParameterizedSheetRootFamily_eventually_injective
        (C0 := source.C0) (sheet := (-1 : ℝ)) hP hQ
        point.external_normalized_product_simple
        point.external_root_injective)
  have hcross : ∀ᶠ q in nhds point.parameter, ∀ i g,
      equality.root q i ≠ externalRoot q g := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro g
    let eqProj : (Fin (2 * (r + 1)) → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    let extProj : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) g
    have heqAnalytic : AnalyticAt ℝ (fun q ↦ equality.root q i)
        point.parameter := by
      change AnalyticAt ℝ (eqProj ∘ equality.root) point.parameter
      exact (eqProj.analyticAt (equality.root point.parameter)).comp
        equality.root_analyticAt
    have hextAnalytic : AnalyticAt ℝ (fun q ↦ externalRoot q g)
        point.parameter := by
      change AnalyticAt ℝ (extProj ∘ externalRoot) point.parameter
      exact (extProj.analyticAt (externalRoot point.parameter)).comp
        hexternalAnalytic
    have hbaseNe : equality.root point.parameter i ≠
        externalRoot point.parameter g := by
      rw [equality.root_at_parameter, hexternalBase]
      exact point.successor_external_ne i g
    have hdiffBase : equality.root point.parameter i -
        externalRoot point.parameter g ≠ 0 := sub_ne_zero.mpr hbaseNe
    filter_upwards [(heqAnalytic.sub hextAnalytic).continuousAt.eventually_ne
      hdiffBase] with q hq
    exact sub_ne_zero.mp hq
  exact
    { toSpectralDisplacedAnalyticRootGerm := equality
      externalRoot := externalRoot
      externalRoot_analyticAt := hexternalAnalytic
      externalRoot_at_parameter := hexternalBase
      external_recovery_ne_at_parameter := by
        intro g
        rw [hexternalBase]
        exact point.external_recovery_ne g
      external_sheet_eventually := hexternalSheet
      externalRoot_injective_eventually := hexternalInjective
      equality_external_ne_eventually := hcross }

end

end ProofProject
