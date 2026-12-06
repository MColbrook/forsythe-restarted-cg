module

public import ProofProject.SpectralDisplacedCriticalSimilarity

@[expose] public section


/-!
# Analyticity of the displaced theta invariants

The normalized positive-elevation theta matrix is spectrally equivalent to
the successor matrix, but its entries use a projective row scale.
This file proves analyticity directly for the matrix, using the
actual critical-map derivative and the analytic scalar coefficients. It
then exposes the reduced trace and constant coefficient used by the Hopf
package.
-/

namespace ProofProject

noncomputable section

open Filter Matrix
open scoped BigOperators

set_option maxHeartbeats 6000000

namespace SpectralDisplacedAnalyticFullRootGerm

theorem criticalCurve_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point) :
    AnalyticAt ℝ germ.criticalCurve point.parameter := by
  change AnalyticAt ℝ
    (point.critical ∘ fun q : ℝ ↦ (q, point.epsilon)) point.parameter
  exact point.critical_analyticAt_at_point.comp
    (f := fun q : ℝ ↦ (q, point.epsilon))
    (analyticAt_id.prod analyticAt_const)

/-- Every entry of the amplitude-column-scaled actual critical derivative is
analytic along the displaced critical curve. -/
theorem actualScaledCriticalJacobian_entry_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (i j : Fin 3) :
    AnalyticAt ℝ (fun q ↦ germ.actualScaledCriticalJacobian q i j)
      point.parameter := by
  let base : ℝ × SpectralCriticalVariable :=
    (point.parameter, germ.criticalCurve point.parameter)
  let graph : ℝ → ℝ × SpectralCriticalVariable :=
    fun q ↦ (q, germ.criticalCurve q)
  let direction : SpectralCriticalVariable := Pi.single j 1
  have hgraph : AnalyticAt ℝ graph point.parameter :=
    analyticAt_id.prod germ.criticalCurve_analyticAt
  have hfderiv : AnalyticAt ℝ (fderiv ℝ germ.actualCriticalMapAt) base :=
    germ.actualCriticalMapAt_analyticAt.fderiv
  have hentry : AnalyticAt ℝ
      (fun q ↦ fderiv ℝ germ.actualCriticalMapAt (graph q)
        ((0 : ℝ), direction) i) point.parameter := by
    -- Evaluation at a fixed direction and output coordinate is continuous
    -- linear in the Fréchet derivative.
    let evDirection :
        ((ℝ × SpectralCriticalVariable →L[ℝ]
            SpectralCriticalVariable) →L[ℝ]
          SpectralCriticalVariable) :=
      ContinuousLinearMap.apply ℝ SpectralCriticalVariable
        ((0 : ℝ), direction)
    let evCoordinate :
        (SpectralCriticalVariable →L[ℝ] ℝ) :=
      ContinuousLinearMap.proj (R := ℝ) i
    have hderivGraph : AnalyticAt ℝ
        (fderiv ℝ germ.actualCriticalMapAt ∘ graph) point.parameter :=
      hfderiv.comp_of_eq hgraph (by simp [graph, base])
    have h := ((evCoordinate ∘L evDirection).analyticAt _).comp hderivGraph
    convert h using 1
    funext q
    rfl
  have hamp : AnalyticAt ℝ
      (fun q ↦ ![(1 : ℝ), germ.criticalCurve q 1,
        germ.criticalCurve q 2] j) point.parameter := by
    fin_cases j
    · exact analyticAt_const
    · exact (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).analyticAt _
        |>.comp germ.criticalCurve_analyticAt
    · exact (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).analyticAt _
        |>.comp germ.criticalCurve_analyticAt
  change AnalyticAt ℝ
    (fun q ↦ fderiv ℝ germ.actualCriticalMapAt
      (q, germ.criticalCurve q) ((0 : ℝ), Pi.single j 1) i *
        ![(1 : ℝ), germ.criticalCurve q 1, germ.criticalCurve q 2] j)
      point.parameter
  exact hentry.mul hamp

/-- The raw coefficient Jacobian agrees with the actual analytic Jacobian as
a germ, so its entries are analytic without separately differentiating the
derived `pLinear` and `qLinear` formulas. -/
theorem rawScaledCriticalJacobian_entry_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (i j : Fin 3) :
    AnalyticAt ℝ
      (fun q ↦ germ.rawScaledCriticalJacobian beta qTwo q i j)
      point.parameter := by
  have hcurve : AnalyticAt ℝ germ.criticalCurve point.parameter :=
    germ.criticalCurve_analyticAt
  have hgraph : Tendsto (fun q ↦ (q, germ.criticalCurve q))
      (nhds point.parameter)
      (nhds (point.parameter, germ.criticalCurve point.parameter)) :=
    tendsto_id.prodMk_nhds hcurve.continuousAt
  have hactualNear := hgraph.eventually
    germ.actualCriticalMapAt_analyticAt.eventually_analyticAt
  have hqa : Tendsto (fun q ↦ (q, germ.recovery q))
      (nhds point.parameter)
      (nhds (point.parameter, germ.recovery point.parameter)) :=
    tendsto_id.prodMk_nhds germ.recovery_analyticAt.continuousAt
  have htangent : ∀ᶠ q in nhds point.parameter,
      ∀ g : Fin 2, ∀ k : Fin ((r + 1) - 1),
        DifferentiableAt ℝ (fun a ↦ germ.tangent q a g k)
          (germ.recovery q) := by
    rw [Filter.eventually_all]
    intro g
    rw [Filter.eventually_all]
    intro k
    have hnear := hqa.eventually
      (germ.tangent_analyticAt_joint g k).eventually_analyticAt
    filter_upwards [hnear] with q hnear
    have hinsert : AnalyticAt ℝ (fun a : ℝ ↦ (q, a))
        (germ.recovery q) := analyticAt_const.prod analyticAt_id
    change DifferentiableAt ℝ
      ((fun qa : ℝ × ℝ ↦ germ.tangent qa.1 qa.2 g k) ∘
        fun a : ℝ ↦ (q, a)) (germ.recovery q)
    exact (hnear.comp hinsert).differentiableAt
  have heq :
      (fun q ↦ germ.actualScaledCriticalJacobian q i j) =ᶠ[nhds point.parameter]
        fun q ↦ germ.rawScaledCriticalJacobian beta qTwo q i j := by
    filter_upwards [hactualNear, htangent] with q hactual htangent
    exact congrFun (congrFun
      (germ.actualScaledCriticalJacobian_eq_rawScaledCriticalJacobian
        beta qTwo q hactual.differentiableAt htangent) i) j
  exact (germ.actualScaledCriticalJacobian_entry_analyticAt i j).congr heq

/-- Reduced trace of the displaced theta matrix. -/
def rawCriticalThetaReducedTrace
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (q : ℝ) : ℝ :=
  let M := germ.rawCriticalThetaMatrix beta qTwo q
  M 0 0 + M 1 1 + M 2 2 - 2

/-- Constant coefficient of the displaced theta quadratic. -/
def rawCriticalThetaConstant
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (q : ℝ) : ℝ :=
  (germ.rawCriticalThetaMatrix beta qTwo q).det / 2

/-- Every entry of the displaced theta matrix is analytic at the
selected parameter. -/
theorem rawCriticalThetaMatrix_entry_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (i j : Fin 3) :
    AnalyticAt ℝ (fun q ↦ germ.rawCriticalThetaMatrix beta qTwo q i j)
      point.parameter := by
  let data := germ.rawLeadingData beta qTwo
  let qa : ℝ → ℝ × ℝ := fun q ↦ (q, germ.recovery q)
  have hqa : AnalyticAt ℝ qa point.parameter :=
    analyticAt_id.prod germ.recovery_analyticAt
  have hqaBase : qa point.parameter =
      (point.parameter, germ.recovery point.parameter) := rfl
  have hcoeff := germ.leadingCoefficients_analyticAt
  have hkappa : AnalyticAt ℝ data.kappa point.parameter := by
    change AnalyticAt ℝ
      ((fun qa : ℝ × ℝ ↦ 2 *
        (scalarHopfDelta germ.coreRoot qa.1).eval qa.2 /
          germ.elevatedC0) ∘ qa) point.parameter
    exact hcoeff.kappa.comp_of_eq hqa hqaBase
  have hell (g : Fin 2) : AnalyticAt ℝ
      (fun q ↦ data.ell q g) point.parameter := by
    change AnalyticAt ℝ
      ((fun qa : ℝ × ℝ ↦ scalarHopfEll germ.coreRoot
        germ.externalRoot germ.elevatedC0 qa.1 qa.2 g) ∘ qa)
        point.parameter
    exact (hcoeff.ell g).comp_of_eq hqa hqaBase
  fin_cases j
  · have h :=
      ((hkappa.mul
        (germ.rawScaledCriticalJacobian_entry_analyticAt beta qTwo i 0)).add
      ((hell 0).mul
        (germ.rawScaledCriticalJacobian_entry_analyticAt beta qTwo i 1))).add
      ((hell 1).mul
        (germ.rawScaledCriticalJacobian_entry_analyticAt beta qTwo i 2))
    exact h.congr (Filter.Eventually.of_forall fun q ↦ by
      have heq := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i 0)
        (germ.rawCriticalThetaMatrix_eq_columnTransform beta qTwo q)
      simpa [data] using heq.symm)
  · exact (germ.rawScaledCriticalJacobian_entry_analyticAt beta qTwo i 1).congr
      (Filter.Eventually.of_forall fun q ↦ by
        have heq := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i 1)
          (germ.rawCriticalThetaMatrix_eq_columnTransform beta qTwo q)
        simpa [data] using heq.symm)
  · exact (germ.rawScaledCriticalJacobian_entry_analyticAt beta qTwo i 2).congr
      (Filter.Eventually.of_forall fun q ↦ by
        have heq := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i 2)
          (germ.rawCriticalThetaMatrix_eq_columnTransform beta qTwo q)
        simpa [data] using heq.symm)

theorem rawCriticalThetaInvariants_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ) :
    AnalyticAt ℝ (germ.rawCriticalThetaReducedTrace beta qTwo)
        point.parameter ∧
      AnalyticAt ℝ (germ.rawCriticalThetaConstant beta qTwo)
        point.parameter := by
  have hM (i j : Fin 3) :=
    germ.rawCriticalThetaMatrix_entry_analyticAt beta qTwo i j
  have htrace : AnalyticAt ℝ
      (germ.rawCriticalThetaReducedTrace beta qTwo) point.parameter := by
    exact (((hM 0 0).add (hM 1 1)).add (hM 2 2)).sub analyticAt_const
  have hdet : AnalyticAt ℝ
      (fun q ↦ (germ.rawCriticalThetaMatrix beta qTwo q).det)
      point.parameter := by
    simp only [Matrix.det_apply']
    apply Finset.univ.analyticAt_fun_sum
    intro sigma _
    exact analyticAt_const.mul
      (Finset.univ.analyticAt_fun_prod fun i _ ↦ hM (sigma i) i)
  exact ⟨htrace, hdet.div analyticAt_const (by norm_num)⟩

/-- The theta matrix has the universal eigenvector whenever the
successor normal and rate balances hold. -/
theorem rawCriticalThetaMatrix_mulVec_universal_of_balances
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (q : ℝ)
    (hnormal : ∑ g : Fin 2, germ.amplitude q g *
      scalarHopfNormalCoeff germ.elevatedP germ.elevatedQ
        germ.externalRoot q (germ.recovery q) g = 0)
    (hrate : ∀ h : Fin 2, ∑ g : Fin 2, germ.amplitude q g *
      scalarHopfDApply source.restart_succ_ge_two germ.coreRoot
        germ.externalRoot germ.elevatedC0 q h
        (germ.tangent q (germ.recovery q) g) = 2) :
    (germ.rawCriticalThetaMatrix beta qTwo q).mulVec
        spectralCriticalUniversalThetaVector =
      (2 : ℝ) • spectralCriticalUniversalThetaVector := by
  let data := germ.rawLeadingData beta qTwo
  have hnormal' : data.weightedNormal q 0 +
      data.weightedNormal q 1 = 0 := by
    simpa [data, rawLeadingData,
      SpectralDisplacedAnalyticFullRootGerm.leadingGerm,
      SpectralRawLeadingData.weightedNormal,
      Fin.sum_univ_two] using hnormal
  have hrate' (h : Fin 2) :
      (∑ j : Fin ((r + 1) - 1), data.dLinear q h j *
          data.weightedTangent q j 0) +
        (∑ j : Fin ((r + 1) - 1), data.dLinear q h j *
          data.weightedTangent q j 1) = 2 := by
    rw [data.dLinear_mul_weightedTangent q h 0,
      data.dLinear_mul_weightedTangent q h 1]
    simpa [data, rawLeadingData,
      SpectralDisplacedAnalyticFullRootGerm.leadingGerm,
      Fin.sum_univ_two] using hrate h
  funext i
  fin_cases i
  · simpa [rawCriticalThetaMatrix,
      spectralGenericCriticalThetaMatrix,
      spectralCriticalUniversalThetaVector, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three] using hnormal'
  · simpa [rawCriticalThetaMatrix,
      spectralGenericCriticalThetaMatrix,
      spectralCriticalUniversalThetaVector, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three] using hrate' 0
  · simpa [rawCriticalThetaMatrix,
      spectralGenericCriticalThetaMatrix,
      spectralCriticalUniversalThetaVector, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three] using hrate' 1

/-- The theta characteristic has its universal factor and exactly the
reduced trace and constant. -/
theorem rawCriticalThetaMatrix_charpoly_of_balances
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (q : ℝ)
    (hnormal : ∑ g : Fin 2, germ.amplitude q g *
      scalarHopfNormalCoeff germ.elevatedP germ.elevatedQ
        germ.externalRoot q (germ.recovery q) g = 0)
    (hrate : ∀ h : Fin 2, ∑ g : Fin 2, germ.amplitude q g *
      scalarHopfDApply source.restart_succ_ge_two germ.coreRoot
        germ.externalRoot germ.elevatedC0 q h
        (germ.tangent q (germ.recovery q) g) = 2) :
    (germ.rawCriticalThetaMatrix beta qTwo q).charpoly =
      (Polynomial.X - Polynomial.C 2) *
        (Polynomial.X ^ 2 -
          Polynomial.C (germ.rawCriticalThetaReducedTrace beta qTwo q) *
            Polynomial.X +
          Polynomial.C (germ.rawCriticalThetaConstant beta qTwo q)) := by
  let M := germ.rawCriticalThetaMatrix beta qTwo q
  have hmul : M.mulVec spectralCriticalUniversalThetaVector =
      (2 : ℝ) • spectralCriticalUniversalThetaVector := by
    exact germ.rawCriticalThetaMatrix_mulVec_universal_of_balances
      beta qTwo q hnormal hrate
  have hzeroColumn : M 0 1 + M 0 2 = 0 := by
    have hentry := congrFun hmul (0 : Fin 3)
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      spectralCriticalUniversalThetaVector] using hentry
  have honeColumn : M 1 1 + M 1 2 = 2 := by
    have hentry := congrFun hmul (1 : Fin 3)
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      spectralCriticalUniversalThetaVector] using hentry
  have htwoColumn : M 2 1 + M 2 2 = 2 := by
    have hentry := congrFun hmul (2 : Fin 3)
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      spectralCriticalUniversalThetaVector] using hentry
  simpa [M, rawCriticalThetaReducedTrace,
    rawCriticalThetaConstant] using
      finThree_charpoly_eq_universal_mul_reduced
        M hzeroColumn honeColumn htwoColumn

/-- Diagonal similarity identifies the normalized reduced trace with the
reduced trace along the displaced critical branch. -/
theorem normalizedThetaReducedTrace_eventuallyEq_raw
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ) :
    (fun q ↦ spectralParametricCriticalThetaReducedTrace
        (spectralParametricNormalizedTangentJetCarrier source)
        ((q, point.epsilon), germ.criticalCurve q)) =ᶠ[nhds point.parameter]
      germ.rawCriticalThetaReducedTrace beta qTwo := by
  have hsimilarity :=
    germ.normalizedCriticalThetaMatrix_eventuallyEq_diagonal_conj_raw
      beta qTwo
  filter_upwards [hsimilarity] with q hsimilarity
  have htrace := trace_eq_of_positiveThetaScale_conj point.epsilon
    point.epsilon_pos.ne'
    (germ.rawCriticalThetaMatrix beta qTwo q)
    (spectralParametricCriticalThetaMatrix
      (spectralParametricNormalizedTangentJetCarrier source)
      ((q, point.epsilon), germ.criticalCurve q)) hsimilarity
  simpa [spectralParametricCriticalThetaReducedTrace,
    rawCriticalThetaReducedTrace, Matrix.trace, Fin.sum_univ_three]
    using congrArg (fun x : ℝ ↦ x - 2) htrace

/-- Diagonal similarity also identifies the normalized quadratic constant
coefficient with the one. -/
theorem normalizedThetaConstant_eventuallyEq_raw
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ) :
    (fun q ↦ spectralParametricCriticalThetaConstant
        (spectralParametricNormalizedTangentJetCarrier source)
        ((q, point.epsilon), germ.criticalCurve q)) =ᶠ[nhds point.parameter]
      germ.rawCriticalThetaConstant beta qTwo := by
  have hsimilarity :=
    germ.normalizedCriticalThetaMatrix_eventuallyEq_diagonal_conj_raw
      beta qTwo
  filter_upwards [hsimilarity] with q hsimilarity
  have hdet := det_eq_of_positiveThetaScale_conj point.epsilon
    point.epsilon_pos.ne'
    (germ.rawCriticalThetaMatrix beta qTwo q)
    (spectralParametricCriticalThetaMatrix
      (spectralParametricNormalizedTangentJetCarrier source)
      ((q, point.epsilon), germ.criticalCurve q)) hsimilarity
  simpa [spectralParametricCriticalThetaConstant,
    rawCriticalThetaConstant] using congrArg (fun x : ℝ ↦ x / 2) hdet

/-- Consequently the actual normalized Hopf functional is the raw
theta functional as a parameter germ. -/
theorem normalizedHopfFunctional_eventuallyEq_raw
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ) :
    (fun q ↦ spectralParametricCriticalHopfFunctional
        (spectralParametricNormalizedTangentJetCarrier source)
        ((q, point.epsilon), germ.criticalCurve q)) =ᶠ[nhds point.parameter]
      fun q ↦ scalarHopfFunctionalFromTheta
        (germ.rawCriticalThetaReducedTrace beta qTwo q)
        (germ.rawCriticalThetaConstant beta qTwo q) := by
  filter_upwards [germ.normalizedThetaReducedTrace_eventuallyEq_raw beta qTwo,
    germ.normalizedThetaConstant_eventuallyEq_raw beta qTwo] with q ht hc
  simp only [spectralParametricCriticalHopfFunctional,
    spectralParametricCriticalThetaDiscriminant,
    scalarHopfFunctionalFromTheta, scalarHopfThetaDiscriminant]
  rw [ht, hc]

end SpectralDisplacedAnalyticFullRootGerm

end

end ProofProject
