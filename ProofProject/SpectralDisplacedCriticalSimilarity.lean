module

public import ProofProject.SpectralDisplacedCriticalDerivative

@[expose] public section


/-!
# Positive-scale similarity of the displaced critical theta matrix

The normalized positive-elevation critical system uses a projective row
normalization. The induced theta matrix is not entrywise equal to the
successor theta matrix. It is diagonally similar, with the two
rate coordinates scaled by `-epsilon⁻¹`. This file retains that conjugacy
explicitly before deriving its spectral consequences.
-/

namespace ProofProject

noncomputable section

open Filter Matrix Polynomial
open scoped BigOperators

set_option maxHeartbeats 6000000

namespace SpectralDisplacedAnalyticFullRootGerm

theorem normalizedKappa_eq_neg_inv_mul_raw_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ) :
    (fun q ↦ spectralParametricNormalizedKappa source
        ((q, germ.recovery q), point.epsilon)) =ᶠ[nhds point.parameter]
      fun q ↦ -point.epsilon⁻¹ *
        (germ.rawLeadingData beta qTwo).kappa q := by
  have hcore := germ.coreRoot_eventuallyEq_literalFull
  filter_upwards [hcore] with q hcore
  have hdelta :=
    spectralParametricNormalizedDeltaValue_eq_literalFullDelta
      source q (germ.recovery q) point.epsilon (germ.recovery q)
        point.epsilon_pos.ne' (by linarith [point.epsilon_pos])
  rw [← hcore] at hdelta
  rw [show spectralParametricNormalizedKappa source
      ((q, germ.recovery q), point.epsilon) =
      2 * spectralParametricNormalizedDeltaValue source
          ((q, germ.recovery q), point.epsilon) (germ.recovery q) /
        source.C0 by rfl,
    hdelta]
  simp only [SpectralRawLeadingData.kappa, rawLeadingData,
    SpectralDisplacedAnalyticFullRootGerm.leadingGerm]
  have hdeltaEq :
      (scalarHopfDelta (fun _ : ℝ ↦ germ.coreRoot q) 0).eval
          (germ.recovery q) =
        (scalarHopfDelta germ.coreRoot q).eval (germ.recovery q) := by
    simp [scalarHopfDelta]
  rw [hdeltaEq]
  have hcoeff :
      (2 / source.C0) * (-(point.epsilon / (1 + point.epsilon))) =
        -point.epsilon⁻¹ * (2 / germ.elevatedC0) := by
    unfold SpectralDisplacedAnalyticFullRootGerm.elevatedC0
      oneStepElevatedC
    field_simp [point.epsilon_pos.ne', source.C0_pos.ne']
  calc
    2 * (-(point.epsilon / (1 + point.epsilon)) *
          (scalarHopfDelta germ.coreRoot q).eval (germ.recovery q)) /
        source.C0 =
      ((2 / source.C0) * (-(point.epsilon / (1 + point.epsilon)))) *
        (scalarHopfDelta germ.coreRoot q).eval (germ.recovery q) := by ring
    _ = (-point.epsilon⁻¹ * (2 / germ.elevatedC0)) *
        (scalarHopfDelta germ.coreRoot q).eval (germ.recovery q) := by
      rw [hcoeff]
    _ = -point.epsilon⁻¹ *
        (2 * (scalarHopfDelta germ.coreRoot q).eval (germ.recovery q) /
          germ.elevatedC0) := by ring

theorem normalizedEll_eq_neg_inv_mul_raw_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (h : Fin 2) :
    (fun q ↦ spectralParametricNormalizedEll source
        ((q, germ.recovery q), point.epsilon) h) =ᶠ[nhds point.parameter]
      fun q ↦ -point.epsilon⁻¹ *
        (germ.rawLeadingData beta qTwo).ell q h := by
  have hcore := germ.coreRoot_eventuallyEq_literalFull
  have hext := germ.externalRoot_eventuallyEq_parametric h
  filter_upwards [hcore, hext] with q hcore hext
  let a := germ.recovery q
  let x := germ.externalRoot q h
  have hdeltaA :=
    spectralParametricNormalizedDeltaValue_eq_literalFullDelta
      source q a point.epsilon a point.epsilon_pos.ne'
        (by linarith [point.epsilon_pos])
  have hdeltaX :=
    spectralParametricNormalizedDeltaValue_eq_literalFullDelta
      source q a point.epsilon x point.epsilon_pos.ne'
        (by linarith [point.epsilon_pos])
  rw [← hcore] at hdeltaA hdeltaX
  unfold spectralParametricNormalizedEll
  dsimp only
  rw [← hext, hdeltaX, hdeltaA]
  simp only [SpectralRawLeadingData.ell, rawLeadingData,
    SpectralDisplacedAnalyticFullRootGerm.leadingGerm]
  have hdeltaXEq :
      (scalarHopfDelta (fun _ : ℝ ↦ germ.coreRoot q) 0).eval x =
        (scalarHopfDelta germ.coreRoot q).eval x := by
    simp [scalarHopfDelta]
  have hdeltaAEq :
      (scalarHopfDelta (fun _ : ℝ ↦ germ.coreRoot q) 0).eval a =
        (scalarHopfDelta germ.coreRoot q).eval a := by
    simp [scalarHopfDelta]
  rw [hdeltaXEq, hdeltaAEq]
  have hcoeff :
      (-2 / source.C0) * (-(point.epsilon / (1 + point.epsilon))) =
        -point.epsilon⁻¹ * (-2 / germ.elevatedC0) := by
    unfold SpectralDisplacedAnalyticFullRootGerm.elevatedC0
      oneStepElevatedC
    field_simp [point.epsilon_pos.ne', source.C0_pos.ne']
  unfold scalarHopfEll
  dsimp only [a, x]
  calc
    (-2 / source.C0) *
          (-(point.epsilon / (1 + point.epsilon)) *
              (scalarHopfDelta germ.coreRoot q).eval (germ.externalRoot q h) -
            -(point.epsilon / (1 + point.epsilon)) *
              (scalarHopfDelta germ.coreRoot q).eval (germ.recovery q)) /
        (germ.externalRoot q h - germ.recovery q) =
      ((-2 / source.C0) * (-(point.epsilon / (1 + point.epsilon)))) *
          ((scalarHopfDelta germ.coreRoot q).eval (germ.externalRoot q h) -
            (scalarHopfDelta germ.coreRoot q).eval (germ.recovery q)) /
        (germ.externalRoot q h - germ.recovery q) := by ring
    _ = (-point.epsilon⁻¹ * (-2 / germ.elevatedC0)) *
          ((scalarHopfDelta germ.coreRoot q).eval (germ.externalRoot q h) -
            (scalarHopfDelta germ.coreRoot q).eval (germ.recovery q)) /
        (germ.externalRoot q h - germ.recovery q) := by rw [hcoeff]
    _ = -point.epsilon⁻¹ *
        ((-2 / germ.elevatedC0) *
          ((scalarHopfDelta germ.coreRoot q).eval (germ.externalRoot q h) -
            (scalarHopfDelta germ.coreRoot q).eval (germ.recovery q)) /
          (germ.externalRoot q h - germ.recovery q)) := by ring

/-- Raw theta matrix assembled from the displaced data. -/
def rawCriticalThetaMatrix
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (q : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let data := germ.rawLeadingData beta qTwo
  spectralGenericCriticalThetaMatrix
    (data.kappa q) (data.pLinear q) (data.qLinear q)
    (data.weightedNormal q) (data.weightedTangent q)
    (data.ell q) (data.dLinear q)

theorem rawCriticalThetaMatrix_eq_columnTransform
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (q : ℝ) :
    germ.rawCriticalThetaMatrix beta qTwo q =
      let Jc := germ.rawScaledCriticalJacobian beta qTwo q
      let data := germ.rawLeadingData beta qTwo
      fun i j ↦ ![data.kappa q * Jc i 0 + data.ell q 0 * Jc i 1 +
          data.ell q 1 * Jc i 2, Jc i 1, Jc i 2] j := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rawCriticalThetaMatrix, rawScaledCriticalJacobian,
      spectralGenericCriticalThetaMatrix] <;> ring

/-- Diagonal change of theta coordinates from to normalized scale. -/
def positiveThetaScale (epsilon : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, 0, 0], ![0, -epsilon⁻¹, 0], ![0, 0, -epsilon⁻¹]]

/-- Explicit inverse diagonal scale. -/
def positiveThetaScaleInv (epsilon : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, 0, 0], ![0, -epsilon, 0], ![0, 0, -epsilon]]

theorem positiveThetaScaleInv_mul_positiveThetaScale
    {epsilon : ℝ} (hepsilon : epsilon ≠ 0) :
  positiveThetaScaleInv epsilon * positiveThetaScale epsilon = 1 := by
  ext i j
  change (∑ k : Fin 3, positiveThetaScaleInv epsilon i k *
    positiveThetaScale epsilon k j) = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
  fin_cases i <;> fin_cases j <;>
    simp [positiveThetaScaleInv, positiveThetaScale,
      Fin.sum_univ_three, hepsilon]

theorem positiveThetaScale_mul_positiveThetaScaleInv
    {epsilon : ℝ} (hepsilon : epsilon ≠ 0) :
  positiveThetaScale epsilon * positiveThetaScaleInv epsilon = 1 := by
  ext i j
  change (∑ k : Fin 3, positiveThetaScale epsilon i k *
    positiveThetaScaleInv epsilon k j) = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
  fin_cases i <;> fin_cases j <;>
    simp [positiveThetaScaleInv, positiveThetaScale,
      Fin.sum_univ_three, hepsilon]

private theorem fderiv_prod_slice_eq_comp_inr_displaced
    {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P × E → F) (p : P) (x : E)
    (hf : DifferentiableAt ℝ f (p, x)) :
    fderiv ℝ (fun y ↦ f (p, y)) x =
      fderiv ℝ f (p, x) ∘L ContinuousLinearMap.inr ℝ P E := by
  have hinsert : HasFDerivAt (fun y : E ↦ (p, y))
      (ContinuousLinearMap.inr ℝ P E) x :=
    (hasFDerivAt_const (x := x) (c := p)).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) x)
  exact (hf.hasFDerivAt.comp x hinsert).fderiv

/-- The fixed-positive-elevation normalized critical partial is the critical partial followed by the exact normal-row scaling. -/
theorem normalizedCriticalPartial_eventuallyEq_rowScale_actual
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point) :
    ∀ᶠ q in nhds point.parameter,
      spectralParametricCriticalPartial
          (spectralParametricNormalizedTangentJetCarrier source)
          ((q, point.epsilon), germ.criticalCurve q) =
        spectralPositiveScaleCriticalRowCLM point.epsilon ∘L
          (fderiv ℝ germ.actualCriticalMapAt
              (q, germ.criticalCurve q) ∘L
            ContinuousLinearMap.inr ℝ ℝ SpectralCriticalVariable) := by
  let carrier := spectralParametricNormalizedTangentJetCarrier source
  let F := spectralNormalizedCriticalMap carrier
  let G : ℝ × SpectralCriticalVariable →
      SpectralCriticalVariable :=
    fun z ↦ F ((z.1, point.epsilon), z.2)
  let H := germ.actualCriticalMapAt
  let R : ℝ × SpectralCriticalVariable →
      SpectralCriticalVariable :=
    fun z ↦ spectralPositiveScaleCriticalRowCLM point.epsilon (H z)
  let baseJoint : ℝ × SpectralCriticalVariable :=
    (point.parameter, germ.criticalCurve point.parameter)
  let baseFull : (ℝ × ℝ) × SpectralCriticalVariable :=
    ((point.parameter, point.epsilon), germ.criticalCurve point.parameter)
  have hcurve : AnalyticAt ℝ germ.criticalCurve point.parameter := by
    change AnalyticAt ℝ
      (point.critical ∘ fun q : ℝ ↦ (q, point.epsilon)) point.parameter
    exact point.critical_analyticAt_at_point.comp
      (f := fun q : ℝ ↦ (q, point.epsilon))
      (analyticAt_id.prod analyticAt_const)
  have hgraphJoint : Tendsto
      (fun q ↦ (q, germ.criticalCurve q)) (nhds point.parameter)
      (nhds baseJoint) := by
    simpa [baseJoint] using tendsto_id.prodMk_nhds hcurve.continuousAt
  have hgraphFull : Tendsto
      (fun q ↦ ((q, point.epsilon), germ.criticalCurve q))
      (nhds point.parameter) (nhds baseFull) := by
    have hqe : Tendsto (fun q : ℝ ↦ (q, point.epsilon))
        (nhds point.parameter) (nhds (point.parameter, point.epsilon)) :=
      tendsto_id.prodMk_nhds continuousAt_const
    simpa [baseFull] using hqe.prodMk_nhds hcurve.continuousAt
  have hFanalytic : AnalyticAt ℝ F baseFull := by
    change AnalyticAt ℝ
      (spectralNormalizedCriticalMap
        (spectralParametricNormalizedTangentJetCarrier source))
      ((point.parameter, point.epsilon),
        point.critical (point.parameter, point.epsilon))
    exact point.normalized_criticalMap_analyticAt_at_point
  have hinsertAnalytic : AnalyticAt ℝ
      (fun z : ℝ × SpectralCriticalVariable ↦
        ((z.1, point.epsilon), z.2)) baseJoint :=
    (analyticAt_fst.prod analyticAt_const).prod analyticAt_snd
  have hGanalytic : AnalyticAt ℝ G baseJoint := by
    change AnalyticAt ℝ
      (F ∘ fun z : ℝ × SpectralCriticalVariable ↦
        ((z.1, point.epsilon), z.2)) baseJoint
    exact hFanalytic.comp_of_eq hinsertAnalytic (by
      simp [baseJoint, baseFull])
  have hHanalytic : AnalyticAt ℝ H baseJoint := by
    simpa [H, baseJoint] using germ.actualCriticalMapAt_analyticAt
  have hRanalytic : AnalyticAt ℝ R baseJoint := by
    change AnalyticAt ℝ
      (spectralPositiveScaleCriticalRowCLM point.epsilon ∘ H)
        baseJoint
    exact (spectralPositiveScaleCriticalRowCLM point.epsilon
      |>.analyticAt _).comp hHanalytic
  have hGRgerm : G =ᶠ[nhds baseJoint] R := by
    simpa [G, F, H, R, carrier, baseJoint] using
      germ.normalizedCriticalMap_eventuallyEq_rowScale_actual
  have hderivGerm : fderiv ℝ G =ᶠ[nhds baseJoint] fderiv ℝ R :=
    hGRgerm.fderiv
  have hFAt := hgraphFull.eventually hFanalytic.eventually_analyticAt
  have hGAt := hgraphJoint.eventually hGanalytic.eventually_analyticAt
  have hHAt := hgraphJoint.eventually hHanalytic.eventually_analyticAt
  have hRAt := hgraphJoint.eventually hRanalytic.eventually_analyticAt
  have hderivAt := hgraphJoint.eventually hderivGerm
  filter_upwards [hFAt, hGAt, hHAt, hRAt, hderivAt] with q
      hFAt hGAt hHAt hRAt hderivAt
  let x := germ.criticalCurve q
  have hFSlice := fderiv_prod_slice_eq_comp_inr_displaced
    F (q, point.epsilon) x hFAt.differentiableAt
  have hGSlice := fderiv_prod_slice_eq_comp_inr_displaced
    G q x hGAt.differentiableAt
  have hRSlice := fderiv_prod_slice_eq_comp_inr_displaced
    R q x hRAt.differentiableAt
  have hRfull : fderiv ℝ R (q, x) =
      spectralPositiveScaleCriticalRowCLM point.epsilon ∘L
        fderiv ℝ H (q, x) := by
    have hcomp := (spectralPositiveScaleCriticalRowCLM point.epsilon
      |>.hasFDerivAt).comp (q, x) hHAt.differentiableAt.hasFDerivAt
    change fderiv ℝ
        (spectralPositiveScaleCriticalRowCLM point.epsilon ∘ H)
          (q, x) =
      spectralPositiveScaleCriticalRowCLM point.epsilon ∘L
        fderiv ℝ H (q, x)
    exact hcomp.fderiv
  calc
    spectralParametricCriticalPartial carrier
        ((q, point.epsilon), x) =
      fderiv ℝ (fun y ↦ F ((q, point.epsilon), y)) x := hFSlice.symm
    _ = fderiv ℝ (fun y ↦ G (q, y)) x := by rfl
    _ = fderiv ℝ G (q, x) ∘L
        ContinuousLinearMap.inr ℝ ℝ SpectralCriticalVariable := hGSlice
    _ = fderiv ℝ R (q, x) ∘L
        ContinuousLinearMap.inr ℝ ℝ SpectralCriticalVariable := by
      rw [hderivAt]
    _ = (spectralPositiveScaleCriticalRowCLM point.epsilon ∘L
          fderiv ℝ H (q, x)) ∘L
        ContinuousLinearMap.inr ℝ ℝ SpectralCriticalVariable := by
      rw [hRfull]
    _ = spectralPositiveScaleCriticalRowCLM point.epsilon ∘L
        (fderiv ℝ H (q, x) ∘L
          ContinuousLinearMap.inr ℝ ℝ SpectralCriticalVariable) := by
      ext v
      rfl

/-- Along the displaced critical curve, the normalized column-scaled
critical Jacobian is the raw Jacobian with only its first row
multiplied by `-epsilon`. -/
theorem normalizedScaledCriticalJacobian_eventuallyEq_rowScale_raw
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ) :
    (fun q ↦ spectralParametricScaledCriticalJacobian
        (spectralParametricNormalizedTangentJetCarrier source)
        ((q, point.epsilon), germ.criticalCurve q)) =ᶠ[nhds point.parameter]
      fun q ↦
        let J := germ.rawScaledCriticalJacobian beta qTwo q
        fun i j ↦ ![-point.epsilon * J 0 j, J 1 j, J 2 j] i := by
  have hpartial := germ.normalizedCriticalPartial_eventuallyEq_rowScale_actual
  have hcurve : AnalyticAt ℝ germ.criticalCurve point.parameter := by
    change AnalyticAt ℝ
      (point.critical ∘ fun q : ℝ ↦ (q, point.epsilon)) point.parameter
    exact point.critical_analyticAt_at_point.comp
      (f := fun q : ℝ ↦ (q, point.epsilon))
      (analyticAt_id.prod analyticAt_const)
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
      ∀ g : Fin 2, ∀ j : Fin ((r + 1) - 1),
        DifferentiableAt ℝ (fun a ↦ germ.tangent q a g j)
          (germ.recovery q) := by
    rw [Filter.eventually_all]
    intro g
    rw [Filter.eventually_all]
    intro j
    have hnear := hqa.eventually
      (germ.tangent_analyticAt_joint g j).eventually_analyticAt
    filter_upwards [hnear] with q hnear
    have hinsert : AnalyticAt ℝ (fun a : ℝ ↦ (q, a))
        (germ.recovery q) := analyticAt_const.prod analyticAt_id
    change DifferentiableAt ℝ
      ((fun qa : ℝ × ℝ ↦ germ.tangent qa.1 qa.2 g j) ∘
        fun a : ℝ ↦ (q, a)) (germ.recovery q)
    exact (hnear.comp hinsert).differentiableAt
  filter_upwards [hpartial, hactualNear, htangent] with q
      hpartial hactual htangent
  have hraw := germ.actualScaledCriticalJacobian_eq_rawScaledCriticalJacobian
    beta qTwo q hactual.differentiableAt htangent
  rw [← hraw]
  ext i j
  simp only [spectralParametricScaledCriticalJacobian]
  rw [hpartial]
  fin_cases i <;> fin_cases j <;>
    simp [actualScaledCriticalJacobian,
      spectralPositiveScaleCriticalRowCLM,
      ContinuousLinearMap.comp_apply] <;> ring

/-- Auditable positive-scale conjugacy: the normalized theta matrix is the
displaced theta matrix in the diagonal coordinate scale
`diag(1,-epsilon⁻¹,-epsilon⁻¹)`. -/
theorem normalizedCriticalThetaMatrix_eventuallyEq_diagonal_conj_raw
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ) :
    (fun q ↦ spectralParametricCriticalThetaMatrix
        (spectralParametricNormalizedTangentJetCarrier source)
        ((q, point.epsilon), germ.criticalCurve q)) =ᶠ[nhds point.parameter]
      fun q ↦
        (positiveThetaScale point.epsilon *
          germ.rawCriticalThetaMatrix beta qTwo q) *
            positiveThetaScaleInv point.epsilon := by
  have hJ := germ.normalizedScaledCriticalJacobian_eventuallyEq_rowScale_raw
    beta qTwo
  have hkappa := germ.normalizedKappa_eq_neg_inv_mul_raw_eventually
    beta qTwo
  have hell0 := germ.normalizedEll_eq_neg_inv_mul_raw_eventually
    beta qTwo 0
  have hell1 := germ.normalizedEll_eq_neg_inv_mul_raw_eventually
    beta qTwo 1
  filter_upwards [hJ, hkappa, hell0, hell1] with q hJ hkappa hell0 hell1
  rw [germ.rawCriticalThetaMatrix_eq_columnTransform beta qTwo q]
  ext i j
  simp only [spectralParametricCriticalThetaMatrix]
  rw [hJ]
  simp only [spectralCriticalQAE, criticalCurve_zero]
  rw [hkappa, hell0, hell1]
  change _ = ∑ k : Fin 3,
    (∑ l : Fin 3, positiveThetaScale point.epsilon i l *
      (let J := germ.rawScaledCriticalJacobian beta qTwo q
       let data := germ.rawLeadingData beta qTwo
       fun i j ↦ ![data.kappa q * J i 0 + data.ell q 0 * J i 1 +
         data.ell q 1 * J i 2, J i 1, J i 2] j) l k) *
      positiveThetaScaleInv point.epsilon k j
  fin_cases i <;> fin_cases j <;>
    simp [positiveThetaScale, positiveThetaScaleInv,
      Fin.sum_univ_three] <;> field_simp [point.epsilon_pos.ne'] <;> ring

theorem charpoly_eq_of_positiveThetaScale_conj
    (epsilon : ℝ) (hepsilon : epsilon ≠ 0)
    (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (hB : B = (positiveThetaScale epsilon * A) *
      positiveThetaScaleInv epsilon) :
    B.charpoly = A.charpoly := by
  rw [hB, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    positiveThetaScaleInv_mul_positiveThetaScale hepsilon, one_mul]

theorem trace_eq_of_positiveThetaScale_conj
    (epsilon : ℝ) (hepsilon : epsilon ≠ 0)
    (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (hB : B = (positiveThetaScale epsilon * A) *
      positiveThetaScaleInv epsilon) :
    B.trace = A.trace := by
  rw [hB, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    positiveThetaScaleInv_mul_positiveThetaScale hepsilon, one_mul]

theorem det_eq_of_positiveThetaScale_conj
    (epsilon : ℝ) (hepsilon : epsilon ≠ 0)
    (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (hB : B = (positiveThetaScale epsilon * A) *
      positiveThetaScaleInv epsilon) :
    B.det = A.det := by
  have hdet := congrArg Matrix.det
    (positiveThetaScaleInv_mul_positiveThetaScale hepsilon)
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  rw [hB, Matrix.det_mul, Matrix.det_mul]
  calc
    (positiveThetaScale epsilon).det * A.det *
        (positiveThetaScaleInv epsilon).det =
      ((positiveThetaScaleInv epsilon).det *
        (positiveThetaScale epsilon).det) * A.det := by ring
    _ = A.det := by rw [hdet, one_mul]

end SpectralDisplacedAnalyticFullRootGerm

end

end ProofProject
