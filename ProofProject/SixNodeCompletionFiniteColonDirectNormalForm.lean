module

public import ProofProject.SixNodeCompletionDirectScalarColonNormalForm
public import ProofProject.SixNodeCompletionCompactMovingTwoFaceFamily

@[expose] public section


/-!
# Direct normal form from a compact finite signed-colon family

This is the compact-family analogue of the pointwise-germ constructor in
`SixNodeCompletionDirectScalarColonNormalForm`.  It uses only the sampled
scalar colon equations.  In particular, it does not construct an ordinary
joint factor chart and does not require the moving clean base to converge.
-/

namespace ProofProject

noncomputable section

open Filter Set

set_option maxHeartbeats 2000000

namespace SixNodePseudoOrbitFactorSequenceData

/-- A finite signed-colon family sampled with tangent tending to zero gives
one shifted root normal form and one common absolute bound for its primary
coefficients. -/
theorem
    exists_shift_uniformCurrentReturnRootNormalForm_with_abs_primary_bounds_of_finiteSignedEndpointFamily
    {B E : Type*} [PseudoMetricSpace B]
    [NormedAddCommGroup E] [ProperSpace E]
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (base : ℕ → SixNodeCleanFixedSheetWeight lam)
    {K : Set B} (hK : IsCompact K) {radius : ℝ}
    (hradius : 0 < radius)
    (family : SixNodeFiniteSignedEndpointColonFamily B E K
      (Metric.closedBall (0 : E) radius))
    (sample : SixNodeFiniteSignedEndpointCompletionSampling B E)
    (hbasePoint : ∀ n, sample.basePoint n ∈ K)
    (htangent : Tendsto sample.tangent atTop (nhds 0))
    (hlowerGap : ∀ n,
      family.lowerGap (sample.chart n)
          (sample.basePoint n, sample.tangent n) =
        sixNodeLowerRootGapWeight lam (rho n))
    (hupperGap : ∀ n,
      family.upperGap (sample.chart n)
          (sample.basePoint n, sample.tangent n) =
        sixNodeUpperRootGapWeight lam (sigma n))
    (hlowerNormal : ∀ n,
      family.lowerNormal (sample.chart n)
          (sample.basePoint n, sample.tangent n) =
        data.lowerIncomingNormal n)
    (hupperNormal : ∀ n,
      family.upperNormal (sample.chart n)
          (sample.basePoint n, sample.tangent n) =
        data.upperIncomingNormal n)
    (hlowerIncrement : ∀ n,
      family.lowerIncrement (sample.chart n)
          (sample.basePoint n, sample.tangent n) =
        rhoReturn n - rho n)
    (hupperIncrement : ∀ n,
      family.upperIncrement (sample.chart n)
          (sample.basePoint n, sample.tangent n) =
        sigmaReturn n - sigma n)
    (hlowerNominal : ∀ n,
      sixNodeLowerRootPrincipalCoefficient lam
          (base n : Fin 6 → ℝ) (rho n) (sigma n) =
        family.lowerNominal (sample.chart n) (sample.basePoint n))
    (hupperNominal : ∀ n,
      sixNodeUpperRootPrincipalCoefficient lam
          (base n : Fin 6 → ℝ) (rho n) (sigma n) =
        family.upperNominal (sample.chart n) (sample.basePoint n)) :
    ∃ N : ℕ, ∃ uniform :
        UniformCurrentReturnRootNormalForm hord (data.shift N),
      ∃ B₀ : ℝ, 0 ≤ B₀ ∧
        (∀ n, |uniform.normalForm.coefficientRho n| ≤ B₀) ∧
        ∀ n, |uniform.normalForm.coefficientSigma n| ≤ B₀ := by
  obtain ⟨delta, hdelta, hdeltaRadius, hprimaryClose⟩ :=
    family.exists_uniform_primary_closeness_radius hK hradius
      (sixNodeLowerRootPrincipalRate_pos hord)
      (sixNodeUpperRootPrincipalRate_pos hord)
  obtain ⟨crossBound, hcrossBound,
      hlowerTransverseBound, hupperTransverseBound⟩ :=
    family.exists_transverse_finiteMaximum_bound hK
      (isCompact_closedBall (0 : E) radius)
  obtain ⟨B₀, hB₀, hlowerPrimaryBound, hupperPrimaryBound⟩ :=
    exists_finiteMaximum_abs_bound_signedEndpointTransverse
      hK (isCompact_closedBall (0 : E) radius)
      family.lowerPrimary family.upperPrimary
      family.lowerPrimary_continuousOn family.upperPrimary_continuousOn
  have hsmall : ∀ᶠ n in atTop, ‖sample.tangent n‖ < delta := by
    have hball := htangent.eventually
      (Metric.ball_mem_nhds (0 : E) hdelta)
    simpa only [Metric.mem_ball, dist_zero_right] using hball
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
  let sampleTail : SixNodeFiniteSignedEndpointCompletionSampling B E := {
    chart := fun n ↦ sample.chart (N + n)
    basePoint := fun n ↦ sample.basePoint (N + n)
    tangent := fun n ↦ sample.tangent (N + n) }
  let lowerPrimary : ℕ → ℝ :=
    sampleTail.lowerPrimaryCoeff family
  let upperPrimary : ℕ → ℝ :=
    sampleTail.upperPrimaryCoeff family
  let lowerTransverse : ℕ → ℝ :=
    sampleTail.lowerTransverseCoeff family
  let upperTransverse : ℕ → ℝ :=
    sampleTail.upperTransverseCoeff family
  have hsmallTail (n : ℕ) : ‖sampleTail.tangent n‖ < delta := by
    simpa only [sampleTail] using hN (N + n) (Nat.le_add_right N n)
  have hbasePointTail (n : ℕ) : sampleTail.basePoint n ∈ K := by
    simpa only [sampleTail] using hbasePoint (N + n)
  have htangentTail (n : ℕ) : sampleTail.tangent n ∈
      Metric.closedBall (0 : E) radius := by
    have hn : ‖sampleTail.tangent n‖ ≤ radius :=
      (hsmallTail n).le.trans hdeltaRadius
    simpa [Metric.mem_closedBall, dist_eq_norm] using hn
  have hcolon :
      (∀ n,
        rhoReturn (N + n) - rho (N + n) =
          sixNodeLowerRootGapWeight lam (rho (N + n)) *
            ((data.shift N).lowerIncomingNormal n * lowerPrimary n +
              sixNodeUpperRootGapWeight lam (sigma (N + n)) *
                (data.shift N).upperIncomingNormal n ^ 2 *
                  lowerTransverse n)) ∧
        ∀ n,
          sigmaReturn (N + n) - sigma (N + n) =
            sixNodeUpperRootGapWeight lam (sigma (N + n)) *
              ((data.shift N).upperIncomingNormal n * upperPrimary n +
                sixNodeLowerRootGapWeight lam (rho (N + n)) *
                  (data.shift N).lowerIncomingNormal n ^ 2 *
                    upperTransverse n) := by
    have h := SixNodeFiniteSignedEndpointCompletionSampling.return_gapColon_equations
      (data := data.shift N) (family := family) sampleTail
      hbasePointTail htangentTail
      (fun n ↦ by simpa only [sampleTail] using hlowerGap (N + n))
      (fun n ↦ by simpa only [sampleTail] using hupperGap (N + n))
      (fun n ↦ by simpa only [sampleTail, shift_lowerIncomingNormal]
        using hlowerNormal (N + n))
      (fun n ↦ by simpa only [sampleTail, shift_upperIncomingNormal]
        using hupperNormal (N + n))
      (fun n ↦ by simpa only [sampleTail] using hlowerIncrement (N + n))
      (fun n ↦ by simpa only [sampleTail] using hupperIncrement (N + n))
    simpa only [lowerPrimary, upperPrimary, lowerTransverse,
      upperTransverse] using h
  have hlowerTransverse (n : ℕ) :
      |lowerTransverse n| ≤ crossBound := by
    exact hlowerTransverseBound (sampleTail.chart n)
      (sampleTail.basePoint n, sampleTail.tangent n)
      ⟨hbasePointTail n, htangentTail n⟩
  have hupperTransverse (n : ℕ) :
      |upperTransverse n| ≤ crossBound := by
    exact hupperTransverseBound (sampleTail.chart n)
      (sampleTail.basePoint n, sampleTail.tangent n)
      ⟨hbasePointTail n, htangentTail n⟩
  have hlowerPrimary (n : ℕ) :
      |lowerPrimary n -
          sixNodeLowerRootPrincipalCoefficient lam
            (base (N + n) : Fin 6 → ℝ)
            (rho (N + n)) (sigma (N + n))| ≤
        sixNodeLowerRootPrincipalRate lam / 2 := by
    have h := (hprimaryClose (sampleTail.chart n)
      (sampleTail.basePoint n) (hbasePointTail n)
      (sampleTail.tangent n) (hsmallTail n)).1
    rw [hlowerNominal (N + n)]
    simpa only [lowerPrimary,
      SixNodeFiniteSignedEndpointCompletionSampling.lowerPrimaryCoeff]
      using h
  have hupperPrimary (n : ℕ) :
      |upperPrimary n -
          sixNodeUpperRootPrincipalCoefficient lam
            (base (N + n) : Fin 6 → ℝ)
            (rho (N + n)) (sigma (N + n))| ≤
        sixNodeUpperRootPrincipalRate lam / 2 := by
    have h := (hprimaryClose (sampleTail.chart n)
      (sampleTail.basePoint n) (hbasePointTail n)
      (sampleTail.tangent n) (hsmallTail n)).2
    rw [hupperNominal (N + n)]
    simpa only [upperPrimary,
      SixNodeFiniteSignedEndpointCompletionSampling.upperPrimaryCoeff]
      using h
  let uniform : UniformCurrentReturnRootNormalForm hord (data.shift N) :=
    uniformCurrentReturnRootNormalForm_of_scalarColonEquations
      hord (data.shift N) (fun n ↦ base (N + n))
      lowerPrimary upperPrimary lowerTransverse upperTransverse
      hcolon.1 hcolon.2 hcrossBound hlowerTransverse hupperTransverse
      hlowerPrimary hupperPrimary
  refine ⟨N, uniform, B₀, hB₀, ?_, ?_⟩
  · intro n
    have h := hlowerPrimaryBound (sampleTail.chart n)
      (sampleTail.basePoint n, sampleTail.tangent n)
      ⟨hbasePointTail n, htangentTail n⟩
    simpa only [uniform,
      uniformCurrentReturnRootNormalForm_of_scalarColonEquations,
      lowerPrimary,
      SixNodeFiniteSignedEndpointCompletionSampling.lowerPrimaryCoeff]
      using h
  · intro n
    have h := hupperPrimaryBound (sampleTail.chart n)
      (sampleTail.basePoint n, sampleTail.tangent n)
      ⟨hbasePointTail n, htangentTail n⟩
    simpa only [uniform,
      uniformCurrentReturnRootNormalForm_of_scalarColonEquations,
      upperPrimary,
      SixNodeFiniteSignedEndpointCompletionSampling.upperPrimaryCoeff]
      using h

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
