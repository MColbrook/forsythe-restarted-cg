module

public import ProofProject.SixNodeCompletionFiniteColonDirectNormalForm
public import ProofProject.SixNodeCompletionFiniteReturnedNormalFamily

@[expose] public section


namespace ProofProject

noncomputable section

open Filter Set
open SixNodePseudoOrbitFactorSequenceData

private theorem tendsto_sampled_compact_zeroSection_sub
    {B E : Type*} [PseudoMetricSpace B]
    [NormedAddCommGroup E] [ProperSpace E]
    {K : Set B} (hK : IsCompact K) {radius : ℝ} (hradius : 0 < radius)
    (f : B × E → ℝ)
    (hf : ContinuousOn f (K ×ˢ Metric.closedBall (0 : E) radius))
    (base : ℕ → B) (hbase : ∀ n, base n ∈ K)
    (tangent : ℕ → E) (htangent : Tendsto tangent atTop (nhds 0)) :
    Tendsto (fun n ↦ f (base n, tangent n) - f (base n, 0))
      atTop (nhds 0) := by
  let tube := K ×ˢ Metric.closedBall (0 : E) radius
  have htube : IsCompact tube :=
    isCompact_prod_closedBall hK (0 : E) radius
  have huc : UniformContinuousOn f tube :=
    htube.uniformContinuousOn_of_continuous hf
  rw [Metric.tendsto_atTop]
  intro epsilon hepsilon
  obtain ⟨delta, hdelta, hclose⟩ :=
    Metric.uniformContinuousOn_iff.mp huc epsilon hepsilon
  let eta := min radius delta
  have heta : 0 < eta := lt_min hradius hdelta
  have hsmall : ∀ᶠ n in atTop, ‖tangent n‖ < eta := by
    have hball := htangent.eventually
      (Metric.ball_mem_nhds (0 : E) heta)
    simpa only [Metric.mem_ball, dist_zero_right] using hball
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
  refine ⟨N, fun n hn ↦ ?_⟩
  have hnorm := hN n hn
  have hp : (base n, tangent n) ∈ tube := by
    refine ⟨hbase n, ?_⟩
    have : ‖tangent n‖ ≤ radius :=
      hnorm.le.trans (min_le_left radius delta)
    simpa [Metric.mem_closedBall, dist_eq_norm] using this
  have hp0 : (base n, (0 : E)) ∈ tube := by
    refine ⟨hbase n, ?_⟩
    simp [Metric.mem_closedBall, hradius.le]
  have hdist : dist (base n, tangent n) (base n, (0 : E)) < delta := by
    rw [dist_prod_same_left]
    simpa [dist_eq_norm] using
      hnorm.trans_le (min_le_right radius delta)
  have hout := hclose (base n, tangent n) hp (base n, 0) hp0 hdist
  simpa only [Real.dist_eq, sub_zero] using hout

namespace SixNodePseudoOrbitFactorSequenceData

def uniformCurrentReturnRootNormalForm_of_actualScalarColonEquations
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (lowerPrimary upperPrimary lowerTransverse upperTransverse : ℕ → ℝ)
    (hlower : ∀ n,
      rhoReturn n - rho n =
        sixNodeLowerRootGapWeight lam (rho n) *
          (data.lowerIncomingNormal n * lowerPrimary n +
            sixNodeUpperRootGapWeight lam (sigma n) *
              data.upperIncomingNormal n ^ 2 * lowerTransverse n))
    (hupper : ∀ n,
      sigmaReturn n - sigma n =
        sixNodeUpperRootGapWeight lam (sigma n) *
          (data.upperIncomingNormal n * upperPrimary n +
            sixNodeLowerRootGapWeight lam (rho n) *
              data.lowerIncomingNormal n ^ 2 * upperTransverse n))
    {crossBound : ℝ} (hcross : 0 ≤ crossBound)
    (hlowerTransverse : ∀ n, |lowerTransverse n| ≤ crossBound)
    (hupperTransverse : ∀ n, |upperTransverse n| ≤ crossBound)
    (hlowerPrimary : ∀ n,
      |lowerPrimary n -
          sixNodeLowerRootPrincipalCoefficient lam
            (w n) (rho n) (sigma n)| ≤
        sixNodeLowerRootPrincipalRate lam / 2)
    (hupperPrimary : ∀ n,
      |upperPrimary n -
          sixNodeUpperRootPrincipalCoefficient lam
            (w n) (rho n) (sigma n)| ≤
        sixNodeUpperRootPrincipalRate lam / 2) :
    UniformCurrentReturnRootNormalForm hord data := by
  let normalForm : CurrentReturnRootNormalForm data := {
    coefficientRho := lowerPrimary
    coefficientSigma := upperPrimary
    crossCoeffRho := lowerTransverse
    crossCoeffSigma := upperTransverse
    lower_currentToReturn := fun n ↦ by rw [hlower n]; ring
    upper_currentToReturn := fun n ↦ by rw [hupper n]; ring }
  refine {
    normalForm := normalForm
    lowerRate := sixNodeLowerRootPrincipalRate lam / 2
    upperRate := sixNodeUpperRootPrincipalRate lam / 2
    crossBound := crossBound
    lowerRate_pos := div_pos (sixNodeLowerRootPrincipalRate_pos hord)
      (by norm_num)
    upperRate_pos := div_pos (sixNodeUpperRootPrincipalRate_pos hord)
      (by norm_num)
    crossBound_nonneg := hcross
    coefficientRho_le := ?_
    coefficientSigma_ge := ?_
    crossCoeffRho_bound := hlowerTransverse
    crossCoeffSigma_bound := hupperTransverse }
  · intro n
    have hw : ∀ i, 0 < w n i := by
      intro i
      simpa [sixNodeCanonicalWeightOrbit] using
        (data.block n).weight_positive (0 : Fin 4) i
    have hsum : ∑ i : Fin 6, w n i = 1 := by
      simpa [sixNodeCanonicalWeightOrbit] using
        (data.block n).weight_sum (0 : Fin 4)
    have hprincipal :=
      (sixNodeRootPrincipalCoefficients_uniform_rates hord hw hsum
        (data.root0 n).2.1 (data.root0 n).2.2).1
    have hclose := (abs_le.mp (hlowerPrimary n)).2
    dsimp only [normalForm]
    linarith
  · intro n
    have hw : ∀ i, 0 < w n i := by
      intro i
      simpa [sixNodeCanonicalWeightOrbit] using
        (data.block n).weight_positive (0 : Fin 4) i
    have hsum : ∑ i : Fin 6, w n i = 1 := by
      simpa [sixNodeCanonicalWeightOrbit] using
        (data.block n).weight_sum (0 : Fin 4)
    have hprincipal :=
      (sixNodeRootPrincipalCoefficients_uniform_rates hord hw hsum
        (data.root0 n).2.1 (data.root0 n).2.2).2
    have hclose := (abs_le.mp (hupperPrimary n)).1
    dsimp only [normalForm]
    linarith

theorem exists_shift_uniformCurrentReturnRootNormalForm_with_actualPrimaryTendsto_of_finiteSignedEndpointFamily
    {B E : Type*} [PseudoMetricSpace B]
    [NormedAddCommGroup E] [ProperSpace E]
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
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
          (w n) (rho n) (sigma n) =
        family.lowerNominal (sample.chart n) (sample.basePoint n))
    (hupperNominal : ∀ n,
      sixNodeUpperRootPrincipalCoefficient lam
          (w n) (rho n) (sigma n) =
        family.upperNominal (sample.chart n) (sample.basePoint n)) :
    ∃ N : ℕ, ∃ uniform :
        UniformCurrentReturnRootNormalForm hord (data.shift N),
      Tendsto (fun n ↦ uniform.normalForm.coefficientRho n -
          sixNodeLowerRootPrincipalCoefficient lam
            (w (N + n)) (rho (N + n)) (sigma (N + n)))
        atTop (nhds 0) ∧
      Tendsto (fun n ↦ uniform.normalForm.coefficientSigma n -
          sixNodeUpperRootPrincipalCoefficient lam
            (w (N + n)) (rho (N + n)) (sigma (N + n)))
        atTop (nhds 0) := by
  obtain ⟨delta, hdelta, hdeltaRadius, hprimaryClose⟩ :=
    family.exists_uniform_primary_closeness_radius hK hradius
      (sixNodeLowerRootPrincipalRate_pos hord)
      (sixNodeUpperRootPrincipalRate_pos hord)
  obtain ⟨crossBound, hcrossBound,
      hlowerTransverseBound, hupperTransverseBound⟩ :=
    family.exists_transverse_finiteMaximum_bound hK
      (isCompact_closedBall (0 : E) radius)
  have hsmall : ∀ᶠ n in atTop, ‖sample.tangent n‖ < delta := by
    have hball := htangent.eventually
      (Metric.ball_mem_nhds (0 : E) hdelta)
    simpa only [Metric.mem_ball, dist_zero_right] using hball
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
  let sampleTail : SixNodeFiniteSignedEndpointCompletionSampling B E := {
    chart := fun n ↦ sample.chart (N + n)
    basePoint := fun n ↦ sample.basePoint (N + n)
    tangent := fun n ↦ sample.tangent (N + n) }
  let lowerPrimary : ℕ → ℝ := sampleTail.lowerPrimaryCoeff family
  let upperPrimary : ℕ → ℝ := sampleTail.upperPrimaryCoeff family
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
      |lowerTransverse n| ≤ crossBound :=
    hlowerTransverseBound (sampleTail.chart n)
      (sampleTail.basePoint n, sampleTail.tangent n)
      ⟨hbasePointTail n, htangentTail n⟩
  have hupperTransverse (n : ℕ) :
      |upperTransverse n| ≤ crossBound :=
    hupperTransverseBound (sampleTail.chart n)
      (sampleTail.basePoint n, sampleTail.tangent n)
      ⟨hbasePointTail n, htangentTail n⟩
  have hlowerPrimary (n : ℕ) :
      |lowerPrimary n -
          sixNodeLowerRootPrincipalCoefficient lam
            (w (N + n)) (rho (N + n)) (sigma (N + n))| ≤
        sixNodeLowerRootPrincipalRate lam / 2 := by
    have h := (hprimaryClose (sampleTail.chart n)
      (sampleTail.basePoint n) (hbasePointTail n)
      (sampleTail.tangent n) (hsmallTail n)).1
    rw [hlowerNominal (N + n)]
    simpa only [lowerPrimary,
      SixNodeFiniteSignedEndpointCompletionSampling.lowerPrimaryCoeff,
      sampleTail] using h
  have hupperPrimary (n : ℕ) :
      |upperPrimary n -
          sixNodeUpperRootPrincipalCoefficient lam
            (w (N + n)) (rho (N + n)) (sigma (N + n))| ≤
        sixNodeUpperRootPrincipalRate lam / 2 := by
    have h := (hprimaryClose (sampleTail.chart n)
      (sampleTail.basePoint n) (hbasePointTail n)
      (sampleTail.tangent n) (hsmallTail n)).2
    rw [hupperNominal (N + n)]
    simpa only [upperPrimary,
      SixNodeFiniteSignedEndpointCompletionSampling.upperPrimaryCoeff,
      sampleTail] using h
  let uniform : UniformCurrentReturnRootNormalForm hord (data.shift N) :=
    uniformCurrentReturnRootNormalForm_of_actualScalarColonEquations
      hord (data.shift N)
      lowerPrimary upperPrimary lowerTransverse upperTransverse
      hcolon.1 hcolon.2 hcrossBound hlowerTransverse hupperTransverse
      hlowerPrimary hupperPrimary
  have hcodeContinuous : Continuous
      SixNodeSignedEndpointChartIndex.realCode :=
    continuous_of_discreteTopology
  have hcodeEmbedding : Topology.IsEmbedding
      SixNodeSignedEndpointChartIndex.realCode :=
    (hcodeContinuous.isClosedEmbedding
      SixNodeSignedEndpointChartIndex.realCode_injective).isEmbedding
  letI : MetricSpace SixNodeSignedEndpointChartIndex :=
    hcodeEmbedding.comapMetricSpace
      SixNodeSignedEndpointChartIndex.realCode
  let familyK : Set (SixNodeSignedEndpointChartIndex × B) :=
    (Set.univ : Set SixNodeSignedEndpointChartIndex) ×ˢ K
  have hindex : IsCompact
      (Set.univ : Set SixNodeSignedEndpointChartIndex) :=
    Set.toFinite
      (Set.univ : Set SixNodeSignedEndpointChartIndex) |>.isCompact
  have hfamilyK : IsCompact familyK := hindex.prod hK
  let familyBase : ℕ → SixNodeSignedEndpointChartIndex × B :=
    fun n ↦ (sampleTail.chart n, sampleTail.basePoint n)
  have hfamilyBase (n : ℕ) : familyBase n ∈ familyK :=
    ⟨Set.mem_univ _, hbasePointTail n⟩
  have htangentTailTendsto :
      Tendsto sampleTail.tangent atTop (nhds 0) := by
    have h := htangent.comp (tendsto_add_atTop_nat N)
    simpa only [sampleTail, Function.comp_def, Nat.add_comm] using h
  have hlowerTrack0 := tendsto_sampled_compact_zeroSection_sub
    (B := SixNodeSignedEndpointChartIndex × B) (E := E)
    hfamilyK hradius
    (sixNodeSignedEndpointFamilyLift family.lowerPrimary)
    (continuousOn_sixNodeSignedEndpointFamilyLift
      family.lowerPrimary family.lowerPrimary_continuousOn)
    familyBase hfamilyBase sampleTail.tangent htangentTailTendsto
  have hupperTrack0 := tendsto_sampled_compact_zeroSection_sub
    (B := SixNodeSignedEndpointChartIndex × B) (E := E)
    hfamilyK hradius
    (sixNodeSignedEndpointFamilyLift family.upperPrimary)
    (continuousOn_sixNodeSignedEndpointFamilyLift
      family.upperPrimary family.upperPrimary_continuousOn)
    familyBase hfamilyBase sampleTail.tangent htangentTailTendsto
  have hlowerTrack : Tendsto (fun n ↦ lowerPrimary n -
      sixNodeLowerRootPrincipalCoefficient lam
        (w (N + n)) (rho (N + n)) (sigma (N + n)))
      atTop (nhds 0) := by
    refine hlowerTrack0.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp only [sixNodeSignedEndpointFamilyLift, familyBase,
      lowerPrimary,
      SixNodeFiniteSignedEndpointCompletionSampling.lowerPrimaryCoeff]
    rw [family.lower_zero_principal_product
      (sampleTail.chart n) (sampleTail.basePoint n) (hbasePointTail n)]
    rw [hlowerNominal (N + n)]
  have hupperTrack : Tendsto (fun n ↦ upperPrimary n -
      sixNodeUpperRootPrincipalCoefficient lam
        (w (N + n)) (rho (N + n)) (sigma (N + n)))
      atTop (nhds 0) := by
    refine hupperTrack0.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp only [sixNodeSignedEndpointFamilyLift, familyBase,
      upperPrimary,
      SixNodeFiniteSignedEndpointCompletionSampling.upperPrimaryCoeff]
    rw [family.upper_zero_principal_product
      (sampleTail.chart n) (sampleTail.basePoint n) (hbasePointTail n)]
    rw [hupperNominal (N + n)]
  exact ⟨N, uniform, by
      simpa only [uniform,
        uniformCurrentReturnRootNormalForm_of_actualScalarColonEquations]
        using hlowerTrack,
    by
      simpa only [uniform,
        uniformCurrentReturnRootNormalForm_of_actualScalarColonEquations]
        using hupperTrack⟩

end SixNodePseudoOrbitFactorSequenceData

end
end ProofProject
