module

public import ProofProject.SixNodeCompletionSignedEndpointFamilySampling
public import ProofProject.SixNodeCompletionSignedEndpointRecurrenceTail

@[expose] public section


/-!
# Compact finite family for returned moving normals

The root-increment finite family and its completion sampling already use one
of the four signed endpoint charts at each block. The returned-normal germs
must be sampled in those same charts. This module gives the smallest
additional compact-family object and turns it directly into the exact
nonnegative recurrence required by the neutral-free argument.

The base point is allowed to move arbitrarily in a compact set. Uniform
continuity on the compact tube, rather than convergence of the base point,
proves that both sampled linear multipliers tend to one and that the two
positive square-forcing coefficients are eventually nonnegative.
-/

namespace ProofProject

noncomputable section

open Filter Set
open SixNodePseudoOrbitFactorSequenceData

set_option maxHeartbeats 2000000

/-- Returned-normal data over the same four signed charts and the same tube
as a root-increment colon family. -/
structure SixNodeFiniteSignedEndpointReturnedNormalFamily
    (B E : Type*) [TopologicalSpace B] [TopologicalSpace E] [Zero E]
    (K : Set B) (L : Set E) where
  lowerGap : SixNodeSignedEndpointChartIndex → B × E → ℝ
  upperGap : SixNodeSignedEndpointChartIndex → B × E → ℝ
  lowerNormal : SixNodeSignedEndpointChartIndex → B × E → ℝ
  upperNormal : SixNodeSignedEndpointChartIndex → B × E → ℝ
  lowerReturnedNormal : SixNodeSignedEndpointChartIndex → B × E → ℝ
  upperReturnedNormal : SixNodeSignedEndpointChartIndex → B × E → ℝ
  lowerMultiplier : SixNodeSignedEndpointChartIndex → B × E → ℝ
  upperMultiplier : SixNodeSignedEndpointChartIndex → B × E → ℝ
  lowerForcing : SixNodeSignedEndpointChartIndex → B × E → ℝ
  upperForcing : SixNodeSignedEndpointChartIndex → B × E → ℝ
  lowerMultiplier_continuousOn : ∀ j,
    ContinuousOn (lowerMultiplier j) (K ×ˢ L)
  upperMultiplier_continuousOn : ∀ j,
    ContinuousOn (upperMultiplier j) (K ×ˢ L)
  lowerForcing_continuousOn : ∀ j,
    ContinuousOn (lowerForcing j) (K ×ˢ L)
  upperForcing_continuousOn : ∀ j,
    ContinuousOn (upperForcing j) (K ×ˢ L)
  lowerMultiplier_zero : ∀ j b, b ∈ K →
    lowerMultiplier j (b, 0) = 1
  upperMultiplier_zero : ∀ j b, b ∈ K →
    upperMultiplier j (b, 0) = 1
  lowerForcing_zero_pos : ∀ j b, b ∈ K →
    0 < lowerForcing j (b, 0)
  upperForcing_zero_pos : ∀ j b, b ∈ K →
    0 < upperForcing j (b, 0)
  lower_return : ∀ j p, p ∈ K ×ˢ L →
    lowerReturnedNormal j p =
      lowerMultiplier j p * lowerNormal j p +
        upperGap j p * upperNormal j p ^ 2 *
          lowerForcing j p
  upper_return : ∀ j p, p ∈ K ×ˢ L →
    upperReturnedNormal j p =
      upperMultiplier j p * upperNormal j p +
        lowerGap j p * lowerNormal j p ^ 2 *
          upperForcing j p

/-- Uniform continuity on a compact product tube turns convergence of the
transverse coordinate to zero into convergence to a constant zero-section
value, even when the compact base point moves arbitrarily. -/
private theorem tendsto_sampled_compact_zeroSection
    {B E : Type*} [PseudoMetricSpace B]
    [NormedAddCommGroup E] [ProperSpace E]
    {K : Set B} (hK : IsCompact K) {radius : ℝ} (hradius : 0 < radius)
    (f : B × E → ℝ)
    (hf : ContinuousOn f (K ×ˢ Metric.closedBall (0 : E) radius))
    (base : ℕ → B) (hbase : ∀ n, base n ∈ K)
    (tangent : ℕ → E) (htangent : Tendsto tangent atTop (nhds 0))
    (c : ℝ) (hzero : ∀ b ∈ K, f (b, 0) = c) :
    Tendsto (fun n ↦ f (base n, tangent n)) atTop (nhds c) := by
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
  simpa only [hzero (base n) (hbase n)] using hout

/-- A positive uniform zero-section lower bound persists eventually along a
compact moving base and a transverse coordinate tending to zero. -/
private theorem eventually_nonnegative_sampled_compact_zeroSection
    {B E : Type*} [PseudoMetricSpace B]
    [NormedAddCommGroup E] [ProperSpace E]
    {K : Set B} (hK : IsCompact K) {radius : ℝ} (hradius : 0 < radius)
    (f : B × E → ℝ)
    (hf : ContinuousOn f (K ×ˢ Metric.closedBall (0 : E) radius))
    (base : ℕ → B) (hbase : ∀ n, base n ∈ K)
    (tangent : ℕ → E) (htangent : Tendsto tangent atTop (nhds 0))
    {q : ℝ} (hq : 0 < q) (hzero : ∀ b ∈ K, q ≤ f (b, 0)) :
    ∀ᶠ n in atTop, 0 ≤ f (base n, tangent n) := by
  let tube := K ×ˢ Metric.closedBall (0 : E) radius
  have htube : IsCompact tube :=
    isCompact_prod_closedBall hK (0 : E) radius
  have huc : UniformContinuousOn f tube :=
    htube.uniformContinuousOn_of_continuous hf
  obtain ⟨delta, hdelta, hclose⟩ :=
    Metric.uniformContinuousOn_iff.mp huc (q / 2) (div_pos hq (by norm_num))
  let eta := min radius delta
  have heta : 0 < eta := lt_min hradius hdelta
  have hsmall : ∀ᶠ n in atTop, ‖tangent n‖ < eta := by
    have hball := htangent.eventually
      (Metric.ball_mem_nhds (0 : E) heta)
    simpa only [Metric.mem_ball, dist_zero_right] using hball
  filter_upwards [hsmall] with n hn
  have hp : (base n, tangent n) ∈ tube := by
    refine ⟨hbase n, ?_⟩
    have : ‖tangent n‖ ≤ radius :=
      hn.le.trans (min_le_left radius delta)
    simpa [Metric.mem_closedBall, dist_eq_norm] using this
  have hp0 : (base n, (0 : E)) ∈ tube := by
    refine ⟨hbase n, ?_⟩
    simp [Metric.mem_closedBall, hradius.le]
  have hdist : dist (base n, tangent n) (base n, (0 : E)) < delta := by
    rw [dist_prod_same_left]
    simpa [dist_eq_norm] using hn.trans_le (min_le_right radius delta)
  have hout := hclose (base n, tangent n) hp (base n, 0) hp0 hdist
  rw [Real.dist_eq] at hout
  have hleft := (abs_lt.mp hout).1
  linarith [hzero (base n) (hbase n)]

namespace SixNodeFiniteSignedEndpointReturnedNormalFamily

variable
    {B E : Type*} [PseudoMetricSpace B]
    [NormedAddCommGroup E] [ProperSpace E]
    {K : Set B} {radius : ℝ}

/-- Both zero-section forcing coefficients have positive uniform lower
bounds over the compact base and all four endpoint charts. -/
theorem exists_uniform_forcing_zero_lowerBounds
    (family : SixNodeFiniteSignedEndpointReturnedNormalFamily
      B E K (Metric.closedBall (0 : E) radius))
    (hK : IsCompact K) (hradius : 0 < radius) :
    ∃ qLower qUpper : ℝ,
      0 < qLower ∧ 0 < qUpper ∧
      (∀ j b, b ∈ K → qLower ≤ family.lowerForcing j (b, 0)) ∧
      ∀ j b, b ∈ K → qUpper ≤ family.upperForcing j (b, 0) := by
  let familyK : Set (SixNodeSignedEndpointChartIndex × B) :=
    (Set.univ : Set SixNodeSignedEndpointChartIndex) ×ˢ K
  have hindex : IsCompact
      (Set.univ : Set SixNodeSignedEndpointChartIndex) :=
    Set.toFinite
      (Set.univ : Set SixNodeSignedEndpointChartIndex) |>.isCompact
  have hfamilyK : IsCompact familyK := hindex.prod hK
  let lowerLift := sixNodeSignedEndpointFamilyLift family.lowerForcing
  let upperLift := sixNodeSignedEndpointFamilyLift family.upperForcing
  have hlowerLift : ContinuousOn lowerLift
      (familyK ×ˢ Metric.closedBall (0 : E) radius) := by
    exact continuousOn_sixNodeSignedEndpointFamilyLift
      family.lowerForcing family.lowerForcing_continuousOn
  have hupperLift : ContinuousOn upperLift
      (familyK ×ˢ Metric.closedBall (0 : E) radius) := by
    exact continuousOn_sixNodeSignedEndpointFamilyLift
      family.upperForcing family.upperForcing_continuousOn
  let zeroEmbed : SixNodeSignedEndpointChartIndex × B →
      (SixNodeSignedEndpointChartIndex × B) × E :=
    fun p ↦ (p, 0)
  have hzeroEmbed : Continuous zeroEmbed := by
    dsimp only [zeroEmbed]
    fun_prop
  have hzeroMaps : MapsTo zeroEmbed familyK
      (familyK ×ˢ Metric.closedBall (0 : E) radius) := by
    intro p hp
    refine ⟨hp, ?_⟩
    simpa [zeroEmbed, Metric.mem_closedBall] using hradius.le
  have hlowerZeroContinuous : ContinuousOn
      (fun p : SixNodeSignedEndpointChartIndex × B ↦
        family.lowerForcing p.1 (p.2, 0)) familyK := by
    simpa only [lowerLift, sixNodeSignedEndpointFamilyLift, zeroEmbed,
      Function.comp_def] using
      hlowerLift.comp hzeroEmbed.continuousOn hzeroMaps
  have hupperZeroContinuous : ContinuousOn
      (fun p : SixNodeSignedEndpointChartIndex × B ↦
        family.upperForcing p.1 (p.2, 0)) familyK := by
    simpa only [upperLift, sixNodeSignedEndpointFamilyLift, zeroEmbed,
      Function.comp_def] using
      hupperLift.comp hzeroEmbed.continuousOn hzeroMaps
  obtain ⟨qLower, hqLower, hqLowerBound⟩ :=
    hfamilyK.exists_forall_le' hlowerZeroContinuous
      (fun p hp ↦ family.lowerForcing_zero_pos p.1 p.2 hp.2)
  obtain ⟨qUpper, hqUpper, hqUpperBound⟩ :=
    hfamilyK.exists_forall_le' hupperZeroContinuous
      (fun p hp ↦ family.upperForcing_zero_pos p.1 p.2 hp.2)
  refine ⟨qLower, qUpper, hqLower, hqUpper, ?_, ?_⟩
  · intro j b hb
    exact hqLowerBound (j, b) ⟨Set.mem_univ j, hb⟩
  · intro j b hb
    exact hqUpperBound (j, b) ⟨Set.mem_univ j, hb⟩

/-- With a moving compact base and a transverse coordinate tending to zero,
the two sampled returned-normal multipliers tend uniformly to one. -/
theorem sampled_multipliers_tendsto_one
    (family : SixNodeFiniteSignedEndpointReturnedNormalFamily
      B E K (Metric.closedBall (0 : E) radius))
    (hK : IsCompact K) (hradius : 0 < radius)
    (sample : SixNodeFiniteSignedEndpointCompletionSampling B E)
    (hbasePoint : ∀ n, sample.basePoint n ∈ K)
    (htangent : Tendsto sample.tangent atTop (nhds 0)) :
    Tendsto
        (fun n ↦ family.lowerMultiplier (sample.chart n)
          (sample.basePoint n, sample.tangent n)) atTop (nhds 1) ∧
      Tendsto
        (fun n ↦ family.upperMultiplier (sample.chart n)
          (sample.basePoint n, sample.tangent n)) atTop (nhds 1) := by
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
  let lowerLift := sixNodeSignedEndpointFamilyLift family.lowerMultiplier
  let upperLift := sixNodeSignedEndpointFamilyLift family.upperMultiplier
  have hlowerLift : ContinuousOn lowerLift
      (familyK ×ˢ Metric.closedBall (0 : E) radius) := by
    exact continuousOn_sixNodeSignedEndpointFamilyLift
      family.lowerMultiplier family.lowerMultiplier_continuousOn
  have hupperLift : ContinuousOn upperLift
      (familyK ×ˢ Metric.closedBall (0 : E) radius) := by
    exact continuousOn_sixNodeSignedEndpointFamilyLift
      family.upperMultiplier family.upperMultiplier_continuousOn
  have hzeroLower : ∀ p ∈ familyK, lowerLift (p, 0) = 1 := by
    intro p hp
    exact family.lowerMultiplier_zero p.1 p.2 hp.2
  have hzeroUpper : ∀ p ∈ familyK, upperLift (p, 0) = 1 := by
    intro p hp
    exact family.upperMultiplier_zero p.1 p.2 hp.2
  let familyBase : ℕ → SixNodeSignedEndpointChartIndex × B :=
    fun n ↦ (sample.chart n, sample.basePoint n)
  have hfamilyBase (n : ℕ) : familyBase n ∈ familyK :=
    ⟨Set.mem_univ _, hbasePoint n⟩
  constructor
  · change Tendsto
      (fun n ↦ lowerLift (familyBase n, sample.tangent n))
        atTop (nhds 1)
    exact tendsto_sampled_compact_zeroSection
      (B := SixNodeSignedEndpointChartIndex × B) (E := E)
      (K := familyK) (radius := radius)
      hfamilyK hradius lowerLift hlowerLift familyBase hfamilyBase
      sample.tangent htangent 1 hzeroLower
  · change Tendsto
      (fun n ↦ upperLift (familyBase n, sample.tangent n))
        atTop (nhds 1)
    exact tendsto_sampled_compact_zeroSection
      (B := SixNodeSignedEndpointChartIndex × B) (E := E)
      (K := familyK) (radius := radius)
      hfamilyK hradius upperLift hupperLift familyBase hfamilyBase
      sample.tangent htangent 1 hzeroUpper

/-- The sampled square-forcing coefficients are eventually nonnegative,
uniformly over a moving compact base. -/
theorem eventually_sampled_forcings_nonnegative
    (family : SixNodeFiniteSignedEndpointReturnedNormalFamily
      B E K (Metric.closedBall (0 : E) radius))
    (hK : IsCompact K) (hradius : 0 < radius)
    (sample : SixNodeFiniteSignedEndpointCompletionSampling B E)
    (hbasePoint : ∀ n, sample.basePoint n ∈ K)
    (htangent : Tendsto sample.tangent atTop (nhds 0)) :
    (∀ᶠ n in atTop, 0 ≤ family.lowerForcing (sample.chart n)
        (sample.basePoint n, sample.tangent n)) ∧
      ∀ᶠ n in atTop, 0 ≤ family.upperForcing (sample.chart n)
        (sample.basePoint n, sample.tangent n) := by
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
  let lowerLift := sixNodeSignedEndpointFamilyLift family.lowerForcing
  let upperLift := sixNodeSignedEndpointFamilyLift family.upperForcing
  have hlowerLift : ContinuousOn lowerLift
      (familyK ×ˢ Metric.closedBall (0 : E) radius) := by
    exact continuousOn_sixNodeSignedEndpointFamilyLift
      family.lowerForcing family.lowerForcing_continuousOn
  have hupperLift : ContinuousOn upperLift
      (familyK ×ˢ Metric.closedBall (0 : E) radius) := by
    exact continuousOn_sixNodeSignedEndpointFamilyLift
      family.upperForcing family.upperForcing_continuousOn
  obtain ⟨qLower, qUpper, hqLower, hqUpper,
      hqLowerBound, hqUpperBound⟩ :=
    family.exists_uniform_forcing_zero_lowerBounds hK hradius
  let familyBase : ℕ → SixNodeSignedEndpointChartIndex × B :=
    fun n ↦ (sample.chart n, sample.basePoint n)
  have hfamilyBase (n : ℕ) : familyBase n ∈ familyK :=
    ⟨Set.mem_univ _, hbasePoint n⟩
  constructor
  · change ∀ᶠ n in atTop,
      0 ≤ lowerLift (familyBase n, sample.tangent n)
    exact eventually_nonnegative_sampled_compact_zeroSection
      (B := SixNodeSignedEndpointChartIndex × B) (E := E)
      (K := familyK) (radius := radius)
      hfamilyK hradius lowerLift hlowerLift familyBase hfamilyBase
      sample.tangent htangent hqLower
      (fun p hp ↦ hqLowerBound p.1 p.2 hp.2)
  · change ∀ᶠ n in atTop,
      0 ≤ upperLift (familyBase n, sample.tangent n)
    exact eventually_nonnegative_sampled_compact_zeroSection
      (B := SixNodeSignedEndpointChartIndex × B) (E := E)
      (K := familyK) (radius := radius)
      hfamilyK hradius upperLift hupperLift familyBase hfamilyBase
      sample.tangent htangent hqUpper
      (fun p hp ↦ hqUpperBound p.1 p.2 hp.2)

end SixNodeFiniteSignedEndpointReturnedNormalFamily

namespace SixNodePseudoOrbitFactorSequenceData

/-- A compact finite returned-normal family sampled in the same charts as
the root colon family constructs the exact nonnegative recurrence after one
shift.  The selected multiplier sequences tend to one. -/
theorem
    exists_shift_nonnegativeReturnedNormalRecurrence_of_finiteSignedEndpointFamily
    {B E : Type*} [PseudoMetricSpace B]
    [NormedAddCommGroup E] [ProperSpace E]
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    {K : Set B} {radius : ℝ} (hK : IsCompact K)
    (hradius : 0 < radius)
    (returnFamily : SixNodeFiniteSignedEndpointReturnedNormalFamily
      B E K (Metric.closedBall (0 : E) radius))
    (sample : SixNodeFiniteSignedEndpointCompletionSampling B E)
    (hbasePoint : ∀ n, sample.basePoint n ∈ K)
    (htangent : Tendsto sample.tangent atTop (nhds 0))
    (hlowerGap : ∀ n,
      returnFamily.lowerGap (sample.chart n)
          (sample.basePoint n, sample.tangent n) =
        sixNodeLowerRootGapWeight lam (rho n))
    (hupperGap : ∀ n,
      returnFamily.upperGap (sample.chart n)
          (sample.basePoint n, sample.tangent n) =
        sixNodeUpperRootGapWeight lam (sigma n))
    (hlowerNormal : ∀ n,
      returnFamily.lowerNormal (sample.chart n)
          (sample.basePoint n, sample.tangent n) =
        data.lowerIncomingNormal n)
    (hupperNormal : ∀ n,
      returnFamily.upperNormal (sample.chart n)
          (sample.basePoint n, sample.tangent n) =
        data.upperIncomingNormal n)
    (hlowerReturned : ∀ n,
      returnFamily.lowerReturnedNormal (sample.chart n)
          (sample.basePoint n, sample.tangent n) =
        data.lowerReturnedNormal n)
    (hupperReturned : ∀ n,
      returnFamily.upperReturnedNormal (sample.chart n)
          (sample.basePoint n, sample.tangent n) =
        data.upperReturnedNormal n) :
    ∃ N : ℕ, ∃ recurrence :
        NonnegativeReturnedNormalRecurrence (data.shift N),
      Tendsto recurrence.multiplierRho atTop (nhds 1) ∧
        Tendsto recurrence.multiplierSigma atTop (nhds 1) := by
  let lowerMultiplier : ℕ → ℝ := fun n ↦
    returnFamily.lowerMultiplier (sample.chart n)
      (sample.basePoint n, sample.tangent n)
  let upperMultiplier : ℕ → ℝ := fun n ↦
    returnFamily.upperMultiplier (sample.chart n)
      (sample.basePoint n, sample.tangent n)
  let lowerForcing : ℕ → ℝ := fun n ↦
    returnFamily.lowerForcing (sample.chart n)
      (sample.basePoint n, sample.tangent n)
  let upperForcing : ℕ → ℝ := fun n ↦
    returnFamily.upperForcing (sample.chart n)
      (sample.basePoint n, sample.tangent n)
  obtain ⟨hlowerMultiplierTendsto, hupperMultiplierTendsto⟩ :=
    returnFamily.sampled_multipliers_tendsto_one
      hK hradius sample hbasePoint htangent
  have hlowerMultiplierNonneg : ∀ᶠ n in atTop,
      0 ≤ lowerMultiplier n := by
    have hpos := hlowerMultiplierTendsto.eventually
      (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))
    exact hpos.mono fun _ h ↦ h.le
  have hupperMultiplierNonneg : ∀ᶠ n in atTop,
      0 ≤ upperMultiplier n := by
    have hpos := hupperMultiplierTendsto.eventually
      (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))
    exact hpos.mono fun _ h ↦ h.le
  obtain ⟨hlowerForcingNonneg, hupperForcingNonneg⟩ :=
    returnFamily.eventually_sampled_forcings_nonnegative
      hK hradius sample hbasePoint htangent
  have htube : ∀ᶠ n in atTop,
      (sample.basePoint n, sample.tangent n) ∈
        K ×ˢ Metric.closedBall (0 : E) radius := by
    have hsmall : ∀ᶠ n in atTop, ‖sample.tangent n‖ < radius := by
      have hball := htangent.eventually
        (Metric.ball_mem_nhds (0 : E) hradius)
      simpa only [Metric.mem_ball, dist_zero_right] using hball
    filter_upwards [hsmall] with n hn
    exact ⟨hbasePoint n, by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hn.le⟩
  have hlowerReturn : ∀ᶠ n in atTop,
      data.lowerReturnedNormal n =
        lowerMultiplier n * data.lowerIncomingNormal n +
          sixNodeUpperRootGapWeight lam (sigma n) *
            data.upperIncomingNormal n ^ 2 * lowerForcing n := by
    filter_upwards [htube] with n hn
    have h := returnFamily.lower_return (sample.chart n)
      (sample.basePoint n, sample.tangent n) hn
    rw [hlowerReturned, hlowerNormal, hupperGap, hupperNormal] at h
    simpa only [lowerMultiplier, lowerForcing] using h
  have hupperReturn : ∀ᶠ n in atTop,
      data.upperReturnedNormal n =
        upperMultiplier n * data.upperIncomingNormal n +
          sixNodeLowerRootGapWeight lam (rho n) *
            data.lowerIncomingNormal n ^ 2 * upperForcing n := by
    filter_upwards [htube] with n hn
    have h := returnFamily.upper_return (sample.chart n)
      (sample.basePoint n, sample.tangent n) hn
    rw [hupperReturned, hupperNormal, hlowerGap, hlowerNormal] at h
    simpa only [upperMultiplier, upperForcing] using h
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hlowerReturn.and (hupperReturn.and
      (hlowerMultiplierNonneg.and (hupperMultiplierNonneg.and
        (hlowerForcingNonneg.and hupperForcingNonneg)))))
  let recurrence : NonnegativeReturnedNormalRecurrence (data.shift N) := {
    multiplierRho := fun n ↦ lowerMultiplier (N + n)
    multiplierSigma := fun n ↦ upperMultiplier (N + n)
    forcingCoeffRho := fun n ↦ lowerForcing (N + n)
    forcingCoeffSigma := fun n ↦ upperForcing (N + n)
    multiplierRho_nonneg := fun n ↦
      (hN (N + n) (Nat.le_add_right N n)).2.2.1
    multiplierSigma_nonneg := fun n ↦
      (hN (N + n) (Nat.le_add_right N n)).2.2.2.1
    forcingCoeffRho_nonneg := fun n ↦
      (hN (N + n) (Nat.le_add_right N n)).2.2.2.2.1
    forcingCoeffSigma_nonneg := fun n ↦
      (hN (N + n) (Nat.le_add_right N n)).2.2.2.2.2
    lower_returned_recurrence := fun n ↦ by
      have h := (hN (N + n) (Nat.le_add_right N n)).1
      simpa only [shift_lowerReturnedNormal, shift_lowerIncomingNormal,
        shift_upperIncomingNormal] using h
    upper_returned_recurrence := fun n ↦ by
      have h := (hN (N + n) (Nat.le_add_right N n)).2.1
      simpa only [shift_upperReturnedNormal, shift_upperIncomingNormal,
        shift_lowerIncomingNormal] using h }
  refine ⟨N, recurrence, ?_, ?_⟩
  · have h := hlowerMultiplierTendsto.comp (tendsto_add_atTop_nat N)
    simpa only [recurrence, Function.comp_def, Nat.add_comm] using h
  · have h := hupperMultiplierTendsto.comp (tendsto_add_atTop_nat N)
    simpa only [recurrence, Function.comp_def, Nat.add_comm] using h

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
