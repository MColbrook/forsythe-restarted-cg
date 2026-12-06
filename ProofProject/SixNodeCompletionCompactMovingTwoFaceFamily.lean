module

public import ProofProject.SixNodeCompletionSignedEndpointFamilySampling
public import ProofProject.SixNodeCompletionFactorSequenceShift
public import ProofProject.SixNodeCompletionOneSidedRootConvergence
public import ProofProject.SixNodeCompletionRootRecovery

@[expose] public section


/-!
# Uniform recentring on a compact family of two-face configurations

The original and shifted sequences share a compact set of base points.
A common ball about the zero section gives the joint weight chart for their tangents.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped BigOperators Topology

set_option maxHeartbeats 2000000

/-- A convergent sequence of clean coordinate-fixed bases and its vanishing
actual tangent have one shifted ordinary joint-chart tube, with the compact
base set and every piece of recentered orbit data retained explicitly.

This is the largest uniform package furnished by the existing clean-chart
compactness API; no signed endpoint coefficients are selected here. -/
theorem exists_compactRecentered_sixNodeOrbitJointSourceTail
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {v : ℕ → Fin 6 → ℝ}
    (hSum : ∀ n, ∑ i : Fin 6, v n i = 1)
    (base : ℕ → SixNodeCleanFixedSheetWeight lam)
    (baseData : SixNodeOrbitJointBaseData lam v base)
    {baseLimit : SixNodeCleanFixedSheetWeight lam}
    (hbase : Tendsto base atTop (nhds baseLimit))
    (htangent : Tendsto
      (fun n ↦ SixNodeOrbitJointBaseData.tangent hSum base n)
      atTop (nhds 0)) :
    ∃ K : Set (SixNodeCleanFixedSheetWeight lam),
      IsCompact K ∧
      (∀ n, base n ∈ K) ∧
      ∃ N : ℕ, ∃ epsilon : ℝ, 0 < epsilon ∧
        ∃ center : ℕ → SixNodeCleanFixedSheetWeight lam,
          SixNodeOrbitJointBaseData lam
              (fun n ↦ v (N + n)) (fun n ↦ base (N + n)) ∧
          (∀ n, base (N + n) ∈ K) ∧
          (∀ n (z : SixNodeProbabilityTangent), ‖z‖ < epsilon →
            SixNodeJointChartSource hlam (center n)
              (base (N + n) : Fin 6 → ℝ) z) ∧
          (∀ n,
            ‖SixNodeOrbitJointBaseData.tangent
              (fun n ↦ hSum (N + n)) (fun n ↦ base (N + n)) n‖ <
                epsilon) ∧
          SixNodeOrbitJointChartData hlam
            (fun n ↦ hSum (N + n)) (fun n ↦ base (N + n)) center := by
  let K : Set (SixNodeCleanFixedSheetWeight lam) :=
    insert baseLimit (Set.range base)
  have hK : IsCompact K := hbase.isCompact_insert_range
  have hbaseK : ∀ n, base n ∈ K := fun n ↦
    Set.mem_insert_iff.mpr (Or.inr ⟨n, rfl⟩)
  obtain ⟨N, epsilon, hepsilon, center, hbaseDataTail,
      hsource, hsmall, hjoint⟩ :=
    exists_shifted_sixNodeOrbitJointSourceTube_of_tendsto_cleanBase
      hlam hSum base baseData hbase htangent
  exact ⟨K, hK, hbaseK, N, epsilon, hepsilon, center,
    hbaseDataTail, fun n ↦ hbaseK (N + n), hsource, hsmall, hjoint⟩

/-! ## A global signed Hadamard division is exactly a finite family -/

namespace SixNodeSignedEndpointHadamardColonDivision

/-- Restrict a signed Hadamard-colon division to a smaller retained set. -/
noncomputable def restrict
    {S : Type*} [TopologicalSpace S]
    {coord : SixNodeSignedEndpointSourceCoordinates S}
    {U V : Set S}
    (division : SixNodeSignedEndpointHadamardColonDivision coord U)
    (hVU : V ⊆ U) :
    SixNodeSignedEndpointHadamardColonDivision coord V where
  lowerA := division.lowerA
  lowerB := division.lowerB
  upperA := division.upperA
  upperB := division.upperB
  lowerA_continuousOn := division.lowerA_continuousOn.mono hVU
  lowerB_continuousOn := division.lowerB_continuousOn.mono hVU
  upperA_continuousOn := division.upperA_continuousOn.mono hVU
  upperB_continuousOn := division.upperB_continuousOn.mono hVU
  lower_divided_return := fun p hp ↦
    division.lower_divided_return p (hVU hp)
  upper_divided_return := fun p hp ↦
    division.upper_divided_return p (hVU hp)
  lowerA_fixed_jet := fun p hp ↦
    division.lowerA_fixed_jet p (hVU hp)
  upperA_fixed_jet := fun p hp ↦
    division.upperA_fixed_jet p (hVU hp)

/-- Slice a chart-indexed signed Hadamard-colon division into the
four canonical endpoint charts. This is a data-preserving adapter: the
amplitude recovery, colon equations, continuity, and zero-section principal
products are precisely fields of the existing division structure.

Consequently, after this lemma the finite-family obstruction is
only the existence of one such division on the common chart-indexed tube. -/
noncomputable def toFiniteSignedEndpointColonFamily
    {B E : Type*} [TopologicalSpace B] [TopologicalSpace E] [Zero E]
    {K : Set B} {L : Set E}
    (hzero : (0 : E) ∈ L)
    (coord : SixNodeSignedEndpointSourceCoordinates
      ((SixNodeSignedEndpointChartIndex × B) × E))
    (division : SixNodeSignedEndpointHadamardColonDivision coord
      (((Set.univ : Set SixNodeSignedEndpointChartIndex) ×ˢ K) ×ˢ L))
    (hnormal_zero : ∀ j b, b ∈ K →
      coord.zRho ((j, b), 0) = 0 ∧
        coord.zSigma ((j, b), 0) = 0) :
    SixNodeFiniteSignedEndpointColonFamily B E K L := by
  let embed (j : SixNodeSignedEndpointChartIndex) :
      B × E → (SixNodeSignedEndpointChartIndex × B) × E :=
    fun p ↦ ((j, p.1), p.2)
  have hembedContinuous (j : SixNodeSignedEndpointChartIndex) :
      Continuous (embed j) := by
    dsimp only [embed]
    fun_prop
  have hembedMapsTo (j : SixNodeSignedEndpointChartIndex) :
      Set.MapsTo (embed j) (K ×ˢ L)
        (((Set.univ : Set SixNodeSignedEndpointChartIndex) ×ˢ K) ×ˢ L) := by
    intro p hp
    exact ⟨⟨Set.mem_univ j, hp.1⟩, hp.2⟩
  have hcontinuous
      (f : ((SixNodeSignedEndpointChartIndex × B) × E) → ℝ)
      (hf : ContinuousOn f
        (((Set.univ : Set SixNodeSignedEndpointChartIndex) ×ˢ K) ×ˢ L))
      (j : SixNodeSignedEndpointChartIndex) :
      ContinuousOn (fun p ↦ f ((j, p.1), p.2)) (K ×ˢ L) := by
    simpa only [Function.comp_def, embed] using
      hf.comp (hembedContinuous j).continuousOn (hembedMapsTo j)
  exact {
    lowerAmplitude := fun j p ↦ coord.x ((j, p.1), p.2)
    upperAmplitude := fun j p ↦ coord.y ((j, p.1), p.2)
    lowerUnit := fun j p ↦ coord.uRho ((j, p.1), p.2)
    upperUnit := fun j p ↦ coord.uSigma ((j, p.1), p.2)
    lowerGap := fun j p ↦ coord.dRho ((j, p.1), p.2)
    upperGap := fun j p ↦ coord.dSigma ((j, p.1), p.2)
    lowerNormal := fun j p ↦ coord.zRho ((j, p.1), p.2)
    upperNormal := fun j p ↦ coord.zSigma ((j, p.1), p.2)
    lowerIncrement := fun j p ↦ coord.rhoIncrement ((j, p.1), p.2)
    upperIncrement := fun j p ↦ coord.sigmaIncrement ((j, p.1), p.2)
    lowerPrimary := fun j p ↦ division.lowerA ((j, p.1), p.2)
    upperPrimary := fun j p ↦ division.upperA ((j, p.1), p.2)
    lowerTransverse := fun j p ↦ division.lowerB ((j, p.1), p.2)
    upperTransverse := fun j p ↦ division.upperB ((j, p.1), p.2)
    lowerNominal := fun j b ↦ coord.lowerPrincipal ((j, b), 0)
    upperNominal := fun j b ↦ coord.upperPrincipal ((j, b), 0)
    lowerPrimary_continuousOn := fun j ↦
      hcontinuous division.lowerA division.lowerA_continuousOn j
    upperPrimary_continuousOn := fun j ↦
      hcontinuous division.upperA division.upperA_continuousOn j
    lowerTransverse_continuousOn := fun j ↦
      hcontinuous division.lowerB division.lowerB_continuousOn j
    upperTransverse_continuousOn := fun j ↦
      hcontinuous division.upperB division.upperB_continuousOn j
    lower_zero_principal_product := by
      intro j b hb
      exact division.lowerA_fixed_jet ((j, b), 0)
        ⟨⟨Set.mem_univ j, hb⟩, hzero⟩
        (hnormal_zero j b hb).1 (hnormal_zero j b hb).2
    upper_zero_principal_product := by
      intro j b hb
      exact division.upperA_fixed_jet ((j, b), 0)
        ⟨⟨Set.mem_univ j, hb⟩, hzero⟩
        (hnormal_zero j b hb).1 (hnormal_zero j b hb).2
    lower_amplitude_recovery := by
      intro j p _hp
      simpa only [mul_comm] using coord.x_sq ((j, p.1), p.2)
    upper_amplitude_recovery := by
      intro j p _hp
      simpa only [mul_comm] using coord.y_sq ((j, p.1), p.2)
    lower_gap_colon := by
      intro j p hp
      exact division.lower_divided_return ((j, p.1), p.2)
        ⟨⟨Set.mem_univ j, hp.1⟩, hp.2⟩
    upper_gap_colon := by
      intro j p hp
      exact division.upper_divided_return ((j, p.1), p.2)
        ⟨⟨Set.mem_univ j, hp.1⟩, hp.2⟩ }

/-- The weakest useful local parametric form of the missing signed theorem.
A division on any open neighbourhood of the compact chart-indexed zero
section restricts to one positive closed tube and hence gives a four-chart finite family. Thus no global domain and no prescribed radius
are needed from the analytic construction. -/
theorem exists_radius_toFiniteSignedEndpointColonFamily_of_open
    {B E : Type*} [TopologicalSpace B] [PseudoMetricSpace E] [Zero E]
    {K : Set B} (hK : IsCompact K)
    (coord : SixNodeSignedEndpointSourceCoordinates
      ((SixNodeSignedEndpointChartIndex × B) × E))
    {U : Set ((SixNodeSignedEndpointChartIndex × B) × E)}
    (hU : IsOpen U)
    (hzeroSection : ∀ j b, b ∈ K → ((j, b), (0 : E)) ∈ U)
    (division : SixNodeSignedEndpointHadamardColonDivision coord U)
    (hnormal_zero : ∀ j b, b ∈ K →
      coord.zRho ((j, b), 0) = 0 ∧
        coord.zSigma ((j, b), 0) = 0) :
    ∃ radius : ℝ, 0 < radius ∧
      Nonempty (SixNodeFiniteSignedEndpointColonFamily B E K
        (Metric.closedBall (0 : E) radius)) := by
  let A : Set (SixNodeSignedEndpointChartIndex × B) :=
    (Set.univ : Set SixNodeSignedEndpointChartIndex) ×ˢ K
  have hindex : IsCompact
      (Set.univ : Set SixNodeSignedEndpointChartIndex) :=
    Set.toFinite
      (Set.univ : Set SixNodeSignedEndpointChartIndex) |>.isCompact
  have hA : IsCompact A := hindex.prod hK
  have hAzero : A ×ˢ ({0} : Set E) ⊆ U := by
    rintro ⟨⟨j, b⟩, z⟩ ⟨⟨_juniv, hb⟩, hz⟩
    have hz' : z = 0 := by
      simpa only [Set.mem_singleton_iff] using hz
    subst z
    exact hzeroSection j b hb
  obtain ⟨W, V, hWopen, hVopen, hAW, hzeroV, hWV⟩ :=
    generalized_tube_lemma hA isCompact_singleton hU hAzero
  have hzeroMem : (0 : E) ∈ V :=
    hzeroV (Set.mem_singleton 0)
  obtain ⟨r, hr, hballV⟩ :=
    Metric.isOpen_iff.mp hVopen 0 hzeroMem
  let radius : ℝ := r / 2
  have hradius : 0 < radius := div_pos hr (by norm_num)
  have hclosedBall : Metric.closedBall (0 : E) radius ⊆
      Metric.ball 0 r := by
    exact Metric.closedBall_subset_ball (by
      dsimp only [radius]
      linarith)
  have htube : A ×ˢ Metric.closedBall (0 : E) radius ⊆ U := by
    intro p hp
    apply hWV
    exact ⟨hAW hp.1, hballV (hclosedBall hp.2)⟩
  let restricted : SixNodeSignedEndpointHadamardColonDivision coord
      (A ×ˢ Metric.closedBall (0 : E) radius) :=
    division.restrict htube
  have hzeroBall : (0 : E) ∈ Metric.closedBall 0 radius := by
    simp only [Metric.mem_closedBall, dist_self, hradius.le]
  refine ⟨radius, hradius, ⟨?_⟩⟩
  exact toFiniteSignedEndpointColonFamily
    hzeroBall coord restricted hnormal_zero

end SixNodeSignedEndpointHadamardColonDivision

/-! ## A finite-family tail -/

namespace SixNodeFiniteSignedEndpointColonFamily

/-- The zero-section primary identities of a finite signed-endpoint family
persist on one common tube around the compact base.  The radius is uniform
both in the base point and in the four discrete endpoint charts. -/
theorem exists_uniform_primary_closeness_radius
    {B E : Type*} [PseudoMetricSpace B]
    [NormedAddCommGroup E] [ProperSpace E]
    {K : Set B} (hK : IsCompact K) {radius : ℝ} (hradius : 0 < radius)
    (family : SixNodeFiniteSignedEndpointColonFamily B E K
      (Metric.closedBall (0 : E) radius))
    {lowerRate upperRate : ℝ}
    (hlowerRate : 0 < lowerRate) (hupperRate : 0 < upperRate) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ radius ∧
      ∀ j b, b ∈ K → ∀ z : E, ‖z‖ < delta →
        |family.lowerPrimary j (b, z) - family.lowerNominal j b| ≤
            lowerRate / 2 ∧
          |family.upperPrimary j (b, z) - family.upperNominal j b| ≤
            upperRate / 2 := by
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
  obtain ⟨delta, hdelta, hdeltaRadius, hclose⟩ :=
    exists_uniform_primary_closeness_radius_of_compact_zeroSection
      hfamilyK hradius
      (sixNodeSignedEndpointFamilyLift family.lowerPrimary)
      (sixNodeSignedEndpointFamilyLift family.upperPrimary)
      (sixNodeSignedEndpointNominalFamilyLift family.lowerNominal)
      (sixNodeSignedEndpointNominalFamilyLift family.upperNominal)
      (continuousOn_sixNodeSignedEndpointFamilyLift
        family.lowerPrimary family.lowerPrimary_continuousOn)
      (continuousOn_sixNodeSignedEndpointFamilyLift
        family.upperPrimary family.upperPrimary_continuousOn)
      (fun p hp ↦ family.lower_zero_principal_product p.1 p.2 hp.2)
      (fun p hp ↦ family.upper_zero_principal_product p.1 p.2 hp.2)
      hlowerRate hupperRate
  refine ⟨delta, hdelta, hdeltaRadius, ?_⟩
  intro j b hb z hz
  simpa [sixNodeSignedEndpointFamilyLift,
    sixNodeSignedEndpointNominalFamilyLift] using
      hclose (j, b) ⟨Set.mem_univ j, hb⟩ z hz

end SixNodeFiniteSignedEndpointColonFamily

/-! ## Uniformization of four pointwise germs along a completion tail -/

/-- Any neighbourhood property available for each of the four fixed signed
germs holds eventually along a completion sequence with chartwise masked
convergence.  In particular this transports the eventual amplitude-recovery
and recovered gap-colon identities supplied by the pointwise divisions. -/
theorem eventually_pointwiseSignedEndpointGerm_property_of_masked_tendsto
    {X : Type*} [TopologicalSpace X]
    (chart : ℕ → SixNodeSignedEndpointChartIndex)
    (point : ℕ → X)
    (center : SixNodeSignedEndpointChartIndex → X)
    (hpoint : ∀ j, Tendsto
      (fun n ↦ if chart n = j then point n else center j)
      atTop (nhds (center j)))
    (P : SixNodeSignedEndpointChartIndex → X → Prop)
    (hP : ∀ j, ∀ᶠ x in nhds (center j), P j x) :
    ∀ᶠ n in atTop, P (chart n) (point n) := by
  classical
  have hall : ∀ᶠ n in atTop, ∀ j,
      P j (if chart n = j then point n else center j) := by
    rw [Filter.eventually_all]
    intro j
    exact (hpoint j).eventually (hP j)
  filter_upwards [hall] with n hn
  have h := hn (chart n)
  rw [if_pos rfl] at h
  exact h

/-- Joint continuity on a moving-base tube is stronger than what is needed
for a single completion sequence.  For the four canonical signed endpoint
choices, continuity at each fixed germ center and convergence of the
corresponding masked subsequence already give one transverse bound and both
primary half-rate estimates after a common shift.

The masked sequence is equal to the sampled target on blocks using chart
`j`, and is equal to the center of `j` on all other blocks.  Thus its
convergence is exactly the useful chartwise formulation even when the chart
choice changes infinitely often. -/
theorem exists_tail_uniformBounds_of_pointwiseSignedEndpointGerms
    {X : Type*} [TopologicalSpace X]
    (chart : ℕ → SixNodeSignedEndpointChartIndex)
    (point : ℕ → X)
    (center : SixNodeSignedEndpointChartIndex → X)
    (hpoint : ∀ j, Tendsto
      (fun n ↦ if chart n = j then point n else center j)
      atTop (nhds (center j)))
    (lowerPrimary upperPrimary lowerTransverse upperTransverse :
      SixNodeSignedEndpointChartIndex → X → ℝ)
    (hlowerPrimaryContinuous : ∀ j,
      ContinuousAt (lowerPrimary j) (center j))
    (hupperPrimaryContinuous : ∀ j,
      ContinuousAt (upperPrimary j) (center j))
    (hlowerTransverseContinuous : ∀ j,
      ContinuousAt (lowerTransverse j) (center j))
    (hupperTransverseContinuous : ∀ j,
      ContinuousAt (upperTransverse j) (center j))
    (lowerNominal upperNominal :
      SixNodeSignedEndpointChartIndex → ℝ)
    (hlowerZero : ∀ j,
      lowerPrimary j (center j) = lowerNominal j)
    (hupperZero : ∀ j,
      upperPrimary j (center j) = upperNominal j)
    (lowerReference upperReference : ℕ → ℝ)
    (hlowerReference : Tendsto
      (fun n ↦ lowerReference n - lowerNominal (chart n))
      atTop (nhds 0))
    (hupperReference : Tendsto
      (fun n ↦ upperReference n - upperNominal (chart n))
      atTop (nhds 0))
    {lowerRate upperRate : ℝ}
    (hlowerRate : 0 < lowerRate) (hupperRate : 0 < upperRate) :
    ∃ N : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ n,
      |lowerTransverse (chart (N + n)) (point (N + n))| ≤ M ∧
      |upperTransverse (chart (N + n)) (point (N + n))| ≤ M ∧
      |lowerPrimary (chart (N + n)) (point (N + n)) -
          lowerReference (N + n)| ≤ lowerRate / 2 ∧
      |upperPrimary (chart (N + n)) (point (N + n)) -
          upperReference (N + n)| ≤ upperRate / 2 := by
  classical
  have hclose
      (f : SixNodeSignedEndpointChartIndex → X → ℝ)
      (hf : ∀ j, ContinuousAt (f j) (center j))
      {eta : ℝ} (heta : 0 < eta) :
      ∀ᶠ n in atTop, ∀ j,
        |f j (if chart n = j then point n else center j) -
            f j (center j)| < eta := by
    rw [Filter.eventually_all]
    intro j
    have ht : Tendsto
        (fun n ↦ f j (if chart n = j then point n else center j))
        atTop (nhds (f j (center j))) :=
      Filter.Tendsto.comp (hf j) (hpoint j)
    have hball := ht.eventually
      (Metric.ball_mem_nhds (f j (center j)) heta)
    simpa only [Metric.mem_ball, Real.dist_eq] using hball
  have hlowerPrimaryClose := hclose lowerPrimary
    hlowerPrimaryContinuous (eta := lowerRate / 4)
      (div_pos hlowerRate (by norm_num))
  have hupperPrimaryClose := hclose upperPrimary
    hupperPrimaryContinuous (eta := upperRate / 4)
      (div_pos hupperRate (by norm_num))
  have hlowerTransverseClose := hclose lowerTransverse
    hlowerTransverseContinuous (eta := 1) (by norm_num)
  have hupperTransverseClose := hclose upperTransverse
    hupperTransverseContinuous (eta := 1) (by norm_num)
  have hlowerReferenceClose : ∀ᶠ n in atTop,
      |lowerReference n - lowerNominal (chart n)| < lowerRate / 4 := by
    have hball := hlowerReference.eventually
      (Metric.ball_mem_nhds (0 : ℝ) (ε := lowerRate / 4)
        (div_pos hlowerRate (by norm_num)))
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hball
  have hupperReferenceClose : ∀ᶠ n in atTop,
      |upperReference n - upperNominal (chart n)| < upperRate / 4 := by
    have hball := hupperReference.eventually
      (Metric.ball_mem_nhds (0 : ℝ) (ε := upperRate / 4)
        (div_pos hupperRate (by norm_num)))
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hball
  let localBound : SixNodeSignedEndpointChartIndex → ℝ := fun j ↦
    |lowerTransverse j (center j)| +
      |upperTransverse j (center j)| + 2
  let M : ℝ := ∑ j, localBound j
  have hlocalNonneg : ∀ j, 0 ≤ localBound j := by
    intro j
    dsimp only [localBound]
    positivity
  have hM : 0 ≤ M := by
    exact Finset.sum_nonneg fun j _ ↦ hlocalNonneg j
  have hlocal_le (j : SixNodeSignedEndpointChartIndex) :
      localBound j ≤ M := by
    exact Finset.single_le_sum (fun k _ ↦ hlocalNonneg k)
      (Finset.mem_univ j)
  have hEventually : ∀ᶠ n in atTop,
      |lowerTransverse (chart n) (point n)| ≤ M ∧
      |upperTransverse (chart n) (point n)| ≤ M ∧
      |lowerPrimary (chart n) (point n) - lowerReference n| ≤
          lowerRate / 2 ∧
      |upperPrimary (chart n) (point n) - upperReference n| ≤
          upperRate / 2 := by
    filter_upwards [hlowerPrimaryClose, hupperPrimaryClose,
      hlowerTransverseClose, hupperTransverseClose,
      hlowerReferenceClose, hupperReferenceClose] with n
        hLP hUP hLT hUT hLR hUR
    let j := chart n
    have hLP' := hLP j
    have hUP' := hUP j
    have hLT' := hLT j
    have hUT' := hUT j
    simp only [j, if_true] at hLP' hUP' hLT' hUT'
    rw [hlowerZero j] at hLP'
    rw [hupperZero j] at hUP'
    change |lowerReference n - lowerNominal j| < lowerRate / 4 at hLR
    change |upperReference n - upperNominal j| < upperRate / 4 at hUR
    have hlocal := hlocal_le j
    dsimp only [localBound] at hlocal
    have hlowerTriangle :
        |lowerTransverse j (point n)| ≤
          |lowerTransverse j (point n) -
              lowerTransverse j (center j)| +
            |lowerTransverse j (center j)| := by
      calc
        |lowerTransverse j (point n)| =
            |(lowerTransverse j (point n) -
                lowerTransverse j (center j)) +
              lowerTransverse j (center j)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have hupperTriangle :
        |upperTransverse j (point n)| ≤
          |upperTransverse j (point n) -
              upperTransverse j (center j)| +
            |upperTransverse j (center j)| := by
      calc
        |upperTransverse j (point n)| =
            |(upperTransverse j (point n) -
                upperTransverse j (center j)) +
              upperTransverse j (center j)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have hlowerBound : |lowerTransverse j (point n)| ≤ M := by
      linarith [abs_nonneg (upperTransverse j (center j))]
    have hupperBound : |upperTransverse j (point n)| ≤ M := by
      linarith [abs_nonneg (lowerTransverse j (center j))]
    have hlowerPrimaryBound :
        |lowerPrimary j (point n) - lowerReference n| ≤
          lowerRate / 2 := by
      rw [show lowerPrimary j (point n) - lowerReference n =
        (lowerPrimary j (point n) - lowerNominal j) -
          (lowerReference n - lowerNominal j) by ring]
      exact (abs_sub _ _).trans (by linarith)
    have hupperPrimaryBound :
        |upperPrimary j (point n) - upperReference n| ≤
          upperRate / 2 := by
      rw [show upperPrimary j (point n) - upperReference n =
        (upperPrimary j (point n) - upperNominal j) -
          (upperReference n - upperNominal j) by ring]
      exact (abs_sub _ _).trans (by linarith)
    exact ⟨hlowerBound, hupperBound,
      hlowerPrimaryBound, hupperPrimaryBound⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hEventually
  refine ⟨N, M, hM, ?_⟩
  intro n
  exact hN (N + n) (Nat.le_add_right N n)

namespace SixNodePseudoOrbitFactorSequenceData

/-- A finite signed-endpoint family only has to represent a
completion orbit eventually. If its sampled transverse coordinate tends to
the zero section, compactness supplies one common primary radius and one
common transverse bound; discarding the finite prefix then gives the exact
uniform current/return normal form.

Unlike the radius theorem in `SixNodeCompletionSignedEndpointFamilySampling`,
this statement has no all-time smallness premise. This is the tail form
needed by an actual completion orbit. -/
theorem
    exists_shift_nonempty_uniformCurrentReturnRootNormalForm_of_finiteSignedEndpointFamily_tendsto
    {B E : Type*} [PseudoMetricSpace B]
    [NormedAddCommGroup E] [ProperSpace E]
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (base center : ℕ → SixNodeCleanFixedSheetWeight lam)
    (baseData : SixNodeOrbitJointBaseData lam w base)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hsource : ∀ n (z : SixNodeProbabilityTangent), ‖z‖ < epsilon →
      SixNodeJointChartSource hord.injective (center n)
        (base n : Fin 6 → ℝ) z)
    (hordinarySmall : ∀ n,
      ‖SixNodeOrbitJointBaseData.tangent hSum base n‖ < epsilon)
    {K : Set B} (hK : IsCompact K) {radius : ℝ}
    (hradius : 0 < radius)
    (family : SixNodeFiniteSignedEndpointColonFamily B E K
      (Metric.closedBall (0 : E) radius))
    (sample : SixNodeFiniteSignedEndpointCompletionSampling B E)
    (hbasePoint : ∀ n, sample.basePoint n ∈ K)
    (hsampleTangent : Tendsto sample.tangent atTop (nhds 0))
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
    ∃ N : ℕ, Nonempty
      (UniformCurrentReturnRootNormalForm hord (data.shift N)) := by
  obtain ⟨delta, hdelta, hdeltaRadius, hprimary⟩ :=
    family.exists_uniform_primary_closeness_radius hK hradius
      (sixNodeLowerRootPrincipalRate_pos hord)
      (sixNodeUpperRootPrincipalRate_pos hord)
  obtain ⟨M, hM, hlowerTransverseBound, hupperTransverseBound⟩ :=
    family.exists_transverse_finiteMaximum_bound hK
      (isCompact_closedBall (0 : E) radius)
  have heventuallySmall : ∀ᶠ n in atTop,
      ‖sample.tangent n‖ < delta := by
    have hball := hsampleTangent.eventually
      (Metric.ball_mem_nhds (0 : E) hdelta)
    simpa only [Metric.mem_ball, dist_zero_right] using hball
  obtain ⟨N, hN⟩ := eventually_atTop.mp heventuallySmall
  let sampleTail : SixNodeFiniteSignedEndpointCompletionSampling B E := {
    chart := fun n ↦ sample.chart (N + n)
    basePoint := fun n ↦ sample.basePoint (N + n)
    tangent := fun n ↦ sample.tangent (N + n) }
  have hsampleSmall (n : ℕ) : ‖sampleTail.tangent n‖ < delta := by
    simpa only [sampleTail] using hN (N + n) (Nat.le_add_right N n)
  have hbasePointTail (n : ℕ) : sampleTail.basePoint n ∈ K := by
    simpa only [sampleTail] using hbasePoint (N + n)
  have htangentTail (n : ℕ) : sampleTail.tangent n ∈
      Metric.closedBall (0 : E) radius := by
    have hn : ‖sampleTail.tangent n‖ ≤ radius :=
      (hsampleSmall n).le.trans hdeltaRadius
    simpa [Metric.mem_closedBall, dist_eq_norm] using hn
  have hlowerGapTail (n : ℕ) :
      family.lowerGap (sampleTail.chart n)
          (sampleTail.basePoint n, sampleTail.tangent n) =
        sixNodeLowerRootGapWeight lam (rho (N + n)) := by
    simpa only [sampleTail] using hlowerGap (N + n)
  have hupperGapTail (n : ℕ) :
      family.upperGap (sampleTail.chart n)
          (sampleTail.basePoint n, sampleTail.tangent n) =
        sixNodeUpperRootGapWeight lam (sigma (N + n)) := by
    simpa only [sampleTail] using hupperGap (N + n)
  have hlowerNormalTail (n : ℕ) :
      family.lowerNormal (sampleTail.chart n)
          (sampleTail.basePoint n, sampleTail.tangent n) =
        (data.shift N).lowerIncomingNormal n := by
    simpa only [sampleTail, shift_lowerIncomingNormal] using
      hlowerNormal (N + n)
  have hupperNormalTail (n : ℕ) :
      family.upperNormal (sampleTail.chart n)
          (sampleTail.basePoint n, sampleTail.tangent n) =
        (data.shift N).upperIncomingNormal n := by
    simpa only [sampleTail, shift_upperIncomingNormal] using
      hupperNormal (N + n)
  have hlowerIncrementTail (n : ℕ) :
      family.lowerIncrement (sampleTail.chart n)
          (sampleTail.basePoint n, sampleTail.tangent n) =
        rhoReturn (N + n) - rho (N + n) := by
    simpa only [sampleTail] using hlowerIncrement (N + n)
  have hupperIncrementTail (n : ℕ) :
      family.upperIncrement (sampleTail.chart n)
          (sampleTail.basePoint n, sampleTail.tangent n) =
        sigmaReturn (N + n) - sigma (N + n) := by
    simpa only [sampleTail] using hupperIncrement (N + n)
  have hcolon :
      (∀ n,
        rhoReturn (N + n) - rho (N + n) =
          sixNodeLowerRootGapWeight lam (rho (N + n)) *
            ((data.shift N).lowerIncomingNormal n *
                sampleTail.lowerPrimaryCoeff family n +
              sixNodeUpperRootGapWeight lam (sigma (N + n)) *
                (data.shift N).upperIncomingNormal n ^ 2 *
                  sampleTail.lowerTransverseCoeff family n)) ∧
        ∀ n,
          sigmaReturn (N + n) - sigma (N + n) =
            sixNodeUpperRootGapWeight lam (sigma (N + n)) *
              ((data.shift N).upperIncomingNormal n *
                  sampleTail.upperPrimaryCoeff family n +
                sixNodeLowerRootGapWeight lam (rho (N + n)) *
                  (data.shift N).lowerIncomingNormal n ^ 2 *
                    sampleTail.upperTransverseCoeff family n) := by
    exact SixNodeFiniteSignedEndpointCompletionSampling.return_gapColon_equations
      (data := data.shift N) (family := family) sampleTail
      hbasePointTail htangentTail hlowerGapTail hupperGapTail
      hlowerNormalTail hupperNormalTail hlowerIncrementTail
      hupperIncrementTail
  have hlowerTransverseTail (n : ℕ) :
      |sampleTail.lowerTransverseCoeff family n| ≤ M := by
    exact hlowerTransverseBound (sampleTail.chart n)
      (sampleTail.basePoint n, sampleTail.tangent n)
      ⟨hbasePointTail n, htangentTail n⟩
  have hupperTransverseTail (n : ℕ) :
      |sampleTail.upperTransverseCoeff family n| ≤ M := by
    exact hupperTransverseBound (sampleTail.chart n)
      (sampleTail.basePoint n, sampleTail.tangent n)
      ⟨hbasePointTail n, htangentTail n⟩
  have hlowerPrimaryTail (n : ℕ) :
      |sampleTail.lowerPrimaryCoeff family n -
          sixNodeLowerRootPrincipalCoefficient lam
            (base (N + n) : Fin 6 → ℝ)
            (rho (N + n)) (sigma (N + n))| ≤
        sixNodeLowerRootPrincipalRate lam / 2 := by
    have h := (hprimary (sampleTail.chart n) (sampleTail.basePoint n)
      (hbasePointTail n) (sampleTail.tangent n) (hsampleSmall n)).1
    rw [hlowerNominal (N + n)]
    exact h
  have hupperPrimaryTail (n : ℕ) :
      |sampleTail.upperPrimaryCoeff family n -
          sixNodeUpperRootPrincipalCoefficient lam
            (base (N + n) : Fin 6 → ℝ)
            (rho (N + n)) (sigma (N + n))| ≤
        sixNodeUpperRootPrincipalRate lam / 2 := by
    have h := (hprimary (sampleTail.chart n) (sampleTail.basePoint n)
      (hbasePointTail n) (sampleTail.tangent n) (hsampleSmall n)).2
    rw [hupperNominal (N + n)]
    exact h
  let hSumTail : ∀ n, ∑ i : Fin 6, w (N + n) i = 1 :=
    fun n ↦ hSum (N + n)
  let baseTail : ℕ → SixNodeCleanFixedSheetWeight lam :=
    fun n ↦ base (N + n)
  let centerTail : ℕ → SixNodeCleanFixedSheetWeight lam :=
    fun n ↦ center (N + n)
  have hbaseDataTail : SixNodeOrbitJointBaseData lam
      (fun n ↦ w (N + n)) baseTail := by
    intro n
    exact baseData (N + n)
  have hsourceTail : ∀ n (z : SixNodeProbabilityTangent),
      ‖z‖ < epsilon →
        SixNodeJointChartSource hord.injective (centerTail n)
          (baseTail n : Fin 6 → ℝ) z := by
    intro n z hz
    exact hsource (N + n) z hz
  have hordinarySmallTail : ∀ n,
      ‖SixNodeOrbitJointBaseData.tangent hSumTail baseTail n‖ <
        epsilon := by
    intro n
    simpa only [SixNodeOrbitJointBaseData.tangent, hSumTail, baseTail] using
      hordinarySmall (N + n)
  refine ⟨N, ?_⟩
  exact nonempty_uniformCurrentReturnRootNormalForm_of_scalarColon_bounds
    hord (data.shift N) hSumTail baseTail centerTail hbaseDataTail
      hepsilon hsourceTail hordinarySmallTail
      (sampleTail.lowerPrimaryCoeff family)
      (sampleTail.upperPrimaryCoeff family)
      (sampleTail.lowerTransverseCoeff family)
      (sampleTail.upperTransverseCoeff family)
      hcolon.1 hcolon.2 hM hlowerTransverseTail hupperTransverseTail
      hlowerPrimaryTail hupperPrimaryTail

/-- Compact-recentering specialization of the preceding tail
theorem. The ordinary joint source tube is constructed internally from the
actual coordinate-fixed clean bases. Thus the caller supplies only the
finite signed family and its sampling of the pseudo-orbit;
all ordinary-chart radii, centers, and finite-prefix shifts are hidden here. -/
theorem
    exists_shift_nonempty_uniformCurrentReturnRootNormalForm_of_compactRecentered_finiteSignedEndpointFamily
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (base : ℕ → SixNodeCleanFixedSheetWeight lam)
    (baseData : SixNodeOrbitJointBaseData lam w base)
    {baseLimit : SixNodeCleanFixedSheetWeight lam}
    (hbase : Tendsto base atTop (nhds baseLimit))
    (hordinaryTangent : Tendsto
      (fun n ↦ SixNodeOrbitJointBaseData.tangent hSum base n)
      atTop (nhds 0))
    {radius : ℝ} (hradius : 0 < radius)
    (family : SixNodeFiniteSignedEndpointColonFamily
      (SixNodeCleanFixedSheetWeight lam) E
      (insert baseLimit (Set.range base))
      (Metric.closedBall (0 : E) radius))
    (sample : SixNodeFiniteSignedEndpointCompletionSampling
      (SixNodeCleanFixedSheetWeight lam) E)
    (hbasePoint : ∀ n,
      sample.basePoint n ∈ insert baseLimit (Set.range base))
    (hsampleTangent : Tendsto sample.tangent atTop (nhds 0))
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
    ∃ N : ℕ, Nonempty
      (UniformCurrentReturnRootNormalForm hord (data.shift N)) := by
  obtain ⟨K, hK, _hbaseK, N₀, epsilon, hepsilon, center,
      hbaseDataTail, _hbaseTailK, hsource, hsmall, _hjoint⟩ :=
    exists_compactRecentered_sixNodeOrbitJointSourceTail
      hord.injective hSum base baseData hbase hordinaryTangent
  let dataTail := data.shift N₀
  let hSumTail : ∀ n, ∑ i : Fin 6, w (N₀ + n) i = 1 :=
    fun n ↦ hSum (N₀ + n)
  let baseTail : ℕ → SixNodeCleanFixedSheetWeight lam :=
    fun n ↦ base (N₀ + n)
  let sampleTail : SixNodeFiniteSignedEndpointCompletionSampling
      (SixNodeCleanFixedSheetWeight lam) E := {
    chart := fun n ↦ sample.chart (N₀ + n)
    basePoint := fun n ↦ sample.basePoint (N₀ + n)
    tangent := fun n ↦ sample.tangent (N₀ + n) }
  have hsampleTangentTail : Tendsto sampleTail.tangent atTop (nhds 0) := by
    have hshift : Tendsto (fun n : ℕ ↦ N₀ + n) atTop atTop := by
      simpa [Nat.add_comm] using tendsto_add_atTop_nat N₀
    change Tendsto (sample.tangent ∘ fun n ↦ N₀ + n) atTop (nhds 0)
    exact hsampleTangent.comp hshift
  have hbasePointTail (n : ℕ) :
      sampleTail.basePoint n ∈ insert baseLimit (Set.range base) := by
    simpa only [sampleTail] using hbasePoint (N₀ + n)
  obtain ⟨N₁, huniform⟩ :=
    dataTail.exists_shift_nonempty_uniformCurrentReturnRootNormalForm_of_finiteSignedEndpointFamily_tendsto
      hord hSumTail baseTail center hbaseDataTail hepsilon hsource hsmall
      hbase.isCompact_insert_range hradius family sampleTail
      hbasePointTail hsampleTangentTail
      (fun n ↦ by simpa only [sampleTail] using hlowerGap (N₀ + n))
      (fun n ↦ by simpa only [sampleTail] using hupperGap (N₀ + n))
      (fun n ↦ by simpa only [sampleTail, dataTail,
        shift_lowerIncomingNormal] using hlowerNormal (N₀ + n))
      (fun n ↦ by simpa only [sampleTail, dataTail,
        shift_upperIncomingNormal] using hupperNormal (N₀ + n))
      (fun n ↦ by simpa only [sampleTail] using
        hlowerIncrement (N₀ + n))
      (fun n ↦ by simpa only [sampleTail] using
        hupperIncrement (N₀ + n))
      (fun n ↦ by simpa only [sampleTail, baseTail] using
        hlowerNominal (N₀ + n))
      (fun n ↦ by simpa only [sampleTail, baseTail] using
        hupperNominal (N₀ + n))
  refine ⟨N₀ + N₁, ?_⟩
  obtain ⟨uniform⟩ := huniform
  let normalForm : CurrentReturnRootNormalForm (data.shift (N₀ + N₁)) := {
    coefficientRho := uniform.normalForm.coefficientRho
    coefficientSigma := uniform.normalForm.coefficientSigma
    crossCoeffRho := uniform.normalForm.crossCoeffRho
    crossCoeffSigma := uniform.normalForm.crossCoeffSigma
    lower_currentToReturn := by
      intro n
      simpa only [dataTail, shift_lowerIncomingNormal,
        shift_upperIncomingNormal, Nat.add_assoc] using
        uniform.normalForm.lower_currentToReturn n
    upper_currentToReturn := by
      intro n
      simpa only [dataTail, shift_lowerIncomingNormal,
        shift_upperIncomingNormal, Nat.add_assoc] using
        uniform.normalForm.upper_currentToReturn n }
  exact ⟨{
    normalForm := normalForm
    lowerRate := uniform.lowerRate
    upperRate := uniform.upperRate
    crossBound := uniform.crossBound
    lowerRate_pos := uniform.lowerRate_pos
    upperRate_pos := uniform.upperRate_pos
    crossBound_nonneg := uniform.crossBound_nonneg
    coefficientRho_le := uniform.coefficientRho_le
    coefficientSigma_ge := uniform.coefficientSigma_ge
    crossCoeffRho_bound := uniform.crossCoeffRho_bound
    crossCoeffSigma_bound := uniform.crossCoeffSigma_bound }⟩

/-- A tail uniform normal form is already enough for convergence of the
original labelled roots. This lemma removes all finite-prefix bookkeeping
from the completion signed-family construction: eventual
one-sidedness, weighted-normal budgets, and labelled-root errors are shifted
to the same tail, the two one-crossing consumers are applied there, and both
limits and total-variation series are transferred back to the unshifted
sequences. -/
theorem
    roots_tendsto_of_exists_shift_uniformCurrentReturnRootNormalForm_and_eventually_oneSided
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (huniform : ∃ N : ℕ, Nonempty
      (UniformCurrentReturnRootNormalForm hord (data.shift N)))
    (honeRho :
      (∀ᶠ n in atTop, 0 ≤ data.lowerIncomingNormal n) ∨
        (∀ᶠ n in atTop, data.lowerIncomingNormal n ≤ 0))
    (honeSigma :
      (∀ᶠ n in atTop, 0 ≤ data.upperIncomingNormal n) ∨
        (∀ᶠ n in atTop, data.upperIncomingNormal n ≤ 0))
    (hweightedRho : Summable (fun n ↦
      sixNodeLowerRootGapWeight lam (rho n) *
        data.lowerIncomingNormal n ^ 2))
    (hweightedSigma : Summable (fun n ↦
      sixNodeUpperRootGapWeight lam (sigma n) *
        data.upperIncomingNormal n ^ 2))
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|))
    (hrootSigma : Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|)) :
    Summable (fun n ↦ |rho (n + 1) - rho n|) ∧
      Summable (fun n ↦ |sigma (n + 1) - sigma n|) ∧
      (∃ rhoStar : ℝ, rhoStar ∈ Icc (lam 1) (lam 2) ∧
        Tendsto rho atTop (nhds rhoStar)) ∧
      ∃ sigmaStar : ℝ, sigmaStar ∈ Icc (lam 3) (lam 4) ∧
        Tendsto sigma atTop (nhds sigmaStar) := by
  obtain ⟨N, ⟨uniform⟩⟩ := huniform
  have honeRhoTail :
      (∀ᶠ n in atTop, 0 ≤ (data.shift N).lowerIncomingNormal n) ∨
        (∀ᶠ n in atTop,
          (data.shift N).lowerIncomingNormal n ≤ 0) := by
    rcases honeRho with hpos | hneg
    · left
      have hshift := (tendsto_add_atTop_nat N).eventually hpos
      simpa only [shift_lowerIncomingNormal, Nat.add_comm] using hshift
    · right
      have hshift := (tendsto_add_atTop_nat N).eventually hneg
      simpa only [shift_lowerIncomingNormal, Nat.add_comm] using hshift
  have honeSigmaTail :
      (∀ᶠ n in atTop, 0 ≤ (data.shift N).upperIncomingNormal n) ∨
        (∀ᶠ n in atTop,
          (data.shift N).upperIncomingNormal n ≤ 0) := by
    rcases honeSigma with hpos | hneg
    · left
      have hshift := (tendsto_add_atTop_nat N).eventually hpos
      simpa only [shift_upperIncomingNormal, Nat.add_comm] using hshift
    · right
      have hshift := (tendsto_add_atTop_nat N).eventually hneg
      simpa only [shift_upperIncomingNormal, Nat.add_comm] using hshift
  have hweightedRhoTail : Summable (fun n ↦
      sixNodeLowerRootGapWeight lam (rho (N + n)) *
        (data.shift N).lowerIncomingNormal n ^ 2) := by
    have hshift := (summable_nat_add_iff N).2 hweightedRho
    simpa only [shift_lowerIncomingNormal, Nat.add_comm] using hshift
  have hweightedSigmaTail : Summable (fun n ↦
      sixNodeUpperRootGapWeight lam (sigma (N + n)) *
        (data.shift N).upperIncomingNormal n ^ 2) := by
    have hshift := (summable_nat_add_iff N).2 hweightedSigma
    simpa only [shift_upperIncomingNormal, Nat.add_comm] using hshift
  have hrootRhoTail : Summable (fun n ↦
      |rho (N + (n + 1)) - rhoReturn (N + n)|) :=
    data.summable_shift_lowerRootCoordinateError N hrootRho
  have hrootSigmaTail : Summable (fun n ↦
      |sigma (N + (n + 1)) - sigmaReturn (N + n)|) :=
    data.summable_shift_upperRootCoordinateError N hrootSigma
  obtain ⟨C, _hC, hcrossRho, hcrossSigma⟩ :=
    uniform.exists_gapWeightedCrossCoeff_bound
  obtain ⟨hrhoVariationTail, rhoStar, hrhoStar, hrhoTail⟩ :=
    lowerRoot_tendsto_of_currentReturnRootNormalForm_and_eventually_oneSided
      (data.shift N) uniform.normalForm honeRhoTail hweightedSigmaTail
      (N := 0) (C := C)
      (fun n _hn ↦ (uniform.coefficientRho_le n).trans
        (neg_nonpos.mpr uniform.lowerRate_pos.le))
      hcrossRho hrootRhoTail
  obtain ⟨hsigmaVariationTail, sigmaStar, hsigmaStar, hsigmaTail⟩ :=
    upperRoot_tendsto_of_currentReturnRootNormalForm_and_eventually_oneSided
      (data.shift N) uniform.normalForm honeSigmaTail hweightedRhoTail
      (N := 0) (C := C)
      (fun n _hn ↦ uniform.upperRate_pos.le.trans
        (uniform.coefficientSigma_ge n))
      hcrossSigma hrootSigmaTail
  have hrhoVariation : Summable (fun n ↦ |rho (n + 1) - rho n|) := by
    apply (summable_nat_add_iff N).1
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hrhoVariationTail
  have hsigmaVariation :
      Summable (fun n ↦ |sigma (n + 1) - sigma n|) := by
    apply (summable_nat_add_iff N).1
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hsigmaVariationTail
  have hrho : Tendsto rho atTop (nhds rhoStar) := by
    apply (tendsto_add_atTop_iff_nat N).mp
    simpa [Nat.add_comm] using hrhoTail
  have hsigma : Tendsto sigma atTop (nhds sigmaStar) := by
    apply (tendsto_add_atTop_iff_nat N).mp
    simpa [Nat.add_comm] using hsigmaTail
  exact ⟨hrhoVariation, hsigmaVariation,
    ⟨rhoStar, hrhoStar, hrho⟩, sigmaStar, hsigmaStar, hsigma⟩

/-- Componentwise lower-root version of the tail normal-form consumer.  It
is useful in an outer-lobe branch, where only the lower conormal law is
favourable and convergence of the other root is obtained afterwards by
lobe transport. -/
theorem
    lowerRoot_tendsto_of_exists_shift_uniformCurrentReturnRootNormalForm_and_eventually_oneSided
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (huniform : ∃ N : ℕ, Nonempty
      (UniformCurrentReturnRootNormalForm hord (data.shift N)))
    (honeRho :
      (∀ᶠ n in atTop, 0 ≤ data.lowerIncomingNormal n) ∨
        (∀ᶠ n in atTop, data.lowerIncomingNormal n ≤ 0))
    (hweightedSigma : Summable (fun n ↦
      sixNodeUpperRootGapWeight lam (sigma n) *
        data.upperIncomingNormal n ^ 2))
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|)) :
    Summable (fun n ↦ |rho (n + 1) - rho n|) ∧
      ∃ rhoStar : ℝ, rhoStar ∈ Icc (lam 1) (lam 2) ∧
        Tendsto rho atTop (nhds rhoStar) := by
  obtain ⟨N, ⟨uniform⟩⟩ := huniform
  have honeRhoTail :
      (∀ᶠ n in atTop, 0 ≤ (data.shift N).lowerIncomingNormal n) ∨
        (∀ᶠ n in atTop,
          (data.shift N).lowerIncomingNormal n ≤ 0) := by
    rcases honeRho with hpos | hneg
    · left
      have hshift := (tendsto_add_atTop_nat N).eventually hpos
      simpa only [shift_lowerIncomingNormal, Nat.add_comm] using hshift
    · right
      have hshift := (tendsto_add_atTop_nat N).eventually hneg
      simpa only [shift_lowerIncomingNormal, Nat.add_comm] using hshift
  have hweightedSigmaTail : Summable (fun n ↦
      sixNodeUpperRootGapWeight lam (sigma (N + n)) *
        (data.shift N).upperIncomingNormal n ^ 2) := by
    have hshift := (summable_nat_add_iff N).2 hweightedSigma
    simpa only [shift_upperIncomingNormal, Nat.add_comm] using hshift
  have hrootRhoTail : Summable (fun n ↦
      |rho (N + (n + 1)) - rhoReturn (N + n)|) :=
    data.summable_shift_lowerRootCoordinateError N hrootRho
  obtain ⟨C, _hC, hcrossRho, _hcrossSigma⟩ :=
    uniform.exists_gapWeightedCrossCoeff_bound
  obtain ⟨hrhoVariationTail, rhoStar, hrhoStar, hrhoTail⟩ :=
    lowerRoot_tendsto_of_currentReturnRootNormalForm_and_eventually_oneSided
      (data.shift N) uniform.normalForm honeRhoTail hweightedSigmaTail
      (N := 0) (C := C)
      (fun n _hn ↦ (uniform.coefficientRho_le n).trans
        (neg_nonpos.mpr uniform.lowerRate_pos.le))
      hcrossRho hrootRhoTail
  have hrhoVariation : Summable (fun n ↦ |rho (n + 1) - rho n|) := by
    apply (summable_nat_add_iff N).1
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hrhoVariationTail
  have hrho : Tendsto rho atTop (nhds rhoStar) := by
    apply (tendsto_add_atTop_iff_nat N).mp
    simpa [Nat.add_comm] using hrhoTail
  exact ⟨hrhoVariation, rhoStar, hrhoStar, hrho⟩

/-- Reflected componentwise upper-root tail consumer. -/
theorem
    upperRoot_tendsto_of_exists_shift_uniformCurrentReturnRootNormalForm_and_eventually_oneSided
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (huniform : ∃ N : ℕ, Nonempty
      (UniformCurrentReturnRootNormalForm hord (data.shift N)))
    (honeSigma :
      (∀ᶠ n in atTop, 0 ≤ data.upperIncomingNormal n) ∨
        (∀ᶠ n in atTop, data.upperIncomingNormal n ≤ 0))
    (hweightedRho : Summable (fun n ↦
      sixNodeLowerRootGapWeight lam (rho n) *
        data.lowerIncomingNormal n ^ 2))
    (hrootSigma : Summable
      (fun n ↦ |sigma (n + 1) - sigmaReturn n|)) :
    Summable (fun n ↦ |sigma (n + 1) - sigma n|) ∧
      ∃ sigmaStar : ℝ, sigmaStar ∈ Icc (lam 3) (lam 4) ∧
        Tendsto sigma atTop (nhds sigmaStar) := by
  obtain ⟨N, ⟨uniform⟩⟩ := huniform
  have honeSigmaTail :
      (∀ᶠ n in atTop, 0 ≤ (data.shift N).upperIncomingNormal n) ∨
        (∀ᶠ n in atTop,
          (data.shift N).upperIncomingNormal n ≤ 0) := by
    rcases honeSigma with hpos | hneg
    · left
      have hshift := (tendsto_add_atTop_nat N).eventually hpos
      simpa only [shift_upperIncomingNormal, Nat.add_comm] using hshift
    · right
      have hshift := (tendsto_add_atTop_nat N).eventually hneg
      simpa only [shift_upperIncomingNormal, Nat.add_comm] using hshift
  have hweightedRhoTail : Summable (fun n ↦
      sixNodeLowerRootGapWeight lam (rho (N + n)) *
        (data.shift N).lowerIncomingNormal n ^ 2) := by
    have hshift := (summable_nat_add_iff N).2 hweightedRho
    simpa only [shift_lowerIncomingNormal, Nat.add_comm] using hshift
  have hrootSigmaTail : Summable (fun n ↦
      |sigma (N + (n + 1)) - sigmaReturn (N + n)|) :=
    data.summable_shift_upperRootCoordinateError N hrootSigma
  obtain ⟨C, _hC, _hcrossRho, hcrossSigma⟩ :=
    uniform.exists_gapWeightedCrossCoeff_bound
  obtain ⟨hsigmaVariationTail, sigmaStar, hsigmaStar, hsigmaTail⟩ :=
    upperRoot_tendsto_of_currentReturnRootNormalForm_and_eventually_oneSided
      (data.shift N) uniform.normalForm honeSigmaTail hweightedRhoTail
      (N := 0) (C := C)
      (fun n _hn ↦ uniform.upperRate_pos.le.trans
        (uniform.coefficientSigma_ge n))
      hcrossSigma hrootSigmaTail
  have hsigmaVariation :
      Summable (fun n ↦ |sigma (n + 1) - sigma n|) := by
    apply (summable_nat_add_iff N).1
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hsigmaVariationTail
  have hsigma : Tendsto sigma atTop (nhds sigmaStar) := by
    apply (tendsto_add_atTop_iff_nat N).mp
    simpa [Nat.add_comm] using hsigmaTail
  exact ⟨hsigmaVariation, sigmaStar, hsigmaStar, hsigma⟩

/-- Completion endpoint of the concrete signed-family route. Once
the family construction has supplied a uniform normal form on some tail and
the conormal argument has supplied the two one-sided alternatives, all
remaining summability budgets are the standard completion budgets and root
recovery gives convergence of both parities of the original orbit. -/
theorem
    threeStepOrbit_even_odd_tendsto_of_shifted_completion_of_exists_shift_uniformCurrentReturnRootNormalForm_and_eventually_oneSided
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ambientLam : ι → ℝ} (hlam : Function.Injective ambientLam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k,
      IsThreeStepSpectralBlock ambientLam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData ambientLam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (huniform : ∃ M : ℕ, Nonempty
      (UniformCurrentReturnRootNormalForm
        (by
          have hmono := orderedCompletionSpectrum_strictMono
            hlam completion hcard
          exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
            hmono (by decide), hmono (by decide)⟩)
        (factorData.shift M)))
    (honeRho :
      (∀ᶠ n in atTop, 0 ≤ factorData.lowerIncomingNormal n) ∨
        (∀ᶠ n in atTop, factorData.lowerIncomingNormal n ≤ 0))
    (honeSigma :
      (∀ᶠ n in atTop, 0 ≤ factorData.upperIncomingNormal n) ∨
        (∀ᶠ n in atTop, factorData.upperIncomingNormal n ≤ 0))
    (hweightedRho : Summable (fun n ↦
      sixNodeLowerRootGapWeight
          (orderedCompletionSpectrum hlam completion hcard) (rho n) *
        factorData.lowerIncomingNormal n ^ 2))
    (hweightedSigma : Summable (fun n ↦
      sixNodeUpperRootGapWeight
          (orderedCompletionSpectrum hlam completion hcard) (sigma n) *
        factorData.upperIncomingNormal n ^ 2))
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|))
    (hrootSigma : Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|)) :
    ∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
      Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  let mu : Fin 6 → ℝ :=
    orderedCompletionSpectrum hlam completion hcard
  have hord : SixNodeStrictOrder mu := by
    have hmono := orderedCompletionSpectrum_strictMono
      hlam completion hcard
    exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  obtain ⟨_hrhoVariation, _hsigmaVariation,
      ⟨rhoStar, _hrhoStar, hrho⟩,
      sigmaStar, _hsigmaStar, hsigma⟩ :=
    roots_tendsto_of_exists_shift_uniformCurrentReturnRootNormalForm_and_eventually_oneSided
      hord factorData huniform honeRho honeSigma hweightedRho hweightedSigma
        hrootRho hrootSigma
  exact
    threeStepOrbit_even_odd_tendsto_of_shifted_orderedCompletionRoots_tendsto
      hlam hblock hnonzero completion hcard factorData hrho hsigma

/-- Completion specialization of the finite-germ tail theorem. The
two reference sequences are now the principal coefficients, so the
conclusion is the exact `UniformCoefficientBounds` object consumed by the
signed-face normal-form bridge, on one shifted pseudo-orbit.

This removes the need for a jointly continuous global quotient choice for
the coefficient-bound half of the argument. Exact sampled colon equations
are still required separately to obtain polynomial realization. -/
theorem exists_shift_uniformCoefficientBounds_of_pointwiseSignedEndpointGerms
    {X : Type*} [TopologicalSpace X]
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (base : ℕ → SixNodeCleanFixedSheetWeight lam)
    (chart : ℕ → SixNodeSignedEndpointChartIndex)
    (point : ℕ → X)
    (center : SixNodeSignedEndpointChartIndex → X)
    (hpoint : ∀ j, Tendsto
      (fun n ↦ if chart n = j then point n else center j)
      atTop (nhds (center j)))
    (lowerPrimary upperPrimary lowerTransverse upperTransverse :
      SixNodeSignedEndpointChartIndex → X → ℝ)
    (hlowerPrimaryContinuous : ∀ j,
      ContinuousAt (lowerPrimary j) (center j))
    (hupperPrimaryContinuous : ∀ j,
      ContinuousAt (upperPrimary j) (center j))
    (hlowerTransverseContinuous : ∀ j,
      ContinuousAt (lowerTransverse j) (center j))
    (hupperTransverseContinuous : ∀ j,
      ContinuousAt (upperTransverse j) (center j))
    (lowerNominal upperNominal :
      SixNodeSignedEndpointChartIndex → ℝ)
    (hlowerZero : ∀ j,
      lowerPrimary j (center j) = lowerNominal j)
    (hupperZero : ∀ j,
      upperPrimary j (center j) = upperNominal j)
    (hlowerReference : Tendsto
      (fun n ↦
        sixNodeLowerRootPrincipalCoefficient lam
            (base n : Fin 6 → ℝ) (rho n) (sigma n) -
          lowerNominal (chart n))
      atTop (nhds 0))
    (hupperReference : Tendsto
      (fun n ↦
        sixNodeUpperRootPrincipalCoefficient lam
            (base n : Fin 6 → ℝ) (rho n) (sigma n) -
          upperNominal (chart n))
      atTop (nhds 0)) :
    ∃ N : ℕ,
      JointSignedFacePolynomialPresentation.UniformCoefficientBounds
        (data.shift N) (fun n ↦ base (N + n))
        (scalarColonPolynomialPresentation
          (fun n ↦ lowerPrimary (chart (N + n)) (point (N + n)))
          (fun n ↦ upperPrimary (chart (N + n)) (point (N + n)))
          (fun n ↦ lowerTransverse (chart (N + n)) (point (N + n)))
          (fun n ↦ upperTransverse (chart (N + n)) (point (N + n))))
        (scalarColonPromotedFactors
          (fun n ↦ lowerPrimary (chart (N + n)) (point (N + n)))
          (fun n ↦ upperPrimary (chart (N + n)) (point (N + n)))
          (fun n ↦ lowerTransverse (chart (N + n)) (point (N + n)))
          (fun n ↦ upperTransverse (chart (N + n)) (point (N + n)))) := by
  obtain ⟨N, M, hM, hbounds⟩ :=
    exists_tail_uniformBounds_of_pointwiseSignedEndpointGerms
      chart point center hpoint
      lowerPrimary upperPrimary lowerTransverse upperTransverse
      hlowerPrimaryContinuous hupperPrimaryContinuous
      hlowerTransverseContinuous hupperTransverseContinuous
      lowerNominal upperNominal hlowerZero hupperZero
      (fun n ↦ sixNodeLowerRootPrincipalCoefficient lam
        (base n : Fin 6 → ℝ) (rho n) (sigma n))
      (fun n ↦ sixNodeUpperRootPrincipalCoefficient lam
        (base n : Fin 6 → ℝ) (rho n) (sigma n))
      hlowerReference hupperReference
      (sixNodeLowerRootPrincipalRate_pos hord)
      (sixNodeUpperRootPrincipalRate_pos hord)
  refine ⟨N, ?_⟩
  exact scalarColonUniformCoefficientBounds
    (data.shift N) (fun n ↦ base (N + n))
    (fun n ↦ lowerPrimary (chart (N + n)) (point (N + n)))
    (fun n ↦ upperPrimary (chart (N + n)) (point (N + n)))
    (fun n ↦ lowerTransverse (chart (N + n)) (point (N + n)))
    (fun n ↦ upperTransverse (chart (N + n)) (point (N + n)))
    hM (fun n ↦ (hbounds n).1)
      (fun n ↦ (hbounds n).2.1)
      (fun n ↦ (hbounds n).2.2.1)
      (fun n ↦ (hbounds n).2.2.2)

/-- Tail-only alternative to constructing a global finite
family. Four pointwise continuous germs give the coefficient bounds, while
eventual sampled colon equations give the exact realization. After one
common shift these enter the existing scalar-colon normal-form consumer.

The hypotheses not supplied by continuity are intentionally visible: the
two eventual equations must come from identifying the completion
increments, gaps, and normals with the selected signed germ. -/
theorem
    exists_shift_nonempty_uniformCurrentReturnRootNormalForm_of_pointwiseSignedEndpointGerms
    {X : Type*} [TopologicalSpace X]
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (base jointCenter : ℕ → SixNodeCleanFixedSheetWeight lam)
    (baseData : SixNodeOrbitJointBaseData lam w base)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hsource : ∀ n (z : SixNodeProbabilityTangent), ‖z‖ < epsilon →
      SixNodeJointChartSource hord.injective (jointCenter n)
        (base n : Fin 6 → ℝ) z)
    (hsmall : ∀ n,
      ‖SixNodeOrbitJointBaseData.tangent hSum base n‖ < epsilon)
    (chart : ℕ → SixNodeSignedEndpointChartIndex)
    (point : ℕ → X)
    (germCenter : SixNodeSignedEndpointChartIndex → X)
    (hpoint : ∀ j, Tendsto
      (fun n ↦ if chart n = j then point n else germCenter j)
      atTop (nhds (germCenter j)))
    (lowerPrimary upperPrimary lowerTransverse upperTransverse :
      SixNodeSignedEndpointChartIndex → X → ℝ)
    (hlowerPrimaryContinuous : ∀ j,
      ContinuousAt (lowerPrimary j) (germCenter j))
    (hupperPrimaryContinuous : ∀ j,
      ContinuousAt (upperPrimary j) (germCenter j))
    (hlowerTransverseContinuous : ∀ j,
      ContinuousAt (lowerTransverse j) (germCenter j))
    (hupperTransverseContinuous : ∀ j,
      ContinuousAt (upperTransverse j) (germCenter j))
    (lowerNominal upperNominal :
      SixNodeSignedEndpointChartIndex → ℝ)
    (hlowerZero : ∀ j,
      lowerPrimary j (germCenter j) = lowerNominal j)
    (hupperZero : ∀ j,
      upperPrimary j (germCenter j) = upperNominal j)
    (hlowerReference : Tendsto
      (fun n ↦
        sixNodeLowerRootPrincipalCoefficient lam
            (base n : Fin 6 → ℝ) (rho n) (sigma n) -
          lowerNominal (chart n))
      atTop (nhds 0))
    (hupperReference : Tendsto
      (fun n ↦
        sixNodeUpperRootPrincipalCoefficient lam
            (base n : Fin 6 → ℝ) (rho n) (sigma n) -
          upperNominal (chart n))
      atTop (nhds 0))
    (hlowerColon : ∀ᶠ n in atTop,
      rhoReturn n - rho n =
        sixNodeLowerRootGapWeight lam (rho n) *
          (data.lowerIncomingNormal n *
              lowerPrimary (chart n) (point n) +
            sixNodeUpperRootGapWeight lam (sigma n) *
              data.upperIncomingNormal n ^ 2 *
                lowerTransverse (chart n) (point n)))
    (hupperColon : ∀ᶠ n in atTop,
      sigmaReturn n - sigma n =
        sixNodeUpperRootGapWeight lam (sigma n) *
          (data.upperIncomingNormal n *
              upperPrimary (chart n) (point n) +
            sixNodeLowerRootGapWeight lam (rho n) *
              data.lowerIncomingNormal n ^ 2 *
                upperTransverse (chart n) (point n))) :
    ∃ N : ℕ, Nonempty
      (UniformCurrentReturnRootNormalForm hord (data.shift N)) := by
  obtain ⟨N₁, M, hM, hbounds⟩ :=
    exists_tail_uniformBounds_of_pointwiseSignedEndpointGerms
      chart point germCenter hpoint
      lowerPrimary upperPrimary lowerTransverse upperTransverse
      hlowerPrimaryContinuous hupperPrimaryContinuous
      hlowerTransverseContinuous hupperTransverseContinuous
      lowerNominal upperNominal hlowerZero hupperZero
      (fun n ↦ sixNodeLowerRootPrincipalCoefficient lam
        (base n : Fin 6 → ℝ) (rho n) (sigma n))
      (fun n ↦ sixNodeUpperRootPrincipalCoefficient lam
        (base n : Fin 6 → ℝ) (rho n) (sigma n))
      hlowerReference hupperReference
      (sixNodeLowerRootPrincipalRate_pos hord)
      (sixNodeUpperRootPrincipalRate_pos hord)
  obtain ⟨N₂, hcolon⟩ :=
    eventually_atTop.mp (hlowerColon.and hupperColon)
  let N : ℕ := N₁ + N₂
  let lowerPrimaryTail : ℕ → ℝ := fun n ↦
    lowerPrimary (chart (N + n)) (point (N + n))
  let upperPrimaryTail : ℕ → ℝ := fun n ↦
    upperPrimary (chart (N + n)) (point (N + n))
  let lowerTransverseTail : ℕ → ℝ := fun n ↦
    lowerTransverse (chart (N + n)) (point (N + n))
  let upperTransverseTail : ℕ → ℝ := fun n ↦
    upperTransverse (chart (N + n)) (point (N + n))
  have hboundsTail (n : ℕ) :
      |lowerTransverseTail n| ≤ M ∧
      |upperTransverseTail n| ≤ M ∧
      |lowerPrimaryTail n -
          sixNodeLowerRootPrincipalCoefficient lam
            (base (N + n) : Fin 6 → ℝ)
            (rho (N + n)) (sigma (N + n))| ≤
        sixNodeLowerRootPrincipalRate lam / 2 ∧
      |upperPrimaryTail n -
          sixNodeUpperRootPrincipalCoefficient lam
            (base (N + n) : Fin 6 → ℝ)
            (rho (N + n)) (sigma (N + n))| ≤
        sixNodeUpperRootPrincipalRate lam / 2 := by
    simpa only [N, lowerPrimaryTail, upperPrimaryTail,
      lowerTransverseTail, upperTransverseTail, Nat.add_assoc] using
        hbounds (N₂ + n)
  have hSumTail : ∀ n, ∑ i : Fin 6, w (N + n) i = 1 :=
    fun n ↦ hSum (N + n)
  have hbaseDataTail : SixNodeOrbitJointBaseData lam
      (fun n ↦ w (N + n)) (fun n ↦ base (N + n)) :=
    fun n ↦ baseData (N + n)
  have hsourceTail : ∀ n (z : SixNodeProbabilityTangent),
      ‖z‖ < epsilon →
        SixNodeJointChartSource hord.injective (jointCenter (N + n))
          (base (N + n) : Fin 6 → ℝ) z :=
    fun n z hz ↦ hsource (N + n) z hz
  have hsmallTail : ∀ n,
      ‖SixNodeOrbitJointBaseData.tangent hSumTail
        (fun n ↦ base (N + n)) n‖ < epsilon := by
    intro n
    simpa only [SixNodeOrbitJointBaseData.tangent] using hsmall (N + n)
  have hlowerTail (n : ℕ) :
      rhoReturn (N + n) - rho (N + n) =
        sixNodeLowerRootGapWeight lam (rho (N + n)) *
          ((data.shift N).lowerIncomingNormal n * lowerPrimaryTail n +
            sixNodeUpperRootGapWeight lam (sigma (N + n)) *
              (data.shift N).upperIncomingNormal n ^ 2 *
                lowerTransverseTail n) := by
    have h := (hcolon (N + n) (by omega)).1
    simpa only [lowerPrimaryTail, lowerTransverseTail,
      shift_lowerIncomingNormal, shift_upperIncomingNormal] using h
  have hupperTail (n : ℕ) :
      sigmaReturn (N + n) - sigma (N + n) =
        sixNodeUpperRootGapWeight lam (sigma (N + n)) *
          ((data.shift N).upperIncomingNormal n * upperPrimaryTail n +
            sixNodeLowerRootGapWeight lam (rho (N + n)) *
              (data.shift N).lowerIncomingNormal n ^ 2 *
                upperTransverseTail n) := by
    have h := (hcolon (N + n) (by omega)).2
    simpa only [upperPrimaryTail, upperTransverseTail,
      shift_lowerIncomingNormal, shift_upperIncomingNormal] using h
  refine ⟨N, ?_⟩
  exact nonempty_uniformCurrentReturnRootNormalForm_of_scalarColon_bounds
    hord (data.shift N) hSumTail
    (fun n ↦ base (N + n)) (fun n ↦ jointCenter (N + n))
    hbaseDataTail hepsilon hsourceTail hsmallTail
    lowerPrimaryTail upperPrimaryTail
    lowerTransverseTail upperTransverseTail
    hlowerTail hupperTail hM
    (fun n ↦ (hboundsTail n).1)
    (fun n ↦ (hboundsTail n).2.1)
    (fun n ↦ (hboundsTail n).2.2.1)
    (fun n ↦ (hboundsTail n).2.2.2)

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
