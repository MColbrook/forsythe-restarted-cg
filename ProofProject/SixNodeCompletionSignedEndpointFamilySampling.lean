module

public import ProofProject.SixNodeCompletionSignedColonUniformizationBridge

@[expose] public section


/-!
# Finite signed-endpoint families and completion sampling

The signed endpoint construction is pointwise in a lower omitted endpoint
and an upper omitted endpoint. There are exactly four such choices. This
file makes that finite family explicit and provides the compactness adapter
needed when different completion blocks use different members of the
family.

The analytic data below separates two issues. A
`SixNodeFiniteSignedEndpointColonFamily` is a family of local signed
charts, including amplitude recovery, the recovered gap-colon equations,
and the principal-product identities on the zero section. A
`SixNodeFiniteSignedEndpointCompletionSampling` says that a pseudo-orbit is
actually sampled by those charts. The main theorems turn those two pieces
into the scalar polynomial realization and uniform coefficient bounds
consumed by the current/return normal form.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped BigOperators

set_option maxHeartbeats 3000000

/-! ## The four canonical endpoint choices -/

/-- A lower endpoint choice and an upper endpoint choice. -/
abbrev SixNodeSignedEndpointChartIndex := Fin 2 × Fin 2

/-- The omitted lower spectral node, either `1` or `2`. -/
def SixNodeSignedEndpointChartIndex.lowerEndpoint
    (j : SixNodeSignedEndpointChartIndex) : Fin 6 :=
  ⟨j.1.1 + 1, by omega⟩

/-- The omitted upper spectral node, either `3` or `4`. -/
def SixNodeSignedEndpointChartIndex.upperEndpoint
    (j : SixNodeSignedEndpointChartIndex) : Fin 6 :=
  ⟨j.2.1 + 3, by omega⟩

/-- Node zero is a common retained pivot for all four endpoint charts. -/
def SixNodeSignedEndpointChartIndex.pivot
    (_j : SixNodeSignedEndpointChartIndex) : Fin 6 := 0

@[simp]
theorem SixNodeSignedEndpointChartIndex.lowerEndpoint_val
    (j : SixNodeSignedEndpointChartIndex) :
    j.lowerEndpoint.1 = j.1.1 + 1 := rfl

@[simp]
theorem SixNodeSignedEndpointChartIndex.upperEndpoint_val
    (j : SixNodeSignedEndpointChartIndex) :
    j.upperEndpoint.1 = j.2.1 + 3 := rfl

theorem SixNodeSignedEndpointChartIndex.lowerEndpoint_ne_upperEndpoint
    (j : SixNodeSignedEndpointChartIndex) :
    j.lowerEndpoint ≠ j.upperEndpoint := by
  intro h
  have hval := congrArg Fin.val h
  change j.1.1 + 1 = j.2.1 + 3 at hval
  omega

theorem SixNodeSignedEndpointChartIndex.pivot_ne_lowerEndpoint
    (j : SixNodeSignedEndpointChartIndex) :
    j.pivot ≠ j.lowerEndpoint := by
  intro h
  have hval := congrArg Fin.val h
  simp [SixNodeSignedEndpointChartIndex.pivot,
    SixNodeSignedEndpointChartIndex.lowerEndpoint] at hval

theorem SixNodeSignedEndpointChartIndex.pivot_ne_upperEndpoint
    (j : SixNodeSignedEndpointChartIndex) :
    j.pivot ≠ j.upperEndpoint := by
  intro h
  have hval := congrArg Fin.val h
  simp [SixNodeSignedEndpointChartIndex.pivot,
    SixNodeSignedEndpointChartIndex.upperEndpoint] at hval

theorem SixNodeSignedEndpointChartIndex.endpoint_order
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    (j : SixNodeSignedEndpointChartIndex) :
    lam j.lowerEndpoint < lam j.upperEndpoint := by
  rcases j with ⟨a, b⟩
  fin_cases a <;> fin_cases b
  · simpa [SixNodeSignedEndpointChartIndex.lowerEndpoint,
      SixNodeSignedEndpointChartIndex.upperEndpoint] using
      hord.2.1.trans hord.2.2.1
  · simpa [SixNodeSignedEndpointChartIndex.lowerEndpoint,
      SixNodeSignedEndpointChartIndex.upperEndpoint] using
      hord.2.1.trans (hord.2.2.1.trans hord.2.2.2.1)
  · simpa [SixNodeSignedEndpointChartIndex.lowerEndpoint,
      SixNodeSignedEndpointChartIndex.upperEndpoint] using
      hord.2.2.1
  · simpa [SixNodeSignedEndpointChartIndex.lowerEndpoint,
      SixNodeSignedEndpointChartIndex.upperEndpoint] using
      hord.2.2.1.trans hord.2.2.2.1

/-- An injective real code for the four chart indices, used only to equip
their finite disjoint union with a metric in the compact uniformization
theorem. -/
def SixNodeSignedEndpointChartIndex.realCode
    (j : SixNodeSignedEndpointChartIndex) : ℝ :=
  (2 * j.1.1 + j.2.1 : ℕ)

theorem SixNodeSignedEndpointChartIndex.realCode_injective :
    Function.Injective SixNodeSignedEndpointChartIndex.realCode := by
  intro a b h
  rcases a with ⟨a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;>
    fin_cases b₁ <;> fin_cases b₂ <;>
    simp [SixNodeSignedEndpointChartIndex.realCode] at h ⊢

/-! ## Lifting a finite collection of compact tubes -/

/-- Reassociate a chart-indexed family of functions as one function on the
disjoint finite union of its base spaces. -/
def sixNodeSignedEndpointFamilyLift
    {B E : Type*}
    (f : SixNodeSignedEndpointChartIndex → B × E → ℝ) :
    (SixNodeSignedEndpointChartIndex × B) × E → ℝ :=
  fun p ↦ f p.1.1 (p.1.2, p.2)

/-- Continuity on each chart tube is continuity on their finite disjoint
union.  No compatibility on chart overlaps is required. -/
theorem continuousOn_sixNodeSignedEndpointFamilyLift
    {B E : Type*} [TopologicalSpace B] [TopologicalSpace E]
    {K : Set B} {L : Set E}
    (f : SixNodeSignedEndpointChartIndex → B × E → ℝ)
    (hf : ∀ j, ContinuousOn (f j) (K ×ˢ L)) :
    ContinuousOn (sixNodeSignedEndpointFamilyLift f)
      (((Set.univ : Set SixNodeSignedEndpointChartIndex) ×ˢ K) ×ˢ L) := by
  let g : SixNodeSignedEndpointChartIndex × (B × E) → ℝ :=
    fun p ↦ f p.1 p.2
  have hg : ContinuousOn g
      ((Set.univ : Set SixNodeSignedEndpointChartIndex) ×ˢ (K ×ˢ L)) := by
    rw [continuousOn_prod_of_discrete_left]
    intro j
    have hslice :
        {p : B × E |
          (j, p) ∈
            ((Set.univ : Set SixNodeSignedEndpointChartIndex) ×ˢ
              (K ×ˢ L))} = K ×ˢ L := by
      ext p
      simp
    rw [hslice]
    simpa [g] using hf j
  have hassoc : ContinuousOn
      (Homeomorph.prodAssoc SixNodeSignedEndpointChartIndex B E)
      ((((Set.univ : Set SixNodeSignedEndpointChartIndex) ×ˢ K) ×ˢ L)) :=
    (Homeomorph.prodAssoc SixNodeSignedEndpointChartIndex B E).continuous.continuousOn
  apply hg.comp hassoc
  intro p hp
  exact ⟨Set.mem_univ _, hp.1.2, hp.2⟩

/-- Two continuous transverse coefficients on each member of the finite
chart family have one bound.  The proof explicitly takes the maximum of
the four local compact bounds, so quotient functions never have to be
glued across chart overlaps. -/
theorem exists_finiteMaximum_abs_bound_signedEndpointTransverse
    {B E : Type*} [TopologicalSpace B] [TopologicalSpace E]
    {K : Set B} {L : Set E} (hK : IsCompact K) (hL : IsCompact L)
    (lower upper : SixNodeSignedEndpointChartIndex → B × E → ℝ)
    (hlower : ∀ j, ContinuousOn (lower j) (K ×ˢ L))
    (hupper : ∀ j, ContinuousOn (upper j) (K ×ˢ L)) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ j p, p ∈ K ×ˢ L → |lower j p| ≤ M) ∧
      ∀ j p, p ∈ K ×ˢ L → |upper j p| ≤ M := by
  classical
  have htube : IsCompact (K ×ˢ L) := hK.prod hL
  have hlocal (j : SixNodeSignedEndpointChartIndex) :
      ∃ M : ℝ, 0 ≤ M ∧
        (∀ p ∈ K ×ˢ L, |lower j p| ≤ M) ∧
        ∀ p ∈ K ×ˢ L, |upper j p| ≤ M :=
    exists_common_abs_bound_two_continuousOn_of_isCompact
      htube (hlower j) (hupper j)
  choose localBound hlocalNonneg hlowerBound hupperBound using hlocal
  let values : Finset ℝ :=
    Finset.univ.image localBound
  have hvalues : values.Nonempty := by
    exact Finset.image_nonempty.mpr Finset.univ_nonempty
  let M : ℝ := values.max' hvalues
  have hlocal_le (j : SixNodeSignedEndpointChartIndex) :
      localBound j ≤ M := by
    exact Finset.le_max' values (localBound j)
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  have hM : 0 ≤ M :=
    (hlocalNonneg (0, 0)).trans (hlocal_le (0, 0))
  refine ⟨M, hM, ?_, ?_⟩
  · intro j p hp
    exact (hlowerBound j p hp).trans (hlocal_le j)
  · intro j p hp
    exact (hupperBound j p hp).trans (hlocal_le j)

/-! ## A finite family of signed colon charts -/

/-- Analytic data carried by the four signed endpoint charts over a common
compact zero section. The amplitude fields and their recovery equations
record the signed-chart origin of the data. The two colon equations
are already written after recovering the endpoint gaps, exactly in the form
needed by the completion adapter.

The zero-section fields are the principal-product identities proved locally
by `SixNodeSignedEndpointMovingNormalOuterCollisionData.principal_products_of_punctured`.
They are retained explicitly because they are what makes primary coefficient
persistence uniform. -/
structure SixNodeFiniteSignedEndpointColonFamily
    (B E : Type*) [TopologicalSpace B] [TopologicalSpace E] [Zero E]
    (K : Set B) (L : Set E) where
  lowerAmplitude : SixNodeSignedEndpointChartIndex → B × E → ℝ
  upperAmplitude : SixNodeSignedEndpointChartIndex → B × E → ℝ
  lowerUnit : SixNodeSignedEndpointChartIndex → B × E → ℝ
  upperUnit : SixNodeSignedEndpointChartIndex → B × E → ℝ
  lowerGap : SixNodeSignedEndpointChartIndex → B × E → ℝ
  upperGap : SixNodeSignedEndpointChartIndex → B × E → ℝ
  lowerNormal : SixNodeSignedEndpointChartIndex → B × E → ℝ
  upperNormal : SixNodeSignedEndpointChartIndex → B × E → ℝ
  lowerIncrement : SixNodeSignedEndpointChartIndex → B × E → ℝ
  upperIncrement : SixNodeSignedEndpointChartIndex → B × E → ℝ
  lowerPrimary : SixNodeSignedEndpointChartIndex → B × E → ℝ
  upperPrimary : SixNodeSignedEndpointChartIndex → B × E → ℝ
  lowerTransverse : SixNodeSignedEndpointChartIndex → B × E → ℝ
  upperTransverse : SixNodeSignedEndpointChartIndex → B × E → ℝ
  lowerNominal : SixNodeSignedEndpointChartIndex → B → ℝ
  upperNominal : SixNodeSignedEndpointChartIndex → B → ℝ
  lowerPrimary_continuousOn : ∀ j,
    ContinuousOn (lowerPrimary j)
      (K ×ˢ L)
  upperPrimary_continuousOn : ∀ j,
    ContinuousOn (upperPrimary j)
      (K ×ˢ L)
  lowerTransverse_continuousOn : ∀ j,
    ContinuousOn (lowerTransverse j)
      (K ×ˢ L)
  upperTransverse_continuousOn : ∀ j,
    ContinuousOn (upperTransverse j)
      (K ×ˢ L)
  lower_zero_principal_product : ∀ j b, b ∈ K →
    lowerPrimary j (b, 0) = lowerNominal j b
  upper_zero_principal_product : ∀ j b, b ∈ K →
    upperPrimary j (b, 0) = upperNominal j b
  lower_amplitude_recovery : ∀ j p,
    p ∈ K ×ˢ L →
      lowerAmplitude j p ^ 2 = lowerGap j p * lowerUnit j p
  upper_amplitude_recovery : ∀ j p,
    p ∈ K ×ˢ L →
      upperAmplitude j p ^ 2 = upperGap j p * upperUnit j p
  lower_gap_colon : ∀ j p,
    p ∈ K ×ˢ L →
      lowerIncrement j p = lowerGap j p *
        (lowerNormal j p * lowerPrimary j p +
          upperGap j p * upperNormal j p ^ 2 * lowerTransverse j p)
  upper_gap_colon : ∀ j p,
    p ∈ K ×ˢ L →
      upperIncrement j p = upperGap j p *
        (upperNormal j p * upperPrimary j p +
          lowerGap j p * lowerNormal j p ^ 2 * upperTransverse j p)

/-- Lift nominal zero-section coefficients to the finite disjoint union of
the four base spaces. -/
def sixNodeSignedEndpointNominalFamilyLift
    {B : Type*}
    (f : SixNodeSignedEndpointChartIndex → B → ℝ) :
    SixNodeSignedEndpointChartIndex × B → ℝ :=
  fun p ↦ f p.1 p.2

namespace SixNodeFiniteSignedEndpointColonFamily

/-- The transverse functions in a finite signed family have one explicit
finite-maximum bound on the common compact tube. -/
theorem exists_transverse_finiteMaximum_bound
    {B E : Type*} [TopologicalSpace B] [TopologicalSpace E] [Zero E]
    {K : Set B} {L : Set E}
    (family : SixNodeFiniteSignedEndpointColonFamily B E K L)
    (hK : IsCompact K) (hL : IsCompact L) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ j p,
        p ∈ K ×ˢ L →
          |family.lowerTransverse j p| ≤ M) ∧
      ∀ j p,
        p ∈ K ×ˢ L →
          |family.upperTransverse j p| ≤ M := by
  exact exists_finiteMaximum_abs_bound_signedEndpointTransverse
    hK hL
      family.lowerTransverse family.upperTransverse
      family.lowerTransverse_continuousOn
      family.upperTransverse_continuousOn

end SixNodeFiniteSignedEndpointColonFamily

namespace SixNodePseudoOrbitFactorSequenceData

/-- The selected chart, zero-section base point, and transverse coordinate
for every completion block.  The geometric identifications with a
pseudo-orbit are theorem hypotheses below rather than dependent structure
fields; this keeps the selection object lightweight and reusable. -/
structure SixNodeFiniteSignedEndpointCompletionSampling
    (B E : Type*) where
  chart : ℕ → SixNodeSignedEndpointChartIndex
  basePoint : ℕ → B
  tangent : ℕ → E

namespace SixNodeFiniteSignedEndpointCompletionSampling

variable
    {B E : Type*} [TopologicalSpace B] [TopologicalSpace E] [Zero E]
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn}
    {base : ℕ → SixNodeCleanFixedSheetWeight lam}
    {K : Set B} {L : Set E}
    {family : SixNodeFiniteSignedEndpointColonFamily B E K L}

/-- Sampled lower primary coefficients. -/
def lowerPrimaryCoeff
    (family : SixNodeFiniteSignedEndpointColonFamily B E K L)
    (sample : SixNodeFiniteSignedEndpointCompletionSampling B E)
    (n : ℕ) : ℝ :=
  family.lowerPrimary (sample.chart n)
    (sample.basePoint n, sample.tangent n)

/-- Sampled upper primary coefficients. -/
def upperPrimaryCoeff
    (family : SixNodeFiniteSignedEndpointColonFamily B E K L)
    (sample : SixNodeFiniteSignedEndpointCompletionSampling B E)
    (n : ℕ) : ℝ :=
  family.upperPrimary (sample.chart n)
    (sample.basePoint n, sample.tangent n)

/-- Sampled lower transverse coefficients. -/
def lowerTransverseCoeff
    (family : SixNodeFiniteSignedEndpointColonFamily B E K L)
    (sample : SixNodeFiniteSignedEndpointCompletionSampling B E)
    (n : ℕ) : ℝ :=
  family.lowerTransverse (sample.chart n)
    (sample.basePoint n, sample.tangent n)

/-- Sampled upper transverse coefficients. -/
def upperTransverseCoeff
    (family : SixNodeFiniteSignedEndpointColonFamily B E K L)
    (sample : SixNodeFiniteSignedEndpointCompletionSampling B E)
    (n : ℕ) : ℝ :=
  family.upperTransverse (sample.chart n)
    (sample.basePoint n, sample.tangent n)

/-- The two signed amplitudes sampled in the selected chart. -/
def amplitudes
    (family : SixNodeFiniteSignedEndpointColonFamily B E K L)
    (sample : SixNodeFiniteSignedEndpointCompletionSampling B E)
    (n : ℕ) : ℝ × ℝ :=
  (family.lowerAmplitude (sample.chart n)
      (sample.basePoint n, sample.tangent n),
    family.upperAmplitude (sample.chart n)
      (sample.basePoint n, sample.tangent n))

/-- Sampling inside the retained tube transports the two signed amplitude
recovery equations to the pseudo-orbit endpoint gaps. -/
theorem amplitude_squares_eq_pseudoOrbit_gaps
    (sample : SixNodeFiniteSignedEndpointCompletionSampling B E)
    (hbasePoint : ∀ n, sample.basePoint n ∈ K)
    (htangent : ∀ n, sample.tangent n ∈ L)
    (hlowerGap : ∀ n,
      family.lowerGap (sample.chart n)
          (sample.basePoint n, sample.tangent n) =
        sixNodeLowerRootGapWeight lam (rho n))
    (hupperGap : ∀ n,
      family.upperGap (sample.chart n)
          (sample.basePoint n, sample.tangent n) =
        sixNodeUpperRootGapWeight lam (sigma n))
    (n : ℕ) :
    (sample.amplitudes family n).1 ^ 2 =
        sixNodeLowerRootGapWeight lam (rho n) *
          family.lowerUnit (sample.chart n)
            (sample.basePoint n, sample.tangent n) ∧
      (sample.amplitudes family n).2 ^ 2 =
        sixNodeUpperRootGapWeight lam (sigma n) *
          family.upperUnit (sample.chart n)
            (sample.basePoint n, sample.tangent n) := by
  have hp : (sample.basePoint n, sample.tangent n) ∈
      K ×ˢ L := ⟨hbasePoint n, htangent n⟩
  constructor
  · rw [amplitudes, family.lower_amplitude_recovery _ _ hp,
      hlowerGap]
  · rw [amplitudes, family.upper_amplitude_recovery _ _ hp,
      hupperGap]

/-- The recovered local colon equations become the exact labelled
current-to-return equations after transporting gaps, moving normals, and
returned increments through the sampling data. -/
theorem return_gapColon_equations
    (sample : SixNodeFiniteSignedEndpointCompletionSampling B E)
    (hbasePoint : ∀ n, sample.basePoint n ∈ K)
    (htangent : ∀ n, sample.tangent n ∈ L)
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
        sigmaReturn n - sigma n) :
    (∀ n,
      rhoReturn n - rho n =
        sixNodeLowerRootGapWeight lam (rho n) *
      (data.lowerIncomingNormal n * sample.lowerPrimaryCoeff family n +
            sixNodeUpperRootGapWeight lam (sigma n) *
              data.upperIncomingNormal n ^ 2 *
                sample.lowerTransverseCoeff family n)) ∧
      ∀ n,
        sigmaReturn n - sigma n =
          sixNodeUpperRootGapWeight lam (sigma n) *
            (data.upperIncomingNormal n * sample.upperPrimaryCoeff family n +
              sixNodeLowerRootGapWeight lam (rho n) *
                data.lowerIncomingNormal n ^ 2 *
                  sample.upperTransverseCoeff family n) := by
  constructor
  · intro n
    have hp : (sample.basePoint n, sample.tangent n) ∈
        K ×ˢ L := ⟨hbasePoint n, htangent n⟩
    have h := family.lower_gap_colon
      (sample.chart n) (sample.basePoint n, sample.tangent n) hp
    rw [hlowerIncrement, hlowerGap, hlowerNormal, hupperGap,
      hupperNormal] at h
    exact h
  · intro n
    have hp : (sample.basePoint n, sample.tangent n) ∈
        K ×ˢ L := ⟨hbasePoint n, htangent n⟩
    have h := family.upper_gap_colon
      (sample.chart n) (sample.basePoint n, sample.tangent n) hp
    rw [hupperIncrement, hupperGap, hupperNormal, hlowerGap,
      hlowerNormal] at h
    exact h

/-! ## Finite-family uniformization -/

set_option linter.style.haveILetI false in
/-- The finite signed family is one compact zero-section family after
adjoining the discrete four-element chart index to the base.  Applying
`exists_radius_scalarColonUniformCoefficientBounds_of_compact_zeroSection`
on that disjoint union gives one radius for a completion sequence whose
selected chart may change at every block. -/
theorem exists_radius_uniformCoefficientBounds_of_finiteSignedEndpointFamily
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
    (hlowerNominal : ∀ n,
      sixNodeLowerRootPrincipalCoefficient lam
          (base n : Fin 6 → ℝ) (rho n) (sigma n) =
        family.lowerNominal (sample.chart n) (sample.basePoint n))
    (hupperNominal : ∀ n,
      sixNodeUpperRootPrincipalCoefficient lam
          (base n : Fin 6 → ℝ) (rho n) (sigma n) =
        family.upperNominal (sample.chart n) (sample.basePoint n)) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ radius ∧
      ((∀ n, ‖sample.tangent n‖ < delta) →
        JointSignedFacePolynomialPresentation.UniformCoefficientBounds
          data base
          (scalarColonPolynomialPresentation
            (sample.lowerPrimaryCoeff family)
            (sample.upperPrimaryCoeff family)
            (sample.lowerTransverseCoeff family)
            (sample.upperTransverseCoeff family))
          (scalarColonPromotedFactors
            (sample.lowerPrimaryCoeff family)
            (sample.upperPrimaryCoeff family)
            (sample.lowerTransverseCoeff family)
            (sample.upperTransverseCoeff family))) := by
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
      (Set.univ : Set SixNodeSignedEndpointChartIndex) := by
    exact Set.toFinite
      (Set.univ : Set SixNodeSignedEndpointChartIndex) |>.isCompact
  have hfamilyK : IsCompact familyK := hindex.prod hK
  let familyPoint : ℕ → SixNodeSignedEndpointChartIndex × B :=
    fun n ↦ (sample.chart n, sample.basePoint n)
  have hfamilyPoint : ∀ n, familyPoint n ∈ familyK := by
    intro n
    exact ⟨Set.mem_univ _, hbasePoint n⟩
  apply data.exists_radius_scalarColonUniformCoefficientBounds_of_compact_zeroSection
    hord base
      (sample.lowerPrimaryCoeff family)
      (sample.upperPrimaryCoeff family)
      (sample.lowerTransverseCoeff family)
      (sample.upperTransverseCoeff family)
      hfamilyK hradius familyPoint hfamilyPoint sample.tangent
      (sixNodeSignedEndpointFamilyLift family.lowerPrimary)
      (sixNodeSignedEndpointFamilyLift family.upperPrimary)
      (sixNodeSignedEndpointFamilyLift family.lowerTransverse)
      (sixNodeSignedEndpointFamilyLift family.upperTransverse)
      (sixNodeSignedEndpointNominalFamilyLift family.lowerNominal)
      (sixNodeSignedEndpointNominalFamilyLift family.upperNominal)
  · exact continuousOn_sixNodeSignedEndpointFamilyLift
      family.lowerPrimary family.lowerPrimary_continuousOn
  · exact continuousOn_sixNodeSignedEndpointFamilyLift
      family.upperPrimary family.upperPrimary_continuousOn
  · exact continuousOn_sixNodeSignedEndpointFamilyLift
      family.lowerTransverse family.lowerTransverse_continuousOn
  · exact continuousOn_sixNodeSignedEndpointFamilyLift
      family.upperTransverse family.upperTransverse_continuousOn
  · intro p hp
    exact family.lower_zero_principal_product p.1 p.2 hp.2
  · intro p hp
    exact family.upper_zero_principal_product p.1 p.2 hp.2
  · intro n
    rfl
  · intro n
    rfl
  · intro n
    rfl
  · intro n
    rfl
  · intro n
    exact hlowerNominal n
  · intro n
    exact hupperNominal n

/-- Completion finite-family bridge. Besides the ordinary joint
source tube, all hypotheses are direct geometric identifications of a
signed-endpoint sample. One common signed-chart radius then supplies both
the polynomial realization and the uniform coefficient bounds, hence the
quantitative current/return normal form used by root convergence. -/
theorem
    exists_radius_nonempty_uniformCurrentReturnRootNormalForm_of_finiteSignedEndpointFamily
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
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ radius ∧
      ((∀ n, ‖sample.tangent n‖ < delta) →
        Nonempty (UniformCurrentReturnRootNormalForm hord data)) := by
  obtain ⟨delta, hdelta, hdeltaRadius, hbounds⟩ :=
    exists_radius_uniformCoefficientBounds_of_finiteSignedEndpointFamily
      hord data base hK hradius family sample hbasePoint
        hlowerNominal hupperNominal
  refine ⟨delta, hdelta, hdeltaRadius, ?_⟩
  intro hsampleSmall
  have htangent : ∀ n, sample.tangent n ∈
      Metric.closedBall (0 : E) radius := by
    intro n
    have hn : ‖sample.tangent n‖ ≤ radius :=
      (hsampleSmall n).le.trans hdeltaRadius
    simpa [Metric.mem_closedBall, dist_eq_norm] using hn
  have hcolon := return_gapColon_equations
    (family := family) sample hbasePoint htangent
      hlowerGap hupperGap hlowerNormal hupperNormal
      hlowerIncrement hupperIncrement
  let presentation := scalarColonPolynomialPresentation
    (sample.lowerPrimaryCoeff family)
    (sample.upperPrimaryCoeff family)
    (sample.lowerTransverseCoeff family)
    (sample.upperTransverseCoeff family)
  let promoted := scalarColonPromotedFactors
    (sample.lowerPrimaryCoeff family)
    (sample.upperPrimaryCoeff family)
    (sample.lowerTransverseCoeff family)
    (sample.upperTransverseCoeff family)
  have realization : JointSignedFacePolynomialRealization
      hord data base center presentation := by
    exact scalarColonPolynomialRealization_of_returnEquations
      hord data hSum base center baseData
        (sixNodeOrbitJointChartData_of_sourceTube
          hsource hordinarySmall)
        (sample.lowerPrimaryCoeff family)
        (sample.upperPrimaryCoeff family)
        (sample.lowerTransverseCoeff family)
        (sample.upperTransverseCoeff family)
        hcolon.1 hcolon.2
  have bounds :
      JointSignedFacePolynomialPresentation.UniformCoefficientBounds
        data base presentation promoted := by
    exact hbounds hsampleSmall
  exact JointSignedFacePolynomialPresentation.nonempty_uniformCurrentReturnRootNormalForm_of_sourceTube_and_signedFaceBounds
    hord data hSum base center baseData hepsilon hsource hordinarySmall
      presentation realization promoted bounds

/-- The preceding radius-normal-form conclusion plugs directly into the
existing root-convergence consumer.  This final adapter makes clear that no
additional chart algebra remains after finite-family sampling; the remaining
inputs are precisely the recurrence barriers and summability budgets. -/
theorem roots_tendsto_of_finiteSignedEndpointFamily_normalForm
    {B E : Type*} [NormedAddCommGroup E]
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (sample : SixNodeFiniteSignedEndpointCompletionSampling B E)
    {radius : ℝ}
    (hnormal : ∃ delta : ℝ, 0 < delta ∧ delta ≤ radius ∧
      ((∀ n, ‖sample.tangent n‖ < delta) →
        Nonempty (UniformCurrentReturnRootNormalForm hord data)))
    (recurrence : NonnegativeReturnedNormalRecurrence data)
    {N : ℕ}
    (hbarrierRho : ∀ n, N ≤ n → 0 ≤ data.lowerIncomingNormal n →
      -data.lowerReturnedNormal n ≤ data.lowerIncomingNormalError n)
    (hbarrierSigma : ∀ n, N ≤ n → 0 ≤ data.upperIncomingNormal n →
      -data.upperReturnedNormal n ≤ data.upperIncomingNormalError n)
    (hweightedRho : Summable (fun n ↦
      sixNodeLowerRootGapWeight lam (rho n) *
        data.lowerIncomingNormal n ^ 2))
    (hweightedSigma : Summable (fun n ↦
      sixNodeUpperRootGapWeight lam (sigma n) *
        data.upperIncomingNormal n ^ 2))
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|))
    (hrootSigma : Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|)) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ radius ∧
      ((∀ n, ‖sample.tangent n‖ < delta) →
        Summable (fun n ↦ |rho (n + 1) - rho n|) ∧
          Summable (fun n ↦ |sigma (n + 1) - sigma n|) ∧
          (∃ rhoStar : ℝ, Tendsto rho atTop (nhds rhoStar)) ∧
          ∃ sigmaStar : ℝ, Tendsto sigma atTop (nhds sigmaStar)) := by
  obtain ⟨delta, hdelta, hdeltaRadius, hform⟩ := hnormal
  refine ⟨delta, hdelta, hdeltaRadius, ?_⟩
  intro hsmall
  obtain ⟨uniform⟩ := hform hsmall
  exact data.roots_tendsto_of_uniformCurrentReturnRootNormalForm_and_externalBarrier
    hord recurrence uniform hbarrierRho hbarrierSigma
      hweightedRho hweightedSigma hrootRho hrootSigma

end SixNodeFiniteSignedEndpointCompletionSampling

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
