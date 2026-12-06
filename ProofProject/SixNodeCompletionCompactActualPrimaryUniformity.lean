module

public import ProofProject.SixNodeCompletionClusterwiseActualPrimaryCases
public import ProofProject.SixNodeCompletionSignedEndpointFamilySampling

@[expose] public section


/-!
# Compact uniformity for clusterwise actual-primary coefficients

The clusterwise-to-tail diagonal argument needs one bound for the two
transverse coefficients chosen before the convergent cluster subsequence.
This file supplies the precise compactness bridge that produces that bound.

Only the transverse coefficients are required to come from continuous
functions on a common compact parameter set.  Primary coefficients and the
parameter samples may still be chosen independently on every convergent
subsequence.  Thus the interface does not impose compatibility of local
colon germs beyond the one datum that has to be uniform.

The final section gives the corresponding adapter for the existing
`SixNodeFiniteSignedEndpointColonFamily`.  Its finite-maximum theorem is
exactly the compact parameter estimate needed here.
-/

namespace ProofProject

noncomputable section

open Filter Set
open SixNodePseudoOrbitFactorSequenceData

variable {iota : Type*} [Fintype iota] [DecidableEq iota]

/-! ## The minimal compact transverse envelope -/

/-- Actual-primary colon data on one convergent subsequence whose transverse
coefficients are sampled from two fixed functions on a common parameter
space.  Membership in the retained compact set is only eventual, which is
all the tail sampler uses. -/
structure SixNodeCompactTransverseActualPrimarySubsequenceData
    {X : Type*} [TopologicalSpace X]
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (phi : ℕ → ℕ) (K : Set X)
    (lowerTransverse upperTransverse : X → ℝ) where
  parameter : ℕ → X
  lowerPrimary : ℕ → ℝ
  upperPrimary : ℕ → ℝ
  parameter_mem : ∀ᶠ n in atTop, parameter n ∈ K
  lowerTracking : Tendsto (fun n ↦
    lowerPrimary n -
      sixNodeLowerRootPrincipalCoefficient lam
        (w (phi n)) (rho (phi n)) (sigma (phi n))) atTop (nhds 0)
  upperTracking : Tendsto (fun n ↦
    upperPrimary n -
      sixNodeUpperRootPrincipalCoefficient lam
        (w (phi n)) (rho (phi n)) (sigma (phi n))) atTop (nhds 0)
  colon : ∀ᶠ n in atTop,
    rhoReturn (phi n) - rho (phi n) =
        sixNodeLowerRootGapWeight lam (rho (phi n)) *
          (data.lowerIncomingNormal (phi n) * lowerPrimary n +
            sixNodeUpperRootGapWeight lam (sigma (phi n)) *
              data.upperIncomingNormal (phi n) ^ 2 *
                lowerTransverse (parameter n)) ∧
      sigmaReturn (phi n) - sigma (phi n) =
        sixNodeUpperRootGapWeight lam (sigma (phi n)) *
          (data.upperIncomingNormal (phi n) * upperPrimary n +
            sixNodeLowerRootGapWeight lam (rho (phi n)) *
              data.lowerIncomingNormal (phi n) ^ 2 *
                upperTransverse (parameter n))

/-- Completion compact-parametric provider. The compact set and the
two transverse functions are selected once for a factor sequence, before
the convergent cluster subsequence. All other local choices remain
subsequence-dependent. -/
def SixNodeCompletionCompactTransverseActualPrimarySubsequenceProvider
    (X : Type*) [TopologicalSpace X]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) : Prop :=
  ∀ {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ},
    ∀ data : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction
        hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn,
    ∃ K : Set X, ∃ lowerTransverse upperTransverse : X → ℝ,
      IsCompact K ∧
      ContinuousOn lowerTransverse K ∧
      ContinuousOn upperTransverse K ∧
      ∀ (phi : ℕ → ℕ) (base : Fin 6 → ℝ),
        StrictMono phi →
        Tendsto (fun n ↦ orderedCompletionRetraction
          hlam completion hcard (N + phi n)) atTop (nhds base) →
        Nonempty (SixNodeCompactTransverseActualPrimarySubsequenceData
          data phi K lowerTransverse upperTransverse)

/-- Two real-valued continuous functions on one compact set have a single
nonnegative common absolute-value bound. -/
theorem exists_common_abs_bound_of_compact
    {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K)
    {f g : X → ℝ} (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, x ∈ K → |f x| ≤ C ∧ |g x| ≤ C := by
  obtain ⟨Cf, hCf⟩ := bddAbove_def.mp
    (hK.bddAbove_image hf.abs)
  obtain ⟨Cg, hCg⟩ := bddAbove_def.mp
    (hK.bddAbove_image hg.abs)
  refine ⟨max 0 (max Cf Cg), le_max_left _ _, ?_⟩
  intro x hx
  constructor
  · exact (hCf |f x| ⟨x, hx, rfl⟩).trans
      ((le_max_left Cf Cg).trans (le_max_right 0 (max Cf Cg)))
  · exact (hCg |g x| ⟨x, hx, rfl⟩).trans
      ((le_max_right Cf Cg).trans (le_max_right 0 (max Cf Cg)))

/-- Compact-parametric clusterwise data supplies the one pre-subsequence
transverse bound required by the global diagonal patching theorem. -/
theorem
    SixNodeCompletionCompactTransverseActualPrimarySubsequenceProvider.toUniformlyBoundedProvider
    {X : Type*} [TopologicalSpace X]
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    (provider :
      SixNodeCompletionCompactTransverseActualPrimarySubsequenceProvider
        X hlam completion hcard) :
    SixNodeCompletionUniformlyBoundedActualPrimarySubsequenceProvider
      hlam completion hcard := by
  intro N rho sigma rhoReturn sigmaReturn data
  obtain ⟨K, lowerTransverse, upperTransverse, hK,
      hlowerContinuous, hupperContinuous, hlocal⟩ := provider data
  obtain ⟨crossBound, hcrossBound, hbound⟩ :=
    exists_common_abs_bound_of_compact hK
      hlowerContinuous hupperContinuous
  refine ⟨crossBound, hcrossBound, ?_⟩
  intro phi base hphi hbase
  obtain ⟨subsequenceData⟩ := hlocal phi base hphi hbase
  refine ⟨{
    lowerPrimary := subsequenceData.lowerPrimary
    upperPrimary := subsequenceData.upperPrimary
    lowerTransverse := fun n ↦ lowerTransverse (subsequenceData.parameter n)
    upperTransverse := fun n ↦ upperTransverse (subsequenceData.parameter n)
    lowerTracking := subsequenceData.lowerTracking
    upperTracking := subsequenceData.upperTracking
    transverseBound := ?_
    colon := subsequenceData.colon }⟩
  filter_upwards [subsequenceData.parameter_mem] with n hn
  exact hbound (subsequenceData.parameter n) hn

/-! ## A finite-cover formulation for local chart providers -/

namespace SixNodeActualPrimarySubsequenceWitnessData

/-- Increasing the displayed transverse bound preserves a subsequence
witness. -/
def mono
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn}
    {phi : ℕ → ℕ} {C D : ℝ}
    (witness : SixNodeActualPrimarySubsequenceWitnessData data phi C)
    (hCD : C ≤ D) :
    SixNodeActualPrimarySubsequenceWitnessData data phi D where
  lowerPrimary := witness.lowerPrimary
  upperPrimary := witness.upperPrimary
  lowerTransverse := witness.lowerTransverse
  upperTransverse := witness.upperTransverse
  lowerTracking := witness.lowerTracking
  upperTracking := witness.upperTracking
  transverseBound := by
    filter_upwards [witness.transverseBound] with n hn
    exact ⟨hn.1.trans hCD, hn.2.trans hCD⟩
  colon := witness.colon

end SixNodeActualPrimarySubsequenceWitnessData

/-- Local chart version of the compact transverse hypothesis.  Every point
of a compact cluster set has an open neighbourhood on which one bound works
for all convergent subsequences with limit in that neighbourhood.  This is
strictly weaker than choosing a single global coefficient family, and is the
natural interface for finitely many positive, one-face, and self-dual local
constructions.

The neighbourhood-uniform clause is essential: pointwise bounds at the
centre alone do not become uniform merely because the set of centres is
compact. -/
def SixNodeCompletionLocallyUniformActualPrimarySubsequenceProvider
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) : Prop :=
  ∀ {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ},
    ∀ data : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction
        hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn,
    ∃ K : Set (Fin 6 → ℝ),
      IsCompact K ∧
      (∀ (phi : ℕ → ℕ) (base : Fin 6 → ℝ),
        StrictMono phi →
        Tendsto (fun n ↦ orderedCompletionRetraction
          hlam completion hcard (N + phi n)) atTop (nhds base) →
        base ∈ K) ∧
      ∀ center : K,
        ∃ U : Set (Fin 6 → ℝ),
          IsOpen U ∧ center.1 ∈ U ∧
          ∃ crossBound : ℝ, 0 ≤ crossBound ∧
            ∀ (phi : ℕ → ℕ) (base : Fin 6 → ℝ),
              StrictMono phi →
              Tendsto (fun n ↦ orderedCompletionRetraction
                hlam completion hcard (N + phi n)) atTop (nhds base) →
              base ∈ U →
              Nonempty (SixNodeActualPrimarySubsequenceWitnessData
                data phi crossBound)

/-- A finite subcover and the sum of its nonnegative local bounds turn
locally uniform cluster charts into the single pre-subsequence bound required
by the completion sampler. -/
theorem
    SixNodeCompletionLocallyUniformActualPrimarySubsequenceProvider.toUniformlyBoundedProvider
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    (provider :
      SixNodeCompletionLocallyUniformActualPrimarySubsequenceProvider
        hlam completion hcard) :
    SixNodeCompletionUniformlyBoundedActualPrimarySubsequenceProvider
      hlam completion hcard := by
  classical
  intro N rho sigma rhoReturn sigmaReturn data
  obtain ⟨K, hK, hlimitMem, hlocal⟩ := provider data
  choose U hUopen hcenterMem C hC hchart using hlocal
  have hcover : K ⊆ ⋃ center : K, U center := by
    intro base hbase
    exact mem_iUnion.mpr ⟨⟨base, hbase⟩, hcenterMem ⟨base, hbase⟩⟩
  obtain ⟨charts, hcharts⟩ :=
    hK.elim_finite_subcover U hUopen hcover
  let crossBound : ℝ := ∑ center ∈ charts, C center
  have hcrossBound : 0 ≤ crossBound := by
    dsimp only [crossBound]
    exact Finset.sum_nonneg fun center hcenter ↦ hC center
  refine ⟨crossBound, hcrossBound, ?_⟩
  intro phi base hphi hbase
  have hbaseK : base ∈ K := hlimitMem phi base hphi hbase
  obtain ⟨center, hcenterChart, hbaseU⟩ :=
    mem_iUnion₂.mp (hcharts hbaseK)
  obtain ⟨witness⟩ := hchart center phi base hphi hbase hbaseU
  have hlocal_le : C center ≤ crossBound := by
    dsimp only [crossBound]
    exact Finset.single_le_sum
      (fun other _ ↦ hC other) hcenterChart
  exact ⟨witness.mono hlocal_le⟩

/-! ## Adapter for the existing finite signed-endpoint family -/

/-- A sample from one fixed finite signed-endpoint family on a convergent
completion subsequence. The exact colon equations and primary tracking are
kept as the sampling obligations; compactness of the family
will supply the transverse bound automatically. -/
structure SixNodeFiniteFamilyActualPrimarySubsequenceData
    {B E : Type*} [TopologicalSpace B] [TopologicalSpace E] [Zero E]
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (phi : ℕ → ℕ) {K : Set B} {L : Set E}
    (family : SixNodeFiniteSignedEndpointColonFamily B E K L) where
  sample : SixNodeFiniteSignedEndpointCompletionSampling B E
  sample_mem : ∀ᶠ n in atTop,
    sample.basePoint n ∈ K ∧ sample.tangent n ∈ L
  lowerTracking : Tendsto (fun n ↦
    sample.lowerPrimaryCoeff family n -
      sixNodeLowerRootPrincipalCoefficient lam
        (w (phi n)) (rho (phi n)) (sigma (phi n))) atTop (nhds 0)
  upperTracking : Tendsto (fun n ↦
    sample.upperPrimaryCoeff family n -
      sixNodeUpperRootPrincipalCoefficient lam
        (w (phi n)) (rho (phi n)) (sigma (phi n))) atTop (nhds 0)
  colon : ∀ᶠ n in atTop,
    rhoReturn (phi n) - rho (phi n) =
        sixNodeLowerRootGapWeight lam (rho (phi n)) *
          (data.lowerIncomingNormal (phi n) *
              sample.lowerPrimaryCoeff family n +
            sixNodeUpperRootGapWeight lam (sigma (phi n)) *
              data.upperIncomingNormal (phi n) ^ 2 *
                sample.lowerTransverseCoeff family n) ∧
      sigmaReturn (phi n) - sigma (phi n) =
        sixNodeUpperRootGapWeight lam (sigma (phi n)) *
          (data.upperIncomingNormal (phi n) *
              sample.upperPrimaryCoeff family n +
            sixNodeLowerRootGapWeight lam (rho (phi n)) *
              data.lowerIncomingNormal (phi n) ^ 2 *
                sample.upperTransverseCoeff family n)

/-- A single finite signed-endpoint family, chosen before the cluster
subsequence, is the concrete compact parameter package sufficient for a
uniformly bounded actual-primary provider. -/
def SixNodeCompletionFiniteFamilyActualPrimarySubsequenceProvider
    (B E : Type*) [TopologicalSpace B] [TopologicalSpace E] [Zero E]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) : Prop :=
  ∀ {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ},
    ∀ data : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction
        hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn,
    ∃ K : Set B, ∃ L : Set E,
      ∃ family : SixNodeFiniteSignedEndpointColonFamily B E K L,
        IsCompact K ∧ IsCompact L ∧
        ∀ (phi : ℕ → ℕ) (base : Fin 6 → ℝ),
          StrictMono phi →
          Tendsto (fun n ↦ orderedCompletionRetraction
            hlam completion hcard (N + phi n)) atTop (nhds base) →
          Nonempty (SixNodeFiniteFamilyActualPrimarySubsequenceData
            data phi family)

/-- The finite-family maximum is selected before any convergent cluster
subsequence and bounds every later signed-endpoint sample. -/
theorem
    SixNodeCompletionFiniteFamilyActualPrimarySubsequenceProvider.toUniformlyBoundedProvider
    {B E : Type*} [TopologicalSpace B] [TopologicalSpace E] [Zero E]
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    (provider : SixNodeCompletionFiniteFamilyActualPrimarySubsequenceProvider
      B E hlam completion hcard) :
    SixNodeCompletionUniformlyBoundedActualPrimarySubsequenceProvider
      hlam completion hcard := by
  intro N rho sigma rhoReturn sigmaReturn data
  obtain ⟨K, L, family, hK, hL, hlocal⟩ := provider data
  obtain ⟨crossBound, hcrossBound,
      hlowerBound, hupperBound⟩ :=
    family.exists_transverse_finiteMaximum_bound hK hL
  refine ⟨crossBound, hcrossBound, ?_⟩
  intro phi base hphi hbase
  obtain ⟨subsequenceData⟩ := hlocal phi base hphi hbase
  refine ⟨{
    lowerPrimary := subsequenceData.sample.lowerPrimaryCoeff family
    upperPrimary := subsequenceData.sample.upperPrimaryCoeff family
    lowerTransverse := subsequenceData.sample.lowerTransverseCoeff family
    upperTransverse := subsequenceData.sample.upperTransverseCoeff family
    lowerTracking := subsequenceData.lowerTracking
    upperTracking := subsequenceData.upperTracking
    transverseBound := ?_
    colon := subsequenceData.colon }⟩
  filter_upwards [subsequenceData.sample_mem] with n hn
  exact ⟨hlowerBound (subsequenceData.sample.chart n)
      (subsequenceData.sample.basePoint n, subsequenceData.sample.tangent n) hn,
    hupperBound (subsequenceData.sample.chart n)
      (subsequenceData.sample.basePoint n, subsequenceData.sample.tangent n) hn⟩

end

end ProofProject
