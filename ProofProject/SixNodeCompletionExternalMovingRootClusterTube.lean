module

public import ProofProject.SixNodeCompletionExternalMovingRootFiniteMassClosure

@[expose] public section


/-!
# Compact cluster tubes for six-node moving-root returns

The ordered completion retraction and either labelled root remain in a fixed
compact simplex--interval rectangle.  Their filter cluster points therefore
form a nonempty compact set, and the sequence tends to the neighbourhood
filter of that set.  Since the completion-external mass tends to zero, every
partial-insertion box enters every positive closed thickening of the embedded
zero-external cluster set.

Consequently, strict selected derivative signs and regularity on an open
neighbourhood of that compact set supply the complete quantitative tube used
by the finite-mass completion one-crossing theorem.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Generic core/endpoint cluster sets -/

/-- Cluster points of a shifted ordered six-node completion retraction paired
with one labelled endpoint sequence. -/
def sixNodeCompletionReturnBaseClusterSet
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ) (t : ℕ → ℝ) :
    Set SixNodeExternalReturnBase :=
  {p | MapClusterPt p atTop (fun n ↦
    (orderedCompletionRetraction hlam data hcard (N + n), t n))}

/-- Embed the preceding cluster set at zero duplicated external mass. -/
def sixNodeCompletionZeroExternalMovingClusterSet
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ) (t : ℕ → ℝ) :
    Set (SixNodeExternalReturnPoint ι) :=
  (fun p : SixNodeExternalReturnBase ↦ (p, (0 : ι → ℝ))) ''
    sixNodeCompletionReturnBaseClusterSet hlam data hcard N t

theorem isClosed_sixNodeCompletionReturnBaseClusterSet
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ) (t : ℕ → ℝ) :
    IsClosed (sixNodeCompletionReturnBaseClusterSet
      hlam data hcard N t) := by
  change IsClosed {p | ClusterPt p
    (Filter.map (fun n ↦
      (orderedCompletionRetraction hlam data hcard (N + n), t n)) atTop)}
  exact isClosed_setOfPred_clusterPt

theorem isCompact_sixNodeCompletionReturnBaseClusterSet
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ) (t : ℕ → ℝ)
    {a b : ℝ} (ht : ∀ n, t n ∈ Icc a b) :
    IsCompact (sixNodeCompletionReturnBaseClusterSet
      hlam data hcard N t) := by
  apply ((isCompact_stdSimplex ℝ (Fin 6)).prod isCompact_Icc).of_isClosed_subset
    (isClosed_sixNodeCompletionReturnBaseClusterSet
      hlam data hcard N t)
  intro p hp
  apply ((isClosed_stdSimplex ℝ (Fin 6)).prod isClosed_Icc).mem_of_mapClusterPt hp
  exact Filter.Eventually.of_forall fun n ↦ ⟨
    orderedCompletionRetraction_mem_stdSimplex_of_nonzero
      hlam hnonzero data hcard (by norm_num) (N + n), ht n⟩

theorem sixNodeCompletionReturnBaseClusterSet_nonempty
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ) (t : ℕ → ℝ)
    {a b : ℝ} (ht : ∀ n, t n ∈ Icc a b) :
    (sixNodeCompletionReturnBaseClusterSet
      hlam data hcard N t).Nonempty := by
  have hmem : ∀ᶠ n in atTop,
      (orderedCompletionRetraction hlam data hcard (N + n), t n) ∈
        (stdSimplex ℝ (Fin 6) ×ˢ Icc a b) :=
    Filter.Eventually.of_forall fun n ↦ ⟨
      orderedCompletionRetraction_mem_stdSimplex_of_nonzero
        hlam hnonzero data hcard (by norm_num) (N + n), ht n⟩
  obtain ⟨p, hp, hcluster⟩ :=
    ((isCompact_stdSimplex ℝ (Fin 6)).prod isCompact_Icc)
      |>.exists_mapClusterPt_of_frequently hmem.frequently
  exact ⟨p, hcluster⟩

theorem isCompact_sixNodeCompletionZeroExternalMovingClusterSet
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ) (t : ℕ → ℝ)
    {a b : ℝ} (ht : ∀ n, t n ∈ Icc a b) :
    IsCompact (sixNodeCompletionZeroExternalMovingClusterSet
      hlam data hcard N t) := by
  exact (isCompact_sixNodeCompletionReturnBaseClusterSet
    hlam hnonzero data hcard N t ht).image (by fun_prop)

theorem sixNodeCompletionZeroExternalMovingClusterSet_nonempty
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ) (t : ℕ → ℝ)
    {a b : ℝ} (ht : ∀ n, t n ∈ Icc a b) :
    (sixNodeCompletionZeroExternalMovingClusterSet
      hlam data hcard N t).Nonempty := by
  obtain ⟨p, hp⟩ := sixNodeCompletionReturnBaseClusterSet_nonempty
    hlam hnonzero data hcard N t ht
  exact ⟨(p, 0), ⟨p, hp, rfl⟩⟩

/-- Every partial external-mass insertion over the shifted core/endpoint
sequence eventually enters any prescribed positive closed thickening of its
zero-external cluster set. -/
theorem ThreeStepCompletionData.eventually_externalMovingBox_mem_cluster_cthickening
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ) (t : ℕ → ℝ)
    {a b : ℝ} (ht : ∀ n, t n ∈ Icc a b)
    {delta : ℝ} (hdelta : 0 < delta) :
    ∀ᶠ n in atTop, ∀ Z : ι → ℝ,
      (∀ k, Z k ∈ Icc 0
        (sixNodeCompletionExternalMass data (N + n) k)) →
      ((orderedCompletionRetraction hlam data hcard (N + n), t n), Z) ∈
        Metric.cthickening delta
          (sixNodeCompletionZeroExternalMovingClusterSet
            hlam data hcard N t) := by
  let base : ℕ → SixNodeExternalReturnBase := fun n ↦
    (orderedCompletionRetraction hlam data hcard (N + n), t n)
  let K : Set SixNodeExternalReturnBase :=
    sixNodeCompletionReturnBaseClusterSet hlam data hcard N t
  let E : ℕ → ι → ℝ := fun n ↦
    sixNodeCompletionExternalMass data (N + n)
  let outside : ℕ → ℝ := fun n ↦
    weightOutsideMass data.completion
      (spectralWeight (y (2 * (N + n))))
  have hbaseCompact : ∀ᶠ n in atTop,
      base n ∈ stdSimplex ℝ (Fin 6) ×ˢ Icc a b :=
    Filter.Eventually.of_forall fun n ↦ ⟨
      orderedCompletionRetraction_mem_stdSimplex_of_nonzero
        hlam hnonzero data hcard (by norm_num) (N + n), ht n⟩
  have hbaseNear : Tendsto base atTop (nhdsSet K) := by
    apply ((isCompact_stdSimplex ℝ (Fin 6)).prod isCompact_Icc)
      |>.tendsto_nhdsSet_of_mapClusterPt hbaseCompact
    intro p hp hcluster
    exact hcluster
  have hhalf : 0 < delta / 2 := div_pos hdelta (by norm_num)
  have hbaseThick : ∀ᶠ n in atTop,
      base n ∈ Metric.thickening (delta / 2) K :=
    hbaseNear.eventually (Metric.thickening_mem_nhdsSet K hhalf)
  have houtRaw : Tendsto (fun n ↦
      weightOutsideMass data.completion
        (spectralWeight (y (2 * n)))) atTop (nhds 0) :=
    data.even_outside_summable.tendsto_atTop_zero
  have hout : Tendsto outside atTop (nhds 0) := by
    have hshift := houtRaw.comp (tendsto_add_atTop_nat N)
    simpa [outside, Function.comp_def, Nat.add_comm] using hshift
  have houtSmall : ∀ᶠ n in atTop, outside n < delta / 2 :=
    hout.eventually (eventually_lt_nhds hhalf)
  filter_upwards [hbaseThick, houtSmall] with n hbaseN houtN
  intro Z hZ
  obtain ⟨p, hp, hbaseDist⟩ := Metric.mem_thickening_iff.mp hbaseN
  have hE (i : ι) : 0 ≤ E n i :=
    sixNodeCompletionExternalMass_nonneg data (N + n) i
  have hsumE : ∑ i, E n i = outside n := by
    simpa [E, outside] using
      sum_sixNodeCompletionExternalMass data (N + n)
  have houtNonneg : 0 ≤ outside n := by
    rw [← hsumE]
    exact Finset.sum_nonneg fun i _ ↦ hE i
  have hZnorm : ‖Z‖ ≤ outside n := by
    rw [pi_norm_le_iff_of_nonneg houtNonneg]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hZ i).1]
    calc
      Z i ≤ E n i := by simpa [E] using (hZ i).2
      _ ≤ ∑ j, E n j :=
        Finset.single_le_sum (fun j _ ↦ hE j) (Finset.mem_univ i)
      _ = outside n := hsumE
  have hZdist : dist Z 0 < delta / 2 := by
    rw [dist_zero_right]
    exact hZnorm.trans_lt houtN
  apply Metric.mem_cthickening_of_dist_le
    (base n, Z) (p, (0 : ι → ℝ)) delta
    (sixNodeCompletionZeroExternalMovingClusterSet
      hlam data hcard N t)
  · exact ⟨p, hp, rfl⟩
  · rw [Prod.dist_eq]
    have hmax :
        max (dist (base n) p) (dist Z (0 : ι → ℝ)) < delta / 2 :=
      max_lt hbaseDist hZdist
    exact hmax.le.trans (by linarith)

/-! ## Lower and upper cluster-sign one crossing -/

namespace SixNodePseudoOrbitFactorSequenceData

variable {lam : ι → ℝ} {y : ℕ → ι → ℝ}
  {hlam : Function.Injective lam}
  {completion : ThreeStepCompletionData lam y}
  {hcard : completion.completion.card = 6}
  {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
  {factorData : SixNodePseudoOrbitFactorSequenceData
    (orderedCompletionSpectrum hlam completion hcard)
    (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
    rho sigma rhoReturn sigmaReturn}

/-- Strict lower-response signs on the compact zero-external cluster set
produce the full finite-mass lower one-crossing alternative. -/
theorem eventually_oneSided_lowerIncoming_of_completion_movingClusterSigns
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (hneutral : (threeStepCompletionNeutralIndices completion).Nonempty)
    (hcoreForward : ∀ᶠ n in atTop,
      0 ≤ factorData.lowerIncomingNormal n →
        0 ≤ factorData.lowerReturnedNormal n)
    {U : Set (SixNodeExternalReturnPoint ι)}
    (hU : IsOpen U)
    (hKU : sixNodeCompletionZeroExternalMovingClusterSet
      hlam completion hcard N rho ⊆ U)
    (hregular : ∀ p ∈ U,
      SixNodeExternalReturnedMovingRootRegular
        (orderedCompletionSpectrum hlam completion hcard) lam p)
    (hpos : ∀ p ∈ sixNodeCompletionZeroExternalMovingClusterSet
        hlam completion hcard N rho,
      ∀ k ∈ threeStepCompletionNeutralIndices completion,
        0 < (fderiv ℝ
          (sixNodeExternalReturnedMovingLowerNormalJoint
            (orderedCompletionSpectrum hlam completion hcard) lam) p)
              (sixNodeExternalJointDirection k)) :
    (∀ᶠ n in atTop, 0 ≤ factorData.lowerIncomingNormal n) ∨
      (∀ᶠ n in atTop, factorData.lowerIncomingNormal n ≤ 0) := by
  let mu : Fin 6 → ℝ :=
    orderedCompletionSpectrum hlam completion hcard
  let K := sixNodeCompletionZeroExternalMovingClusterSet
    hlam completion hcard N rho
  have hrho (n : ℕ) : rho n ∈ Icc (mu 1) (mu 2) :=
    ⟨(factorData.root0 n).2.1.1.le, (factorData.root0 n).2.1.2.le⟩
  have hKcompact : IsCompact K :=
    isCompact_sixNodeCompletionZeroExternalMovingClusterSet
      hlam hnonzero completion hcard N rho hrho
  have hKne : K.Nonempty :=
    sixNodeCompletionZeroExternalMovingClusterSet_nonempty
      hlam hnonzero completion hcard N rho hrho
  obtain ⟨delta, k0, L, hdelta, hk0, hL, htubeU,
      htubeSelected, htubeAll⟩ :=
    ProofProject.IsCompact.exists_cthickening_sixNodeExternal_movingLower_derivative_bounds
      (lam := orderedCompletionSpectrum hlam completion hcard)
      lam (orderedCompletionSpectrum_strictMono
        hlam completion hcard).injective hKcompact hKne hneutral
          hU hKU hregular hpos
  apply factorData.eventually_oneSided_lowerIncoming_of_completion_movingJointTube
    hblock hnonzero hneutral hcoreForward hk0 hL
  · intro p hp
    exact hregular p (htubeU hp)
  · exact htubeSelected
  · exact htubeAll
  · exact completion.eventually_externalMovingBox_mem_cluster_cthickening
      hlam hblock hnonzero hcard N rho hrho hdelta

/-- Reflected upper cluster-sign one crossing. -/
theorem eventually_oneSided_upperIncoming_of_completion_movingClusterSigns
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (hneutral : (threeStepCompletionNeutralIndices completion).Nonempty)
    (hcoreForward : ∀ᶠ n in atTop,
      0 ≤ factorData.upperIncomingNormal n →
        0 ≤ factorData.upperReturnedNormal n)
    {U : Set (SixNodeExternalReturnPoint ι)}
    (hU : IsOpen U)
    (hKU : sixNodeCompletionZeroExternalMovingClusterSet
      hlam completion hcard N sigma ⊆ U)
    (hregular : ∀ p ∈ U,
      SixNodeExternalReturnedMovingRootRegular
        (orderedCompletionSpectrum hlam completion hcard) lam p)
    (hpos : ∀ p ∈ sixNodeCompletionZeroExternalMovingClusterSet
        hlam completion hcard N sigma,
      ∀ k ∈ threeStepCompletionNeutralIndices completion,
        0 < (fderiv ℝ
          (sixNodeExternalReturnedMovingUpperNormalJoint
            (orderedCompletionSpectrum hlam completion hcard) lam) p)
              (sixNodeExternalJointDirection k)) :
    (∀ᶠ n in atTop, 0 ≤ factorData.upperIncomingNormal n) ∨
      (∀ᶠ n in atTop, factorData.upperIncomingNormal n ≤ 0) := by
  let mu : Fin 6 → ℝ :=
    orderedCompletionSpectrum hlam completion hcard
  let K := sixNodeCompletionZeroExternalMovingClusterSet
    hlam completion hcard N sigma
  have hsigma (n : ℕ) : sigma n ∈ Icc (mu 3) (mu 4) :=
    ⟨(factorData.root0 n).2.2.1.le, (factorData.root0 n).2.2.2.le⟩
  have hKcompact : IsCompact K :=
    isCompact_sixNodeCompletionZeroExternalMovingClusterSet
      hlam hnonzero completion hcard N sigma hsigma
  have hKne : K.Nonempty :=
    sixNodeCompletionZeroExternalMovingClusterSet_nonempty
      hlam hnonzero completion hcard N sigma hsigma
  obtain ⟨delta, k0, L, hdelta, hk0, hL, htubeU,
      htubeSelected, htubeAll⟩ :=
    ProofProject.IsCompact.exists_cthickening_sixNodeExternal_movingUpper_derivative_bounds
      (lam := orderedCompletionSpectrum hlam completion hcard)
      lam (orderedCompletionSpectrum_strictMono
        hlam completion hcard).injective hKcompact hKne hneutral
          hU hKU hregular hpos
  apply factorData.eventually_oneSided_upperIncoming_of_completion_movingJointTube
    hblock hnonzero hneutral hcoreForward hk0 hL
  · intro p hp
    exact hregular p (htubeU hp)
  · exact htubeSelected
  · exact htubeAll
  · exact completion.eventually_externalMovingBox_mem_cluster_cthickening
      hlam hblock hnonzero hcard N sigma hsigma hdelta

/-! ## Root convergence from cluster signs -/

/-- Maximal lower-component closure: compact-cluster response signs give
one crossing, the uniform current-to-return form orients the main root
increment, and the completion chord theory supplies the opposite weighted
normal budget. -/
theorem lowerRoot_tendsto_of_completion_movingClusterSigns
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (hneutral : (threeStepCompletionNeutralIndices completion).Nonempty)
    (hcoreForward : ∀ᶠ n in atTop,
      0 ≤ factorData.lowerIncomingNormal n →
        0 ≤ factorData.lowerReturnedNormal n)
    (uniform : UniformCurrentReturnRootNormalForm
      (by
        have hmono := orderedCompletionSpectrum_strictMono
          hlam completion hcard
        exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
          hmono (by decide), hmono (by decide)⟩)
      factorData)
    {U : Set (SixNodeExternalReturnPoint ι)}
    (hU : IsOpen U)
    (hKU : sixNodeCompletionZeroExternalMovingClusterSet
      hlam completion hcard N rho ⊆ U)
    (hregular : ∀ p ∈ U,
      SixNodeExternalReturnedMovingRootRegular
        (orderedCompletionSpectrum hlam completion hcard) lam p)
    (hpos : ∀ p ∈ sixNodeCompletionZeroExternalMovingClusterSet
        hlam completion hcard N rho,
      ∀ k ∈ threeStepCompletionNeutralIndices completion,
        0 < (fderiv ℝ
          (sixNodeExternalReturnedMovingLowerNormalJoint
            (orderedCompletionSpectrum hlam completion hcard) lam) p)
              (sixNodeExternalJointDirection k))
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|)) :
    Summable (fun n ↦ |rho (n + 1) - rho n|) ∧
      ∃ rhoStar : ℝ,
        rhoStar ∈ Icc
          (orderedCompletionSpectrum hlam completion hcard 1)
          (orderedCompletionSpectrum hlam completion hcard 2) ∧
        Tendsto rho atTop (nhds rhoStar) := by
  have hone :=
    factorData.eventually_oneSided_lowerIncoming_of_completion_movingClusterSigns
      hblock hnonzero hneutral hcoreForward hU hKU hregular hpos
  have hweighted := completion.shifted_sixNode_weightedIncomingNormals_summable
    hlam hblock hcard factorData
  obtain ⟨C, _hC, hcrossRho, _hcrossSigma⟩ :=
    uniform.exists_gapWeightedCrossCoeff_bound
  apply factorData.lowerRoot_tendsto_of_currentReturnRootNormalForm_and_eventually_oneSided
    uniform.normalForm hone hweighted.2 (N := 0) (C := C)
  · intro n _hn
    exact (uniform.coefficientRho_le n).trans
      (neg_nonpos.mpr uniform.lowerRate_pos.le)
  · exact hcrossRho
  · exact hrootRho

/-- Reflected upper-component maximal closure. -/
theorem upperRoot_tendsto_of_completion_movingClusterSigns
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (hneutral : (threeStepCompletionNeutralIndices completion).Nonempty)
    (hcoreForward : ∀ᶠ n in atTop,
      0 ≤ factorData.upperIncomingNormal n →
        0 ≤ factorData.upperReturnedNormal n)
    (uniform : UniformCurrentReturnRootNormalForm
      (by
        have hmono := orderedCompletionSpectrum_strictMono
          hlam completion hcard
        exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
          hmono (by decide), hmono (by decide)⟩)
      factorData)
    {U : Set (SixNodeExternalReturnPoint ι)}
    (hU : IsOpen U)
    (hKU : sixNodeCompletionZeroExternalMovingClusterSet
      hlam completion hcard N sigma ⊆ U)
    (hregular : ∀ p ∈ U,
      SixNodeExternalReturnedMovingRootRegular
        (orderedCompletionSpectrum hlam completion hcard) lam p)
    (hpos : ∀ p ∈ sixNodeCompletionZeroExternalMovingClusterSet
        hlam completion hcard N sigma,
      ∀ k ∈ threeStepCompletionNeutralIndices completion,
        0 < (fderiv ℝ
          (sixNodeExternalReturnedMovingUpperNormalJoint
            (orderedCompletionSpectrum hlam completion hcard) lam) p)
              (sixNodeExternalJointDirection k))
    (hrootSigma : Summable
      (fun n ↦ |sigma (n + 1) - sigmaReturn n|)) :
    Summable (fun n ↦ |sigma (n + 1) - sigma n|) ∧
      ∃ sigmaStar : ℝ,
        sigmaStar ∈ Icc
          (orderedCompletionSpectrum hlam completion hcard 3)
          (orderedCompletionSpectrum hlam completion hcard 4) ∧
        Tendsto sigma atTop (nhds sigmaStar) := by
  have hone :=
    factorData.eventually_oneSided_upperIncoming_of_completion_movingClusterSigns
      hblock hnonzero hneutral hcoreForward hU hKU hregular hpos
  have hweighted := completion.shifted_sixNode_weightedIncomingNormals_summable
    hlam hblock hcard factorData
  obtain ⟨C, _hC, _hcrossRho, hcrossSigma⟩ :=
    uniform.exists_gapWeightedCrossCoeff_bound
  apply factorData.upperRoot_tendsto_of_currentReturnRootNormalForm_and_eventually_oneSided
    uniform.normalForm hone hweighted.1 (N := 0) (C := C)
  · intro n _hn
    exact uniform.upperRate_pos.le.trans (uniform.coefficientSigma_ge n)
  · exact hcrossSigma
  · exact hrootSigma

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
