module

public import ProofProject.FiveNodeCompletionExternalOneCrossing
public import ProofProject.FiveNodeExternalFiniteMassQuantitativeTube

@[expose] public section


/-!
# The compact zero-external cluster tube of a five-node completion tail

The ordered completion retractions live in the compact simplex.  Their set
of filter cluster points is therefore compact and nonempty, and the sequence
tends to the neighbourhood filter of that set.  Since all completion-external
mass tends to zero, every coordinate box between zero and the actual external
mass eventually lies in any prescribed positive closed thickening of the
zero-external cluster set.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Cluster points of the ordered five-node completion retractions. -/
def fiveNodeCompletionCoreClusterSet
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) : Set (Fin 5 → ℝ) :=
  {v | MapClusterPt v atTop
    (orderedCompletionRetraction hlam data hcard)}

/-- The same cluster set embedded at zero duplicated external mass. -/
def fiveNodeCompletionZeroExternalClusterSet
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) :
    Set (FiveNodeExternalReturnPoint ι) :=
  (fun v : Fin 5 → ℝ ↦ (v, (0 : ι → ℝ))) ''
    fiveNodeCompletionCoreClusterSet hlam data hcard

theorem isClosed_fiveNodeCompletionCoreClusterSet
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) :
    IsClosed (fiveNodeCompletionCoreClusterSet hlam data hcard) := by
  change IsClosed {v | ClusterPt v
    (Filter.map (orderedCompletionRetraction hlam data hcard) atTop)}
  exact isClosed_setOfPred_clusterPt

theorem isCompact_fiveNodeCompletionCoreClusterSet
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) :
    IsCompact (fiveNodeCompletionCoreClusterSet hlam data hcard) := by
  apply (isCompact_stdSimplex ℝ (Fin 5)).of_isClosed_subset
    (isClosed_fiveNodeCompletionCoreClusterSet hlam data hcard)
  intro v hv
  apply (isClosed_stdSimplex ℝ (Fin 5)).mem_of_mapClusterPt hv
  exact Filter.Eventually.of_forall fun n ↦
    orderedCompletionRetraction_mem_stdSimplex_of_nonzero
      hlam hnonzero data hcard (by norm_num) n

theorem fiveNodeCompletionCoreClusterSet_nonempty
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) :
    (fiveNodeCompletionCoreClusterSet hlam data hcard).Nonempty := by
  have hmem : ∀ᶠ n in atTop,
      orderedCompletionRetraction hlam data hcard n ∈
        stdSimplex ℝ (Fin 5) :=
    Filter.Eventually.of_forall fun n ↦
      orderedCompletionRetraction_mem_stdSimplex_of_nonzero
        hlam hnonzero data hcard (by norm_num) n
  obtain ⟨v, hv, hcluster⟩ :=
    (isCompact_stdSimplex ℝ (Fin 5)).exists_mapClusterPt_of_frequently
      hmem.frequently
  exact ⟨v, hcluster⟩

theorem isCompact_fiveNodeCompletionZeroExternalClusterSet
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) :
    IsCompact (fiveNodeCompletionZeroExternalClusterSet hlam data hcard) := by
  exact (isCompact_fiveNodeCompletionCoreClusterSet
    hlam hnonzero data hcard).image (by fun_prop)

theorem fiveNodeCompletionZeroExternalClusterSet_nonempty
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) :
    (fiveNodeCompletionZeroExternalClusterSet hlam data hcard).Nonempty := by
  obtain ⟨v, hv⟩ :=
    fiveNodeCompletionCoreClusterSet_nonempty
      hlam hnonzero data hcard
  exact ⟨(v, 0), ⟨v, hv, rfl⟩⟩

/-- Every actual finite external-mass box eventually enters an arbitrary
positive closed thickening of the zero-external cluster set. -/
theorem ThreeStepCompletionData.eventually_externalBox_mem_cluster_cthickening
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {delta : ℝ} (hdelta : 0 < delta) :
    ∀ᶠ n in atTop, ∀ Z : ι → ℝ,
      (∀ k, Z k ∈ Icc 0
        (fiveNodeCompletionExternalMass data
          (spectralWeight (y (2 * n))) k)) →
      (orderedCompletionRetraction hlam data hcard n, Z) ∈
        Metric.cthickening delta
          (fiveNodeCompletionZeroExternalClusterSet hlam data hcard) := by
  let w : ℕ → Fin 5 → ℝ := orderedCompletionRetraction hlam data hcard
  let K : Set (Fin 5 → ℝ) :=
    fiveNodeCompletionCoreClusterSet hlam data hcard
  let E : ℕ → ι → ℝ := fun n ↦
    fiveNodeCompletionExternalMass data (spectralWeight (y (2 * n)))
  let outside : ℕ → ℝ := fun n ↦
    weightOutsideMass data.completion (spectralWeight (y (2 * n)))
  have hwSimplex : ∀ᶠ n in atTop, w n ∈ stdSimplex ℝ (Fin 5) :=
    Filter.Eventually.of_forall fun n ↦
      orderedCompletionRetraction_mem_stdSimplex_of_nonzero
        hlam hnonzero data hcard (by norm_num) n
  have hwNear : Tendsto w atTop (nhdsSet K) := by
    apply (isCompact_stdSimplex ℝ (Fin 5)).tendsto_nhdsSet_of_mapClusterPt
      hwSimplex
    intro v hv hcluster
    exact hcluster
  have hhalf : 0 < delta / 2 := div_pos hdelta (by norm_num)
  have hwThick : ∀ᶠ n in atTop, w n ∈ Metric.thickening (delta / 2) K :=
    hwNear.eventually (Metric.thickening_mem_nhdsSet K hhalf)
  have hout : Tendsto outside atTop (nhds 0) := by
    simpa [outside] using data.even_outside_summable.tendsto_atTop_zero
  have houtSmall : ∀ᶠ n in atTop, outside n < delta / 2 :=
    hout.eventually (eventually_lt_nhds hhalf)
  filter_upwards [hwThick, houtSmall] with n hwn houtn
  intro Z hZ
  obtain ⟨v, hv, hwv⟩ := Metric.mem_thickening_iff.mp hwn
  have hE (i : ι) : 0 ≤ E n i := by
    dsimp [E, fiveNodeCompletionExternalMass]
    split <;> simp [spectralWeight, sq_nonneg]
  have hsumE : ∑ i, E n i = outside n := by
    simpa [E, outside] using
      sum_fiveNodeCompletionExternalMass data
        (spectralWeight (y (2 * n)))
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
    exact hZnorm.trans_lt houtn
  apply Metric.mem_cthickening_of_dist_le
    (w n, Z) (v, (0 : ι → ℝ)) delta
    (fiveNodeCompletionZeroExternalClusterSet hlam data hcard)
  · exact ⟨v, hv, rfl⟩
  · rw [Prod.dist_eq]
    have hmax :
        max (dist (w n) v) (dist Z (0 : ι → ℝ)) < delta / 2 :=
      max_lt hwv hZdist
    calc
      max (dist (w n) v) (dist Z (0 : ι → ℝ)) ≤ delta / 2 := hmax.le
      _ ≤ delta := by linarith

/-- Pointwise strict selected signs and regularity on an open neighbourhood
of the compact zero-external cluster set produce the whole common tube and
hence the actual completion moment-normal one-crossing conclusion. -/
theorem fiveNodeCompletion_momentNormalEventuallyOriented_of_cluster_signs
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (orientation : ℝ)
    (horientation : orientation = 1 ∨ orientation = -1)
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty)
    {U : Set (FiveNodeExternalReturnPoint ι)}
    (hU : IsOpen U)
    (hKU : fiveNodeCompletionZeroExternalClusterSet hlam data hcard ⊆ U)
    (hregular : ∀ p ∈ U,
      FiveNodeExternalReturnedJointRegular
        (orderedCompletionSpectrum hlam data hcard) lam data.energy p)
    (hpos : ∀ p ∈
        fiveNodeCompletionZeroExternalClusterSet hlam data hcard,
      ∀ k ∈ threeStepCompletionNeutralIndices data,
        0 < orientation *
          (fderiv ℝ
            (fiveNodeExternalReturnedRescaledRegularNormalJoint
              (orderedCompletionSpectrum hlam data hcard)
              lam data.energy) p) (fiveNodeExternalJointDirection k)) :
    FiveNodeCompletionMomentNormalEventuallyOriented hlam data hcard := by
  let K := fiveNodeCompletionZeroExternalClusterSet hlam data hcard
  have hKcompact : IsCompact K :=
    isCompact_fiveNodeCompletionZeroExternalClusterSet
      hlam hnonzero data hcard
  have hKne : K.Nonempty :=
    fiveNodeCompletionZeroExternalClusterSet_nonempty
      hlam hnonzero data hcard
  obtain ⟨delta, k0, L, hdelta, hk0, hL, htubeU,
      htubeSelected, htubeAll⟩ :=
    ProofProject.IsCompact.exists_cthickening_fiveNodeExternal_joint_oriented_derivative_bounds
      (orderedCompletionSpectrum hlam data hcard) lam data.energy orientation
      hKcompact hKne hneutral hU hKU hregular hpos
  apply fiveNodeCompletion_momentNormalEventuallyOriented_of_jointTube
    hlam hblock hnonzero data hcard orientation horientation hneutral
    hk0 hL
  · intro p hp
    exact hregular p (htubeU hp)
  · exact htubeSelected
  · exact htubeAll
  · exact data.eventually_externalBox_mem_cluster_cthickening
      hlam hblock hnonzero hcard hdelta

end

end ProofProject
