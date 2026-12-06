module

public import ProofProject.SixNodeOneFaceCoefficientLocalUniformity
public import ProofProject.SixNodeUpperFaceCoefficientLocalUniformBounds
public import ProofProject.SixNodeFaceCoefficientCompactUniformity
public import ProofProject.SixNodeCompletionClusterMovingRootRegularity
public import ProofProject.SixNodeNeutralExcludesSelfDualCollision

@[expose] public section


/-!
# Uniform upper raw bounds on a completion orbit

The positive-edge and corner estimates cover the entire limiting upper
edge. The finite cover is taken over cluster weights, not over a presumed
limit of the orbit.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 8000000

namespace SixNodePseudoOrbitFactorSequenceData

theorem exists_upperFaceCoefficient_localUniform_at_fixedUpperEdge
    {lam base : Fin 6 → ℝ} {P Q : ℝ[X]} {H : ℝ}
    {w : ℕ → Fin 6 → ℝ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData lam w rho sigma rhoReturn sigmaReturn)
    (hord : SixNodeStrictOrder lam)
    (cluster : SixNodeCompletionClusterFixedPairData lam base P Q H)
    (hH : 0 < H) (hself : P ≠ Q) (hs : cluster.upperRoot = lam 4) :
    ∃ U : Set (Fin 6 → ℝ), IsOpen U ∧ base ∈ U ∧
      ∃ c M F K : ℝ, 0 < c ∧ 0 ≤ M ∧ 0 ≤ F ∧ 0 ≤ K ∧
        ∀ n, w n ∈ U → data.faceCoefficientRawBoundAt true c M F K n := by
  have henergy : threeStepWeightEnergy lam base ≠ 0 := by
    rw [cluster.energy_eq]
    exact hH.ne'
  have hself' : sixNodeCanonicalCubic lam base ≠
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base) := by
    rw [cluster.cubic_eq, cluster.next_cubic_eq]
    exact hself
  have hbase4 : base 4 = 0 := (cluster.zero_iff 4).2 (Or.inr hs.symm)
  have closeCorner (gamma : Fin 6) (hg : gamma = 1 ∨ gamma = 2)
      (hr : cluster.lowerRoot = lam gamma) :
      ∃ U : Set (Fin 6 → ℝ), IsOpen U ∧ base ∈ U ∧
        ∃ c M F K : ℝ, 0 < c ∧ 0 ≤ M ∧ 0 ≤ F ∧ 0 ≤ K ∧
          ∀ n, w n ∈ U → data.faceCoefficientRawBoundAt true c M F K n := by
    have hg4 : gamma ≠ (4 : Fin 6) := by rcases hg with rfl | rfl <;> decide
    have hg0 : gamma ≠ (0 : Fin 6) := by rcases hg with rfl | rfl <;> decide
    have hbaseGamma : base gamma = 0 := (cluster.zero_iff gamma).2 (Or.inl hr.symm)
    have hretained : ∀ i, i ≠ gamma → i ≠ 4 → 0 < base i := by
      intro i hi hi4
      apply lt_of_le_of_ne (cluster.weight_nonneg i)
      intro hz
      rcases (cluster.zero_iff i).1 hz.symm with hroot | hroot
      · exact hi (hord.injective (hroot.trans hr))
      · exact hi4 (hord.injective (hroot.trans hs))
    simpa only [faceCoefficientRawBoundAt, ↓reduceIte] using
      data.exists_upperFaceCoefficient_twoFace_localUniform_neighborhood
        (pivot := 0) hord hg rfl hg4 hg0 (by decide) hbaseGamma hbase4 hretained
        cluster.weight_sum cluster.det_ne henergy cluster.next_det_ne
        cluster.next_energy_pos.ne' cluster.fixedSheet hself'
  by_cases hr1 : cluster.lowerRoot = lam 1
  · exact closeCorner 1 (Or.inl rfl) hr1
  by_cases hr2 : cluster.lowerRoot = lam 2
  · exact closeCorner 2 (Or.inr rfl) hr2
  have hrlo : lam 1 < cluster.lowerRoot :=
    lt_of_le_of_ne cluster.lowerRoot_mem.1 (Ne.symm hr1)
  have hrhi : cluster.lowerRoot < lam 2 :=
    lt_of_le_of_ne cluster.lowerRoot_mem.2 hr2
  have hnode : ∀ i, lam i ≠ cluster.lowerRoot := by
    have hm : StrictMono lam := sixNodeStrictOrder_strictMono_phaseColumns hord
    intro i
    by_cases hi : i ≤ 1
    · exact ne_of_lt ((hm.monotone hi).trans_lt hrlo)
    · have hi2 : 2 ≤ i := by omega
      exact ne_of_gt (hrhi.trans_le (hm.monotone hi2))
  have hretained : ∀ i, i ≠ 4 → 0 < base i := by
    intro i hi
    apply lt_of_le_of_ne (cluster.weight_nonneg i)
    intro hz
    rcases (cluster.zero_iff i).1 hz.symm with hroot | hroot
    · exact hnode i hroot
    · exact hi (hord.injective (hroot.trans hs))
  exact data.exists_oneFaceCoefficient_localUniform_neighborhood true
    (alpha := 4) (pivot := 0) hord (by decide) rfl hbase4 hretained
      cluster.weight_sum cluster.det_ne henergy cluster.next_det_ne
      cluster.next_energy_pos.ne' cluster.fixedSheet cluster.recovered_eq
      cluster.lowerRoot_mem cluster.upperRoot_mem hs hself'

theorem exists_completion_upperFaceCoefficient_uniform_raw_bounds
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    {external : iota} (hneutral : ThreeStepCompletionNeutralIndex completion external)
    (hsigma : Tendsto sigma atTop (nhds (orderedCompletionSpectrum hlam completion hcard 4))) :
    ∃ c M F K : ℝ, 0 < c ∧ 0 ≤ M ∧ 0 ≤ F ∧ 0 ≤ K ∧
      ∀ᶠ n in atTop, data.faceCoefficientRawBoundAt true c M F K n := by
  apply data.exists_faceCoefficient_uniform_raw_bounds_of_local_at_clusters true
  intro base hbase
  have hshift : Tendsto (fun n : ℕ ↦ N + n) atTop atTop := by
    simpa [Nat.add_comm] using tendsto_add_atTop_nat N
  obtain ⟨cluster⟩ := sixNodeCompletion_cluster_fixedPairRegularData
    hlam hblock hnonzero completion hcard (hbase.of_comp hshift)
  have hpair : MapClusterPt
      (base, orderedCompletionSpectrum hlam completion hcard 4) atTop
      (fun n ↦ (orderedCompletionRetraction hlam completion hcard (N + n), sigma n)) := by
    obtain ⟨phi, hphi, ht⟩ := hbase.tendsto_subseq
    exact (ht.prodMk_nhds (hsigma.comp hphi.tendsto_atTop)).mapClusterPt.of_comp
      hphi.tendsto_atTop
  have hs := data.upperRoot_eq_clusterFixedPairData hpair cluster
  have hm := orderedCompletionSpectrum_strictMono hlam completion hcard
  have hord : SixNodeStrictOrder (orderedCompletionSpectrum hlam completion hcard) :=
    ⟨hm (by decide), hm (by decide), hm (by decide), hm (by decide), hm (by decide)⟩
  exact data.exists_upperFaceCoefficient_localUniform_at_fixedUpperEdge hord cluster
    completion.energy_pos (threeStepCompletion_limitCubics_ne_of_neutral completion hneutral)
    hs.symm

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
