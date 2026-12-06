module

public import ProofProject.SixNodeCompletionUpperFaceCoefficientUniformRaw
public import ProofProject.SixNodeFactorSequenceReflection
public import ProofProject.SixNodeClusterReflection
public import ProofProject.SixNodeFaceCoefficientRawToIntrinsic

@[expose] public section


/-!
# The lower provider by exact spectral reflection

The reflection acts on the actual moment-defined map, all four canonical
phases, and the regular fixed-pair data. Consequently the completed upper
edge/corner estimate transfers without an assumed reflected local bound.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

namespace SixNodePseudoOrbitFactorSequenceData

theorem exists_lowerFaceCoefficient_localUniform_at_fixedLowerEdge
    {lam base : Fin 6 → ℝ} {P Q : ℝ[X]} {H : ℝ}
    {w : ℕ → Fin 6 → ℝ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData lam w rho sigma rhoReturn sigmaReturn)
    (hord : SixNodeStrictOrder lam)
    (cluster : SixNodeCompletionClusterFixedPairData lam base P Q H)
    (hH : 0 < H) (hself : P ≠ Q) (hr : cluster.lowerRoot = lam 1) :
    ∃ U : Set (Fin 6 → ℝ), IsOpen U ∧ base ∈ U ∧
      ∃ c M F K : ℝ, 0 < c ∧ 0 ≤ M ∧ 0 ≤ F ∧ 0 ≤ K ∧
        ∀ n, w n ∈ U → data.faceCoefficientRawBoundAt false c M F K n := by
  have hs : (cluster.reflect hord.injective hH).upperRoot = sixNodeReflectSpectrum lam 4 := by
    change -cluster.lowerRoot = -lam 1
    rw [hr]
  obtain ⟨V, hV, hbase, c, M, F, K, hc, hM, hF, hK, hb⟩ :=
    (data.reflect hord.injective).exists_upperFaceCoefficient_localUniform_at_fixedUpperEdge
      hord.reflect (cluster.reflect hord.injective hH) hH
      (polynomial_neg_comp_neg_X_ne hself) hs
  have hcont : Continuous sixNodeReverseWeight := by
    unfold sixNodeReverseWeight
    fun_prop
  refine ⟨sixNodeReverseWeight ⁻¹' V, hV.preimage hcont, hbase,
    c, M, F, K, hc, hM, hF, hK, ?_⟩
  intro n hn
  exact (data.faceCoefficientRawBoundAt_reflected_upper_iff_lower hord.injective c M F K n).1 (hb n hn)

theorem exists_completion_lowerFaceCoefficient_uniform_raw_bounds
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
    (hrho : Tendsto rho atTop (nhds (orderedCompletionSpectrum hlam completion hcard 1))) :
    ∃ c M F K : ℝ, 0 < c ∧ 0 ≤ M ∧ 0 ≤ F ∧ 0 ≤ K ∧
      ∀ᶠ n in atTop, data.faceCoefficientRawBoundAt false c M F K n := by
  apply data.exists_faceCoefficient_uniform_raw_bounds_of_local_at_clusters false
  intro base hbase
  have hshift : Tendsto (fun n : ℕ ↦ N + n) atTop atTop := by
    simpa [Nat.add_comm] using tendsto_add_atTop_nat N
  obtain ⟨cluster⟩ := sixNodeCompletion_cluster_fixedPairRegularData
    hlam hblock hnonzero completion hcard (hbase.of_comp hshift)
  have hpair : MapClusterPt
      (base, orderedCompletionSpectrum hlam completion hcard 1) atTop
      (fun n ↦ (orderedCompletionRetraction hlam completion hcard (N + n), rho n)) := by
    obtain ⟨phi, hphi, ht⟩ := hbase.tendsto_subseq
    exact (ht.prodMk_nhds (hrho.comp hphi.tendsto_atTop)).mapClusterPt.of_comp
      hphi.tendsto_atTop
  have hr := data.lowerRoot_eq_clusterFixedPairData hpair cluster
  have hm := orderedCompletionSpectrum_strictMono hlam completion hcard
  have hord : SixNodeStrictOrder (orderedCompletionSpectrum hlam completion hcard) :=
    ⟨hm (by decide), hm (by decide), hm (by decide), hm (by decide), hm (by decide)⟩
  exact data.exists_lowerFaceCoefficient_localUniform_at_fixedLowerEdge hord cluster
    completion.energy_pos (threeStepCompletion_limitCubics_ne_of_neutral completion hneutral)
    hr.symm

end SixNodePseudoOrbitFactorSequenceData

theorem sixNodeCompletion_lowerFaceCoefficientIntrinsicProvider
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) :
    SixNodeCompletionLowerFaceCoefficientIntrinsicProvider hlam completion hcard := by
  intro N rho sigma rhoReturn sigmaReturn data external hneutral _hright _hside hrho
  obtain ⟨c, M, F, K, hc, hM, hF, hK, hraw⟩ :=
    data.exists_completion_lowerFaceCoefficient_uniform_raw_bounds
      hlam hblock hnonzero completion hcard hneutral hrho
  exact data.lowerFaceCoefficientIntrinsicData_of_uniform_raw_bounds
    hlam completion hcard hc hM hF hK hraw

end

end ProofProject
