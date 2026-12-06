module

public import ProofProject.SixNodeCompletionClusterMovingRootRegularity
public import ProofProject.SixNodeCompletionConvergenceClosure

@[expose] public section


/-!
# Recovering labelled six-node roots from orbit convergence

If the signed even orbit already converges, then its squared weights converge.
The normalized completion retraction differs from those weights by at most
twice the discarded completion mass, which tends to zero.  At the resulting
six-node completion limit, regularity and the exact recovered-quadratic
factorization force every admissible labelled lower and upper root sequence
to have a unique cluster point.  Compactness of the two fixed root intervals
then gives convergence.

This bridge is useful in the neutral-free branch: an orbit-convergence result
there automatically supplies the stronger root-budget conclusion expected by
the common neutral/nonneutral completion closure.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Convergence of the signed even orbit implies convergence of its ordered
normalized completion weights. -/
theorem orderedCompletionRetraction_tendsto_of_evenOrbit_tendsto
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : completion.completion.card = m)
    {u : ι → ℝ}
    (heven : Tendsto (fun n ↦ y (2 * n)) atTop (nhds u)) :
    Tendsto (orderedCompletionRetraction hlam completion hcard) atTop
      (nhds (fun j ↦ spectralWeight u
        (orderedSpectralIndexEquiv lam hlam completion.completion hcard j))) := by
  let W : ℕ → ι → ℝ := fun n ↦ spectralWeight (y (2 * n))
  have hprob : ∀ n, W n ∈ stdSimplex ℝ ι := by
    intro n
    exact ⟨fun i ↦ sq_nonneg _, by
      simpa [W, spectralWeight] using
        isThreeStepSpectralBlock_source_unit (hblock (2 * n))⟩
  have hW : Tendsto W atTop (nhds (spectralWeight u)) := by
    simpa [W, Function.comp_def] using
      continuous_spectralWeight.continuousAt.tendsto.comp heven
  have hout : Tendsto
      (fun n ↦ weightOutsideMass completion.completion (W n))
      atTop (nhds 0) := by
    simpa [W] using completion.even_outside_summable.tendsto_atTop_zero
  have hhalf : ∀ᶠ n in atTop,
      weightOutsideMass completion.completion (W n) ≤ 1 / 2 :=
    (hout.eventually (eventually_lt_nhds
      (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
  have hscaled : Tendsto
      (fun n ↦ 2 * weightOutsideMass completion.completion (W n))
      atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hout : Tendsto
      (fun n ↦ 2 * weightOutsideMass completion.completion (W n))
      atTop (nhds (2 * 0)))
  have hdist : Tendsto
      (fun n ↦ dist
        (faceRetraction completion.completion (W n)) (W n))
      atTop (nhds 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ dist_nonneg) ?_
      hscaled
    filter_upwards [hhalf] with n hn
    exact faceRetraction_dist_le_twice_outsideMass
      (hprob n).1 (hprob n).2 (by simpa [weightOutsideMass] using hn)
  have hret : Tendsto
      (fun n ↦ faceRetraction completion.completion (W n))
      atTop (nhds (spectralWeight u)) := by
    apply hW.congr_dist
    simpa [dist_comm] using hdist
  apply tendsto_pi_nhds.2
  intro j
  have hj := tendsto_pi_nhds.1 hret
    (orderedSpectralIndexEquiv lam hlam completion.completion hcard j)
  simpa [orderedCompletionRetraction, W] using hj

/-- If the signed even orbit converges, every admissible shifted six-node
factor sequence has convergent labelled current roots.  None of the six
budget hypotheses is needed in this branch. -/
theorem sixNodeCompletionRootConvergenceFromBudgets_of_evenOrbit_tendsto
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {u : ι → ℝ}
    (heven : Tendsto (fun n ↦ y (2 * n)) atTop (nhds u)) :
    SixNodeCompletionRootConvergenceFromBudgets hlam completion hcard := by
  intro N rho sigma rhoReturn sigmaReturn factorData
    _hrootRho _hrootSigma _hnormalRho _hnormalSigma
    _hweightedRho _hweightedSigma
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam completion hcard
  let r : ℕ → Fin 6 → ℝ :=
    orderedCompletionRetraction hlam completion hcard
  let wStar : Fin 6 → ℝ := fun j ↦ spectralWeight u
    (orderedSpectralIndexEquiv lam hlam completion.completion hcard j)
  have hr : Tendsto r atTop (nhds wStar) := by
    simpa [r, wStar] using
      orderedCompletionRetraction_tendsto_of_evenOrbit_tendsto
        hlam hblock completion hcard heven
  obtain ⟨d⟩ := sixNodeCompletion_cluster_fixedPairRegularData
    hlam hblock hnonzero completion hcard hr.mapClusterPt
  have hrTail : Tendsto (fun n ↦ r (N + n)) atTop (nhds wStar) := by
    have h := hr.comp (tendsto_add_atTop_nat N)
    simpa [Function.comp_def, Nat.add_comm] using h
  have hrhoCluster : ∀ {t : ℝ}, MapClusterPt t atTop rho →
      t = d.lowerRoot := by
    intro t ht
    obtain ⟨phi, hphi, htSub⟩ := ht.tendsto_subseq
    have hwSub : Tendsto (fun n ↦ r (N + phi n)) atTop (nhds wStar) := by
      simpa [Function.comp_def] using hrTail.comp hphi.tendsto_atTop
    have hpairSub : Tendsto
        (fun n ↦ (r (N + phi n), rho (phi n))) atTop
        (nhds (wStar, t)) := by
      simpa [Function.comp_def] using hwSub.prodMk_nhds htSub
    have hpair : MapClusterPt (wStar, t) atTop
        (fun n ↦ (r (N + n), rho n)) := by
      exact hpairSub.mapClusterPt.of_comp hphi.tendsto_atTop
    exact factorData.lowerRoot_eq_clusterFixedPairData hpair d
  have hsigmaCluster : ∀ {t : ℝ}, MapClusterPt t atTop sigma →
      t = d.upperRoot := by
    intro t ht
    obtain ⟨phi, hphi, htSub⟩ := ht.tendsto_subseq
    have hwSub : Tendsto (fun n ↦ r (N + phi n)) atTop (nhds wStar) := by
      simpa [Function.comp_def] using hrTail.comp hphi.tendsto_atTop
    have hpairSub : Tendsto
        (fun n ↦ (r (N + phi n), sigma (phi n))) atTop
        (nhds (wStar, t)) := by
      simpa [Function.comp_def] using hwSub.prodMk_nhds htSub
    have hpair : MapClusterPt (wStar, t) atTop
        (fun n ↦ (r (N + n), sigma n)) := by
      exact hpairSub.mapClusterPt.of_comp hphi.tendsto_atTop
    exact factorData.upperRoot_eq_clusterFixedPairData hpair d
  obtain ⟨rhoStar, _hrhoMem, hrho⟩ :=
    tendsto_of_compact_range_of_subsingleton_mapClusterPts
      (K := Icc (mu 1) (mu 2)) isCompact_Icc
      (fun n ↦ ⟨(factorData.root0 n).2.1.1.le,
        (factorData.root0 n).2.1.2.le⟩)
      (fun hx hz ↦ (hrhoCluster hx).trans (hrhoCluster hz).symm)
  obtain ⟨sigmaStar, _hsigmaMem, hsigma⟩ :=
    tendsto_of_compact_range_of_subsingleton_mapClusterPts
      (K := Icc (mu 3) (mu 4)) isCompact_Icc
      (fun n ↦ ⟨(factorData.root0 n).2.2.1.le,
        (factorData.root0 n).2.2.2.le⟩)
      (fun hx hz ↦ (hsigmaCluster hx).trans (hsigmaCluster hz).symm)
  exact ⟨rhoStar, sigmaStar, hrho, hsigma⟩

end

end ProofProject
