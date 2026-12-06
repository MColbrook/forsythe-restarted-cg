module

public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnNeutralClusterGerm

@[expose] public section


/-!
# Neutral completion forward laws from clusterwise data

The only compactness input exposed here is local data at each completion cluster. The theorem transports shifted cluster points back to
the unshifted ordered retraction, obtains the canonical fixed-pair package,
and invokes the raw-germ compactness contradiction.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped Topology

namespace SixNodePseudoOrbitFactorSequenceData

/-- Clusterwise two-face constructors and products
give both eventual core-forward laws on every shifted neutral completion
factor sequence. -/
theorem eventually_forward_of_neutralCompletion_clusterwise_twoFaceReturn_transverseProduct
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hneutral : (threeStepCompletionNeutralIndices completion).Nonempty)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction
        hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hinput : ∀ (base : Fin 6 → ℝ),
      ∀ hw : MapClusterPt base atTop
        (orderedCompletionRetraction hlam completion hcard),
      ∀ cluster : SixNodeCompletionClusterFixedPairData
        (orderedCompletionSpectrum hlam completion hcard) base
        (threeStepLimitPolynomial completion.cEven)
        (threeStepLimitPolynomial completion.cOdd) completion.energy,
      Nonempty (SixNodeNeutralClusterTwoFaceReturnTransverseProductInput
        hlam completion hcard cluster)) :
    (∀ᶠ n in atTop, 0 ≤ factorData.lowerIncomingNormal n →
        0 ≤ factorData.lowerReturnedNormal n) ∧
      ∀ᶠ n in atTop, 0 ≤ factorData.upperIncomingNormal n →
        0 ≤ factorData.upperReturnedNormal n := by
  let mu : Fin 6 → ℝ :=
    orderedCompletionSpectrum hlam completion hcard
  let w : ℕ → Fin 6 → ℝ := fun n ↦
    orderedCompletionRetraction hlam completion hcard (N + n)
  have hmono := orderedCompletionSpectrum_strictMono
    hlam completion hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  have hwSimplex (n : ℕ) : w n ∈ stdSimplex ℝ (Fin 6) := by
    exact orderedCompletionRetraction_mem_stdSimplex_of_nonzero
      hlam hnonzero completion hcard (by omega) (N + n)
  have hclusterGerm : ∀ base : Fin 6 → ℝ,
      MapClusterPt base atTop w →
        Nonempty (SixNodeSignedEndpointRawForwardGermData mu base) := by
    intro base hwTail
    have hwOriginal : MapClusterPt base atTop
        (orderedCompletionRetraction hlam completion hcard) := by
      have hshift : Tendsto (fun n : ℕ ↦ N + n) atTop atTop := by
        simpa [Nat.add_comm] using tendsto_add_atTop_nat N
      exact hwTail.of_comp (by simpa only [w, Function.comp_def] using hshift)
    obtain ⟨cluster⟩ := sixNodeCompletion_cluster_fixedPairRegularData
      hlam hblock hnonzero completion hcard hwOriginal
    obtain ⟨input⟩ := hinput base hwOriginal cluster
    exact
      nonempty_sixNodeSignedEndpointRawForwardGermData_of_neutralCluster_twoFaceReturn_transverseProduct
        hlam completion hcard hneutral cluster input
  exact factorData.eventually_forward_of_clusterwise_rawSignedEndpointGerms
    hord (fun n ↦ (hwSimplex n).2) (fun n ↦ (hwSimplex n).1)
      hclusterGerm

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
