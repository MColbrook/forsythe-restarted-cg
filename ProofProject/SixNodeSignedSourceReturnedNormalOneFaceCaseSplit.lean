module

public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnNeutralCompletionForward
public import ProofProject.SixNodeNeutralCocycleLobes

@[expose] public section


/-!
# One-face/two-face compactness split for six-node core forward control

The raw construction is centred at a two-face corner. A
neutral completion cluster, however, is presently known only to have at
least one zero coordinate. This file separates those two facts cleanly.

At a cluster with two distinct zero coordinates the existing raw
germ is used unchanged. At a cluster with a unique zero, the
input is the subsequence-local forward statement from the one-loss
calculation. Compactness then produces
the two unconditional tail forward laws.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped Topology

/-- The minimal sequence local statement at one completion cluster.

The conclusion applies along subsequences converging to the displayed
cluster point. -/
structure SixNodeClusterSubsequenceForwardData
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (base : Fin 6 → ℝ) : Prop where
  forward : ∀ (phi : ℕ → ℕ), StrictMono phi →
    Tendsto (fun n ↦ w (phi n)) atTop (nhds base) →
      (∀ᶠ n in atTop, 0 ≤ data.lowerIncomingNormal (phi n) →
          0 ≤ data.lowerReturnedNormal (phi n)) ∧
        ∀ᶠ n in atTop, 0 ≤ data.upperIncomingNormal (phi n) →
          0 ≤ data.upperReturnedNormal (phi n)

namespace SixNodeClusterSubsequenceForwardData

/-- A raw two-face signed-endpoint germ supplies the generic
subsequence-local interface. -/
theorem nonempty_of_rawSignedEndpointGerm
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    (germ : SixNodeSignedEndpointRawForwardGermData lam base) :
    Nonempty (SixNodeClusterSubsequenceForwardData data base) := by
  refine ⟨⟨?_⟩⟩
  intro phi _hphi hw
  exact data.eventually_forward_along_of_rawSignedEndpointGerms
    hord germ.base_gamma germ.base_beta germ.gamma_ne_beta
      germ.gamma_ne_pivot germ.beta_ne_pivot germ.base_sum
        hwSum hwNonneg hw germ.lower_forward germ.upper_forward

end SixNodeClusterSubsequenceForwardData

namespace SixNodePseudoOrbitFactorSequenceData

/-- Compactness upgrades a subsequence-local forward statement at every
cluster point to both eventual forward laws on the original sequence. -/
theorem eventually_forward_of_clusterwise_subsequenceForward
    {lam : Fin 6 → ℝ}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    (hcluster : ∀ base : Fin 6 → ℝ,
      MapClusterPt base atTop w →
        Nonempty (SixNodeClusterSubsequenceForwardData data base)) :
    (∀ᶠ n in atTop, 0 ≤ data.lowerIncomingNormal n →
        0 ≤ data.lowerReturnedNormal n) ∧
      ∀ᶠ n in atTop, 0 ≤ data.upperIncomingNormal n →
        0 ≤ data.upperReturnedNormal n := by
  have hwSimplex (n : ℕ) : w n ∈ stdSimplex ℝ (Fin 6) :=
    ⟨hwNonneg n, hwSum n⟩
  constructor
  · by_contra hnot
    have hfrequent : ∃ᶠ n in atTop,
        ¬ (0 ≤ data.lowerIncomingNormal n →
          0 ≤ data.lowerReturnedNormal n) := not_eventually.mp hnot
    obtain ⟨phi, hphi, hphiBad⟩ :=
      extraction_of_frequently_atTop hfrequent
    have hmem : ∀ᶠ n in atTop,
        (w ∘ phi) n ∈ stdSimplex ℝ (Fin 6) :=
      Eventually.of_forall fun n ↦ hwSimplex (phi n)
    obtain ⟨base, _hbase, hbaseCluster⟩ :=
      (isCompact_stdSimplex ℝ (Fin 6)).exists_mapClusterPt_of_frequently
        hmem.frequently
    obtain ⟨psi, hpsi, hbase⟩ := hbaseCluster.tendsto_subseq
    let theta : ℕ → ℕ := phi ∘ psi
    have htheta : StrictMono theta := hphi.comp hpsi
    have hbaseTheta : Tendsto (fun n ↦ w (theta n)) atTop
        (nhds base) := by
      simpa only [theta, Function.comp_def, Function.comp_assoc] using hbase
    have hbaseOriginal : MapClusterPt base atTop w :=
      hbaseTheta.mapClusterPt.of_comp htheta.tendsto_atTop
    obtain ⟨localData⟩ := hcluster base hbaseOriginal
    have hgood := (localData.forward theta htheta hbaseTheta).1
    obtain ⟨n, hn⟩ := hgood.exists
    exact hphiBad (psi n) (by
      simpa only [theta, Function.comp_apply] using hn)
  · by_contra hnot
    have hfrequent : ∃ᶠ n in atTop,
        ¬ (0 ≤ data.upperIncomingNormal n →
          0 ≤ data.upperReturnedNormal n) := not_eventually.mp hnot
    obtain ⟨phi, hphi, hphiBad⟩ :=
      extraction_of_frequently_atTop hfrequent
    have hmem : ∀ᶠ n in atTop,
        (w ∘ phi) n ∈ stdSimplex ℝ (Fin 6) :=
      Eventually.of_forall fun n ↦ hwSimplex (phi n)
    obtain ⟨base, _hbase, hbaseCluster⟩ :=
      (isCompact_stdSimplex ℝ (Fin 6)).exists_mapClusterPt_of_frequently
        hmem.frequently
    obtain ⟨psi, hpsi, hbase⟩ := hbaseCluster.tendsto_subseq
    let theta : ℕ → ℕ := phi ∘ psi
    have htheta : StrictMono theta := hphi.comp hpsi
    have hbaseTheta : Tendsto (fun n ↦ w (theta n)) atTop
        (nhds base) := by
      simpa only [theta, Function.comp_def, Function.comp_assoc] using hbase
    have hbaseOriginal : MapClusterPt base atTop w :=
      hbaseTheta.mapClusterPt.of_comp htheta.tendsto_atTop
    obtain ⟨localData⟩ := hcluster base hbaseOriginal
    have hgood := (localData.forward theta htheta hbaseTheta).2
    obtain ⟨n, hn⟩ := hgood.exists
    exact hphiBad (psi n) (by
      simpa only [theta, Function.comp_apply] using hn)

/-- Neutral completion forward control with the exact one-face/two-face
split exposed. The first constructor is requested only when the cluster
has a unique zero coordinate. The existing constructor is
requested only when two distinct zero coordinates exist. -/
theorem eventually_forward_of_neutralCompletion_oneFace_twoFace_split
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
    (hone : ∀ (base : Fin 6 → ℝ),
      ∀ hw : MapClusterPt base atTop
        (orderedCompletionRetraction hlam completion hcard),
      ∀ cluster : SixNodeCompletionClusterFixedPairData
        (orderedCompletionSpectrum hlam completion hcard) base
        (threeStepLimitPolynomial completion.cEven)
        (threeStepLimitPolynomial completion.cOdd) completion.energy,
      (∃! alpha : Fin 6, base alpha = 0) →
        Nonempty (SixNodeClusterSubsequenceForwardData factorData base))
    (htwo : ∀ (base : Fin 6 → ℝ),
      ∀ hw : MapClusterPt base atTop
        (orderedCompletionRetraction hlam completion hcard),
      ∀ cluster : SixNodeCompletionClusterFixedPairData
        (orderedCompletionSpectrum hlam completion hcard) base
        (threeStepLimitPolynomial completion.cEven)
        (threeStepLimitPolynomial completion.cOdd) completion.energy,
      (∃ gamma beta : Fin 6,
        gamma ≠ beta ∧ base gamma = 0 ∧ base beta = 0) →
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
  have hwSimplex (n : ℕ) : w n ∈ stdSimplex ℝ (Fin 6) :=
    orderedCompletionRetraction_mem_stdSimplex_of_nonzero
      hlam hnonzero completion hcard (by omega) (N + n)
  have hclusterLocal : ∀ base : Fin 6 → ℝ,
      MapClusterPt base atTop w →
        Nonempty (SixNodeClusterSubsequenceForwardData factorData base) := by
    intro base hwTail
    have hwOriginal : MapClusterPt base atTop
        (orderedCompletionRetraction hlam completion hcard) := by
      have hshift : Tendsto (fun n : ℕ ↦ N + n) atTop atTop := by
        simpa [Nat.add_comm] using tendsto_add_atTop_nat N
      exact hwTail.of_comp (by
        simpa only [w, Function.comp_def] using hshift)
    obtain ⟨cluster⟩ := sixNodeCompletion_cluster_fixedPairRegularData
      hlam hblock hnonzero completion hcard hwOriginal
    obtain ⟨external, hexternal⟩ := hneutral
    have hneutralExternal : ThreeStepCompletionNeutralIndex
        completion external :=
      (mem_threeStepCompletionNeutralIndices_iff completion external).1
        hexternal
    have halternatives := sixNode_neutral_cluster_lobe_alternatives
      hlam hblock hnonzero completion hcard hneutralExternal hwOriginal
    have hsomeZero : ∃ alpha : Fin 6, base alpha = 0 := by
      rcases halternatives with hleft | hmiddle | hright
      · rcases hleft.2 with h2 | h4
        · exact ⟨2, h2⟩
        · exact ⟨4, h4⟩
      · rcases hmiddle.2 with h1 | h4
        · exact ⟨1, h1⟩
        · exact ⟨4, h4⟩
      · rcases hright.2 with h1 | h3
        · exact ⟨1, h1⟩
        · exact ⟨3, h3⟩
    by_cases htwoZero : ∃ gamma beta : Fin 6,
        gamma ≠ beta ∧ base gamma = 0 ∧ base beta = 0
    · obtain ⟨input⟩ := htwo base hwOriginal cluster htwoZero
      obtain ⟨germ⟩ :=
        nonempty_sixNodeSignedEndpointRawForwardGermData_of_neutralCluster_twoFaceReturn_transverseProduct
          hlam completion hcard ⟨external, hexternal⟩ cluster input
      exact SixNodeClusterSubsequenceForwardData.nonempty_of_rawSignedEndpointGerm
        hord factorData (fun n ↦ (hwSimplex n).2)
          (fun n ↦ (hwSimplex n).1) germ
    · obtain ⟨alpha, halpha⟩ := hsomeZero
      have hunique : ∃! i : Fin 6, base i = 0 := by
        refine ⟨alpha, halpha, ?_⟩
        intro i hi
        by_contra hne
        exact htwoZero ⟨alpha, i, Ne.symm hne, halpha, hi⟩
      exact hone base hwOriginal cluster hunique
  exact factorData.eventually_forward_of_clusterwise_subsequenceForward
    (fun n ↦ (hwSimplex n).2) (fun n ↦ (hwSimplex n).1)
      hclusterLocal

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
