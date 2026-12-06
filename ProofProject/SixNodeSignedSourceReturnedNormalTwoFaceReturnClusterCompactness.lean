module

public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnRawSubsequenceSampling

@[expose] public section


/-!
# From clusterwise raw germs to a global completion-tail forward law

This is the compactness/subsequence contradiction needed to use pointwise
germs without choosing a chart continuously over the whole tail.
Every violation subsequence has a convergent weight subsubsequence. A raw
germ at that cluster centre samples along the same indices and contradicts
the selected violations.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped Topology

/-- Exact local raw germ data at one two-face cluster centre. -/
structure SixNodeSignedEndpointRawForwardGermData
    (lam base : Fin 6 → ℝ) : Type where
  gamma : Fin 6
  beta : Fin 6
  pivot : Fin 6
  base_gamma : base gamma = 0
  base_beta : base beta = 0
  gamma_ne_beta : gamma ≠ beta
  gamma_ne_pivot : gamma ≠ pivot
  beta_ne_pivot : beta ≠ pivot
  base_sum : ∑ i : Fin 6, base i = 1
  lower_forward : ∀ᶠ p in nhds 0,
    0 ≤ sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot p →
      0 ≤ sixNodeSignedEndpointLowerRawReturnedNormal
        lam base gamma beta pivot p
  upper_forward : ∀ᶠ p in nhds 0,
    0 ≤ sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot p →
      0 ≤ sixNodeSignedEndpointUpperRawReturnedNormal
        lam base gamma beta pivot p

/-- A predicate which holds eventually on every convergent subsequence of a
simplex-valued sequence holds eventually on the original sequence. -/
private theorem eventually_of_eventually_on_convergent_simplex_subsequences
    {z : ℕ → Fin 6 → ℝ} {P : ℕ → Prop}
    (hz : ∀ n, z n ∈ stdSimplex ℝ (Fin 6))
    (hlocal : ∀ (phi : ℕ → ℕ) (a : Fin 6 → ℝ),
      StrictMono phi →
      Tendsto (fun n ↦ z (phi n)) atTop (nhds a) →
      ∀ᶠ n in atTop, P (phi n)) :
    ∀ᶠ n in atTop, P n := by
  by_contra hnot
  have hfrequent : ∃ᶠ n in atTop, ¬ P n := not_eventually.mp hnot
  obtain ⟨phi, hphi, hphiBad⟩ :=
    extraction_of_frequently_atTop hfrequent
  have hmem : ∀ᶠ n in atTop,
      (z ∘ phi) n ∈ stdSimplex ℝ (Fin 6) :=
    Eventually.of_forall fun n ↦ hz (phi n)
  obtain ⟨a, _ha, haCluster⟩ :=
    (isCompact_stdSimplex ℝ (Fin 6)).exists_mapClusterPt_of_frequently
      hmem.frequently
  obtain ⟨psi, hpsi, ha⟩ := haCluster.tendsto_subseq
  let theta : ℕ → ℕ := phi ∘ psi
  have htheta : StrictMono theta := hphi.comp hpsi
  have haTheta : Tendsto (fun n ↦ z (theta n)) atTop (nhds a) := by
    simpa only [theta, Function.comp_def, Function.comp_assoc] using ha
  have hgood := hlocal theta a htheta haTheta
  obtain ⟨n, hn⟩ := hgood.exists
  exact hphiBad (psi n) (by simpa only [theta, Function.comp_apply] using hn)

namespace SixNodePseudoOrbitFactorSequenceData

/-- Clusterwise raw signed-endpoint germs imply both unconditional eventual
forward laws for the original pseudo-orbit factor sequence.  No global
choice or uniform radius for the germs is required. -/
theorem eventually_forward_of_clusterwise_rawSignedEndpointGerms
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    (hcluster : ∀ base : Fin 6 → ℝ,
      MapClusterPt base atTop w →
        Nonempty (SixNodeSignedEndpointRawForwardGermData lam base)) :
    (∀ᶠ n in atTop, 0 ≤ data.lowerIncomingNormal n →
        0 ≤ data.lowerReturnedNormal n) ∧
      ∀ᶠ n in atTop, 0 ≤ data.upperIncomingNormal n →
        0 ≤ data.upperReturnedNormal n := by
  have hwSimplex (n : ℕ) : w n ∈ stdSimplex ℝ (Fin 6) :=
    ⟨hwNonneg n, hwSum n⟩
  constructor
  · apply eventually_of_eventually_on_convergent_simplex_subsequences
      hwSimplex
    intro phi base hphi hwPhi
    have hbaseCluster : MapClusterPt base atTop w := by
      have hmap : MapClusterPt base atTop (fun n ↦ w (phi n)) :=
        hwPhi.mapClusterPt
      exact hmap.of_comp hphi.tendsto_atTop
    obtain ⟨germ⟩ := hcluster base hbaseCluster
    exact
      (data.eventually_forward_along_of_rawSignedEndpointGerms
        hord germ.base_gamma germ.base_beta germ.gamma_ne_beta
          germ.gamma_ne_pivot germ.beta_ne_pivot germ.base_sum
            hwSum hwNonneg hwPhi germ.lower_forward
              germ.upper_forward).1
  · apply eventually_of_eventually_on_convergent_simplex_subsequences
      hwSimplex
    intro phi base hphi hwPhi
    have hbaseCluster : MapClusterPt base atTop w := by
      have hmap : MapClusterPt base atTop (fun n ↦ w (phi n)) :=
        hwPhi.mapClusterPt
      exact hmap.of_comp hphi.tendsto_atTop
    obtain ⟨germ⟩ := hcluster base hbaseCluster
    exact
      (data.eventually_forward_along_of_rawSignedEndpointGerms
        hord germ.base_gamma germ.base_beta germ.gamma_ne_beta
          germ.gamma_ne_pivot germ.beta_ne_pivot germ.base_sum
            hwSum hwNonneg hwPhi germ.lower_forward
              germ.upper_forward).2

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
