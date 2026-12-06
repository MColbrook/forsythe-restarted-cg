module

public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnRawSubsequenceSampling
public import ProofProject.SixNodeQuadraticGcdTransverseProducts

@[expose] public section


/-!
# Compactness of subsequential limits on the forward half-line
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped Topology

/-- A raw signed-endpoint germ carrying the fixed multiplier used by the
neutral-free geometric argument. -/
structure SixNodeSignedEndpointRawFixedForwardGermData
    (lam base : Fin 6 → ℝ) (m : ℝ) : Type where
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
      m * sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot p ≤
        sixNodeSignedEndpointLowerRawReturnedNormal
          lam base gamma beta pivot p
  upper_forward : ∀ᶠ p in nhds 0,
    0 ≤ sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot p →
      m * sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot p ≤
        sixNodeSignedEndpointUpperRawReturnedNormal
          lam base gamma beta pivot p

namespace SixNodePseudoOrbitFactorSequenceData

/-- Fixed-multiplier raw endpoint germs sample along any index map whose
weights converge to their two-face centre. -/
theorem eventually_fixedForward_along_of_rawSignedEndpointGerms
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    {phi : ℕ → ℕ}
    (hw : Tendsto (fun n ↦ w (phi n)) atTop (nhds base))
    {m : ℝ}
    (hlower : ∀ᶠ p in nhds 0,
      0 ≤ sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot p →
        m * sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot p ≤
          sixNodeSignedEndpointLowerRawReturnedNormal
            lam base gamma beta pivot p)
    (hupper : ∀ᶠ p in nhds 0,
      0 ≤ sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot p →
        m * sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot p ≤
          sixNodeSignedEndpointUpperRawReturnedNormal
            lam base gamma beta pivot p) :
    (∀ᶠ n in atTop, 0 ≤ data.lowerIncomingNormal (phi n) →
        m * data.lowerIncomingNormal (phi n) ≤
          data.lowerReturnedNormal (phi n)) ∧
      ∀ᶠ n in atTop, 0 ≤ data.upperIncomingNormal (phi n) →
        m * data.upperIncomingNormal (phi n) ≤
          data.upperReturnedNormal (phi n) := by
  have hlowerSource :=
    tendsto_sixNodeSignedEndpointLowerRawSourceOfWeight_zero
      hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
        (fun n ↦ hwSum (phi n)) hw
  have hupperSource :=
    tendsto_sixNodeSignedEndpointUpperRawSourceOfWeight_zero
      hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
        (fun n ↦ hwSum (phi n)) hw
  have hlowerTail := hlowerSource.eventually hlower
  have hupperTail := hupperSource.eventually hupper
  constructor
  · filter_upwards [hlowerTail] with n hn
    have hprimary :=
      data.sixNodeSignedEndpointLowerRawPrimaryNormal_sourceOfWeight_eq
        hord hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hwNonneg
          (phi n)
    have hreturned :
        sixNodeSignedEndpointLowerRawReturnedNormal
            lam base gamma beta pivot
              (sixNodeSignedEndpointLowerRawSourceOfWeight
                base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
                  hbaseSum (w (phi n)) (hwSum (phi n))) =
          data.lowerReturnedNormal (phi n) := by
      rw [sixNodeSignedEndpointLowerRawReturnedNormal_sourceOfWeight_eq
        hbaseGamma hbaseBeta hgb hgp hbp hbaseSum (hwSum (phi n))
          (hwNonneg (phi n) gamma) (hwNonneg (phi n) beta)]
      exact data.actualWeightMovingLowerRootNormalReturn_eq_returned
        hord (phi n)
    rw [hprimary, hreturned] at hn
    exact hn
  · filter_upwards [hupperTail] with n hn
    have hprimary :=
      data.sixNodeSignedEndpointUpperRawPrimaryNormal_sourceOfWeight_eq
        hord hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hwNonneg
          (phi n)
    have hreturned :
        sixNodeSignedEndpointUpperRawReturnedNormal
            lam base gamma beta pivot
              (sixNodeSignedEndpointUpperRawSourceOfWeight
                base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
                  hbaseSum (w (phi n)) (hwSum (phi n))) =
          data.upperReturnedNormal (phi n) := by
      rw [sixNodeSignedEndpointUpperRawReturnedNormal_sourceOfWeight_eq
        hbaseGamma hbaseBeta hgb hgp hbp hbaseSum (hwSum (phi n))
          (hwNonneg (phi n) gamma) (hwNonneg (phi n) beta)]
      exact data.actualWeightMovingUpperRootNormalReturn_eq_returned
        hord (phi n)
    rw [hprimary, hreturned] at hn
    exact hn

end SixNodePseudoOrbitFactorSequenceData

/-- The exact subsequence-local fixed-multiplier statement at one cluster. -/
structure SixNodeClusterSubsequenceFixedForwardData
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (base : Fin 6 → ℝ) (m : ℝ) : Prop where
  forward : ∀ (phi : ℕ → ℕ), StrictMono phi →
    Tendsto (fun n ↦ w (phi n)) atTop (nhds base) →
      (∀ᶠ n in atTop, 0 ≤ data.lowerIncomingNormal (phi n) →
          m * data.lowerIncomingNormal (phi n) ≤
            data.lowerReturnedNormal (phi n)) ∧
        ∀ᶠ n in atTop, 0 ≤ data.upperIncomingNormal (phi n) →
          m * data.upperIncomingNormal (phi n) ≤
            data.upperReturnedNormal (phi n)

namespace SixNodeClusterSubsequenceFixedForwardData

/-- Direct sampling of a raw fixed-multiplier germ. -/
theorem nonempty_of_rawSignedEndpointGerm
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    {m : ℝ}
    (germ : SixNodeSignedEndpointRawFixedForwardGermData lam base m) :
    Nonempty (SixNodeClusterSubsequenceFixedForwardData data base m) := by
  refine ⟨⟨?_⟩⟩
  intro phi _hphi hw
  exact data.eventually_fixedForward_along_of_rawSignedEndpointGerms
    hord germ.base_gamma germ.base_beta germ.gamma_ne_beta
      germ.gamma_ne_pivot germ.beta_ne_pivot germ.base_sum
        hwSum hwNonneg hw germ.lower_forward germ.upper_forward

/-- The completed quadratic-gcd theorem supplies the exact
subsequence-local fixed expansion, with no separate premise. -/
theorem nonempty_of_regularQuadraticGcdTwoFace
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {G A B : Polynomial ℝ}
    (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    (d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext : (finiteMomentGram 3 lam
      (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext : threeStepWeightEnergy lam
      (threeStepWeightMap lam base) ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hG : G.IsMonicOfDegree 2) (hA : A.IsMonicOfDegree 1)
    (hB : B.IsMonicOfDegree 1)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B)
    {m : ℝ} (hm : m < 1) :
    Nonempty (SixNodeClusterSubsequenceFixedForwardData data base m) := by
  obtain ⟨hlower, hupper⟩ :=
    d.eventually_forward_of_regularQuadraticGcdTwoFace
      hord hgamma hbeta hgb hgp hbp horder hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hdetNext henergyNext hsum hfixed
          hG hA hB hPA hQB hcoprime hm
  let germ : SixNodeSignedEndpointRawFixedForwardGermData lam base m := {
    gamma := gamma
    beta := beta
    pivot := pivot
    base_gamma := hbaseGamma
    base_beta := hbaseBeta
    gamma_ne_beta := hgb
    gamma_ne_pivot := hgp
    beta_ne_pivot := hbp
    base_sum := hsum
    lower_forward := hlower
    upper_forward := hupper }
  exact nonempty_of_rawSignedEndpointGerm hord data hwSum hwNonneg germ

end SixNodeClusterSubsequenceFixedForwardData

namespace SixNodePseudoOrbitFactorSequenceData

/-- Compactness upgrades fixed-multiplier control at every sequential
cluster to both eventual inequalities on the original sequence. -/
theorem eventually_fixedForward_of_clusterwise_subsequence
    {lam : Fin 6 → ℝ}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    {m : ℝ}
    (hcluster : ∀ base : Fin 6 → ℝ,
      MapClusterPt base atTop w →
        Nonempty (SixNodeClusterSubsequenceFixedForwardData data base m)) :
    (∀ᶠ n in atTop, 0 ≤ data.lowerIncomingNormal n →
        m * data.lowerIncomingNormal n ≤ data.lowerReturnedNormal n) ∧
      ∀ᶠ n in atTop, 0 ≤ data.upperIncomingNormal n →
        m * data.upperIncomingNormal n ≤ data.upperReturnedNormal n := by
  have hwSimplex (n : ℕ) : w n ∈ stdSimplex ℝ (Fin 6) :=
    ⟨hwNonneg n, hwSum n⟩
  constructor
  · by_contra hnot
    have hfrequent : ∃ᶠ n in atTop,
        ¬ (0 ≤ data.lowerIncomingNormal n →
          m * data.lowerIncomingNormal n ≤ data.lowerReturnedNormal n) :=
      not_eventually.mp hnot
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
          m * data.upperIncomingNormal n ≤ data.upperReturnedNormal n) :=
      not_eventually.mp hnot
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

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
