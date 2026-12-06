module

public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnGcdAssembly
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnPositiveProducts

@[expose] public section


/-!
# Neutral-cluster assembly of the six-node returned-normal forward laws

This module joins the gcd-case constructor to the product
form of the transverse product identities. It stops at the two local raw-coordinate
forward inequalities; sampling those inequalities along a completion tail
is a separate sequence-level operation.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set

/-- The two recovery-unit product identities required by the
fixed-forward consumer for one concrete paired core. -/
structure SixNodeSignedEndpointReturnedNormalTransverseProductData
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (rho sigma : ℝ)
    (d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot) where
  lowerUnit : ℝ
  upperUnit : ℝ
  lowerUnit_pos : 0 < lowerUnit
  upperUnit_pos : 0 < upperUnit
  lower_product :
    lowerUnit * fderiv ℝ d.lowerColonAmp 0 (0, 1) =
      sixNodeLowerReturnedNormalRegularizedTransverseCoefficient
        lam (sixNodeCanonicalCubic lam base)
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
          (threeStepWeightEnergy lam base) rho sigma
  upper_product :
    upperUnit * fderiv ℝ d.upperColonAmp 0 (0, 1) =
      sixNodeUpperReturnedNormalRegularizedTransverseCoefficient
        lam (sixNodeCanonicalCubic lam base)
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
          (threeStepWeightEnergy lam base) rho sigma

/-- At a neutral completion cluster, the gcd trichotomy and the
products imply both local fixed-multiplier forward inequalities.

The only input is a constructor for the proper quadratic-gcd branch.
The input is kept separately and is quantified over the concrete core
chosen by that constructor. -/
theorem
    eventually_sixNodeSignedEndpointRawReturnedNormals_forward_of_neutralCluster_quadraticGcdCase_and_transverseProducts
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hneutral : (threeStepCompletionNeutralIndices completion).Nonempty)
    {base : Fin 6 → ℝ}
    (cluster : SixNodeCompletionClusterFixedPairData
      (orderedCompletionSpectrum hlam completion hcard) base
      (threeStepLimitPolynomial completion.cEven)
      (threeStepLimitPolynomial completion.cOdd) completion.energy)
    {gamma beta pivot : Fin 6}
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder :
      orderedCompletionSpectrum hlam completion hcard gamma <
        orderedCompletionSpectrum hlam completion hcard beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hquadratic : ∀ (G A B : Polynomial ℝ),
      Polynomial.IsMonicOfDegree G 2 →
      Polynomial.IsMonicOfDegree A 1 →
      Polynomial.IsMonicOfDegree B 1 →
      sixNodeCanonicalCubic
          (orderedCompletionSpectrum hlam completion hcard) base = G * A →
      sixNodeCanonicalCubic
          (orderedCompletionSpectrum hlam completion hcard)
          (threeStepWeightMap
            (orderedCompletionSpectrum hlam completion hcard) base) = G * B →
      IsCoprime A B →
      Nonempty (SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
        (orderedCompletionSpectrum hlam completion hcard) base
          gamma beta pivot))
    (htransverseProduct : ∀ d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
        (orderedCompletionSpectrum hlam completion hcard) base
          gamma beta pivot,
      Nonempty (SixNodeSignedEndpointReturnedNormalTransverseProductData
        (orderedCompletionSpectrum hlam completion hcard) base
          gamma beta pivot cluster.lowerRoot cluster.upperRoot d))
    {m : ℝ} (hm : m < 1) :
    ( ∀ᶠ p in nhds 0,
        0 ≤ sixNodeSignedEndpointLowerRawPrimaryNormal
            (orderedCompletionSpectrum hlam completion hcard) base
              gamma beta pivot p →
          m * sixNodeSignedEndpointLowerRawPrimaryNormal
              (orderedCompletionSpectrum hlam completion hcard) base
                gamma beta pivot p ≤
            sixNodeSignedEndpointLowerRawReturnedNormal
              (orderedCompletionSpectrum hlam completion hcard) base
                gamma beta pivot p) ∧
      ∀ᶠ p in nhds 0,
        0 ≤ sixNodeSignedEndpointUpperRawPrimaryNormal
            (orderedCompletionSpectrum hlam completion hcard) base
              gamma beta pivot p →
          m * sixNodeSignedEndpointUpperRawPrimaryNormal
              (orderedCompletionSpectrum hlam completion hcard) base
                gamma beta pivot p ≤
            sixNodeSignedEndpointUpperRawReturnedNormal
              (orderedCompletionSpectrum hlam completion hcard) base
                gamma beta pivot p := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam completion hcard).injective
  have hord : SixNodeStrictOrder mu := by
    have hmono := orderedCompletionSpectrum_strictMono
      hlam completion hcard
    exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  obtain ⟨core⟩ :=
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_neutralCluster_and_quadraticGcdCase
      hlam completion hcard hneutral cluster hgb hgp hbp horder
        hbaseGamma hbaseBeta hbaseRetained hquadratic
  obtain ⟨products⟩ := htransverseProduct core
  have henergy : 0 < threeStepWeightEnergy mu base := by
    rw [cluster.energy_eq]
    exact completion.energy_pos
  exact core.eventually_forward_of_transverseProduct_products
    hord cluster.weight_nonneg cluster.det_ne henergy cluster.next_det_ne
        cluster.next_energy_pos cluster.fixedSheet hgb hbaseGamma hbaseBeta
          cluster.lowerRoot_mem cluster.upperRoot_mem products.lowerUnit_pos
            products.upperUnit_pos products.lower_product
              products.upper_product hm

end

end ProofProject
