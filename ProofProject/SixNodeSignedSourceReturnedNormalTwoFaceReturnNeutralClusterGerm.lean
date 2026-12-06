module

public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnClusterCompactness

@[expose] public section


/-!
# Packaging the neutral-cluster result as a raw germ

This is the one-line adapter between the gcd assembly and the compactness
consumer. It retains the concrete quadratic-gcd constructor and
product package without adding any premise to either result.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set

/-- The exact two-face input needed to produce a raw forward germ at one
neutral cardinality-six completion cluster. -/
structure SixNodeNeutralClusterTwoFaceReturnTransverseProductInput
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {base : Fin 6 → ℝ}
    (cluster : SixNodeCompletionClusterFixedPairData
      (orderedCompletionSpectrum hlam completion hcard) base
      (threeStepLimitPolynomial completion.cEven)
      (threeStepLimitPolynomial completion.cOdd) completion.energy) : Type where
  gamma : Fin 6
  beta : Fin 6
  pivot : Fin 6
  gamma_ne_beta : gamma ≠ beta
  gamma_ne_pivot : gamma ≠ pivot
  beta_ne_pivot : beta ≠ pivot
  order :
    orderedCompletionSpectrum hlam completion hcard gamma <
      orderedCompletionSpectrum hlam completion hcard beta
  base_gamma : base gamma = 0
  base_beta : base beta = 0
  base_retained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i
  quadratic : ∀ (G A B : Polynomial ℝ),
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
        gamma beta pivot)
  transverseProduct : ∀ d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      (orderedCompletionSpectrum hlam completion hcard) base
        gamma beta pivot,
    Nonempty (SixNodeSignedEndpointReturnedNormalTransverseProductData
      (orderedCompletionSpectrum hlam completion hcard) base
        gamma beta pivot cluster.lowerRoot cluster.upperRoot d)

/-- The neutral gcd/assembly, specialized to multiplier zero, is
exactly a clusterwise raw forward germ. -/
theorem nonempty_sixNodeSignedEndpointRawForwardGermData_of_neutralCluster_twoFaceReturn_transverseProduct
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hneutral : (threeStepCompletionNeutralIndices completion).Nonempty)
    {base : Fin 6 → ℝ}
    (cluster : SixNodeCompletionClusterFixedPairData
      (orderedCompletionSpectrum hlam completion hcard) base
      (threeStepLimitPolynomial completion.cEven)
      (threeStepLimitPolynomial completion.cOdd) completion.energy)
    (input : SixNodeNeutralClusterTwoFaceReturnTransverseProductInput
      hlam completion hcard cluster) :
    Nonempty (SixNodeSignedEndpointRawForwardGermData
      (orderedCompletionSpectrum hlam completion hcard) base) := by
  obtain ⟨hlower, hupper⟩ :=
    eventually_sixNodeSignedEndpointRawReturnedNormals_forward_of_neutralCluster_quadraticGcdCase_and_transverseProducts
      hlam completion hcard hneutral cluster input.gamma_ne_beta
        input.gamma_ne_pivot input.beta_ne_pivot input.order
          input.base_gamma input.base_beta input.base_retained
            input.quadratic input.transverseProduct (m := 0) (by norm_num)
  refine ⟨{
    gamma := input.gamma
    beta := input.beta
    pivot := input.pivot
    base_gamma := input.base_gamma
    base_beta := input.base_beta
    gamma_ne_beta := input.gamma_ne_beta
    gamma_ne_pivot := input.gamma_ne_pivot
    beta_ne_pivot := input.beta_ne_pivot
    base_sum := cluster.weight_sum
    lower_forward := ?_
    upper_forward := ?_ }⟩
  · filter_upwards [hlower] with p hp
    intro hprimary
    simpa using hp hprimary
  · filter_upwards [hupper] with p hp
    intro hprimary
    simpa using hp hprimary

end

end ProofProject
