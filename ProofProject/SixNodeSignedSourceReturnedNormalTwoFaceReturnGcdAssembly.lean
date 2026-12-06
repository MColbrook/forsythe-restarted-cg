module

public import ProofProject.SixNodeCubicGcdTrichotomy
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnRankTwoRegularSquare
public import ProofProject.SixNodeNeutralExcludesSelfDualCollision
public import ProofProject.SixNodeCompletionClusterFixedPairRegularity

@[expose] public section


/-!
# GCD-case assembly for the six-node core

For two unequal limiting monic cubics, the coprime and linear-gcd strata
already have complete paired core data. This module gives the exact
case split, leaving only the quadratic-gcd core constructor as an input.

The completion theorem obtains inequality of the two cubics from a
neutral completion index. Thus the fully self-dual cubic-gcd stratum is not
an additional analytic case.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- The complete algebraic case split for paired core data. Only the
quadratic-gcd branch remains parameterized. -/
theorem
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_ne_and_quadraticGcdCase
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hne : sixNodeCanonicalCubic lam base ≠
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
    (hquadratic : ∀ (G A B : Polynomial ℝ),
      Polynomial.IsMonicOfDegree G 2 →
      Polynomial.IsMonicOfDegree A 1 →
      Polynomial.IsMonicOfDegree B 1 →
      sixNodeCanonicalCubic lam base = G * A →
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B →
      IsCoprime A B →
      Nonempty (SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
        lam base gamma beta pivot)) :
    Nonempty (SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot) := by
  rcases monicCubic_coprime_or_linearGcd_or_quadraticGcd
      (sixNodeCanonicalCubic_isMonicOfDegree lam base)
      (sixNodeCanonicalCubic_isMonicOfDegree lam
        (threeStepWeightMap lam base)) hne with
    hcoprime | hlinear | hquadraticGcd
  · exact
      nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_coprime
        hlam hgb hgp hbp horder hbaseGamma hbaseBeta hbaseRetained hsum
          hdet henergy hdetNext henergyNext hfixed hcoprime
  · obtain ⟨G, A, B, hG, hA, hB, hPA, hQB, hcoprime⟩ := hlinear
    exact
      nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_linear_gcd
        hlam hgb hgp hbp horder hbaseGamma hbaseBeta hbaseRetained hsum
          hdet henergy hdetNext henergyNext hfixed hG hA hB hPA hQB
            hcoprime
  · obtain ⟨G, A, B, hG, hA, hB, hPA, hQB, hcoprime⟩ := hquadraticGcd
    exact hquadratic G A B hG hA hB hPA hQB hcoprime

/-- At a six-node completion cluster with a neutral index, it suffices to treat
the case of a proper quadratic gcd. The cluster
package supplies all fixed-pair regularity hypotheses, while neutrality
rules out equality of the two limiting cubics. -/
theorem
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_neutralCluster_and_quadraticGcdCase
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hneutral : (threeStepCompletionNeutralIndices completion).Nonempty)
    {base : Fin 6 → ℝ}
    (d : SixNodeCompletionClusterFixedPairData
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
          gamma beta pivot)) :
    Nonempty (SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      (orderedCompletionSpectrum hlam completion hcard) base
        gamma beta pivot) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam completion hcard).injective
  have henergy : threeStepWeightEnergy mu base ≠ 0 := by
    rw [d.energy_eq]
    exact completion.energy_pos.ne'
  have hne : sixNodeCanonicalCubic mu base ≠
      sixNodeCanonicalCubic mu (threeStepWeightMap mu base) := by
    rw [d.cubic_eq, d.next_cubic_eq]
    exact threeStepCompletion_limitCubics_ne_of_neutralIndices_nonempty
      completion hneutral
  exact
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_ne_and_quadraticGcdCase
      hmu hgb hgp hbp horder hbaseGamma hbaseBeta hbaseRetained
        d.weight_sum d.det_ne henergy d.next_det_ne d.next_energy_pos.ne'
          d.fixedSheet hne hquadratic

end

end ProofProject
