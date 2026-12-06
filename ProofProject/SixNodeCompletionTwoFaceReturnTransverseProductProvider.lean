module

public import ProofProject.SixNodeQuadraticGcdTwoFaceReturnCompletionProvider
public import ProofProject.SixNodeLinearGcdTransverseProducts
public import ProofProject.SixNodeCompletionExceptionalTailEnergy

@[expose] public section


/-!
# Completion-wide two-face assembly

This module isolates the final completion wrapper from the local
quadratic-gcd construction. the hypothesis is the product
package for the concrete paired core selected at each two-face cluster.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set

variable {iota : Type*} [Fintype iota] [DecidableEq iota]

/-- The residual part of the completion-wide two-face provider.
When the limiting cubics are unequal, the gcd trichotomy constructs the
provider below without any further input. Thus only the tied/self-dual
two-face stratum has to be supplied by the endpoint calculation. -/
def SixNodeCompletionSelfDualTwoFaceReturnTransverseProductProvider
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) : Prop :=
  ∀ (base : Fin 6 → ℝ),
    ∀ hw : MapClusterPt base atTop
      (orderedCompletionRetraction hlam completion hcard),
    ∀ cluster : SixNodeCompletionClusterFixedPairData
      (orderedCompletionSpectrum hlam completion hcard) base
      (threeStepLimitPolynomial completion.cEven)
      (threeStepLimitPolynomial completion.cOdd) completion.energy,
    (∃ gamma beta : Fin 6,
      gamma ≠ beta ∧ base gamma = 0 ∧ base beta = 0) →
    threeStepLimitPolynomial completion.cEven =
      threeStepLimitPolynomial completion.cOdd →
      Nonempty (SixNodeNeutralClusterTwoFaceReturnTransverseProductInput
        hlam completion hcard cluster)

/-- Once transverse product identities is available for every concrete core at a completion
two-face cluster, the quadratic normal-crossing theorem closes the whole
completion-wide provider. -/
theorem sixNodeCompletionTwoFaceReturnTransverseProductProvider_of_products
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (htransverseProduct : ∀ (base : Fin 6 → ℝ),
      ∀ _hw : MapClusterPt base atTop
        (orderedCompletionRetraction hlam completion hcard),
      ∀ cluster : SixNodeCompletionClusterFixedPairData
        (orderedCompletionSpectrum hlam completion hcard) base
        (threeStepLimitPolynomial completion.cEven)
        (threeStepLimitPolynomial completion.cOdd) completion.energy,
      ∀ endpoints : SixNodeCompletionTwoFaceEndpointData
        (orderedCompletionSpectrum hlam completion hcard) base,
      ∀ d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
        (orderedCompletionSpectrum hlam completion hcard) base
          endpoints.gamma endpoints.beta endpoints.pivot,
        Nonempty (SixNodeSignedEndpointReturnedNormalTransverseProductData
          (orderedCompletionSpectrum hlam completion hcard) base
            endpoints.gamma endpoints.beta endpoints.pivot
              cluster.lowerRoot cluster.upperRoot d)) :
    SixNodeCompletionTwoFaceReturnTransverseProductProvider
      hlam completion hcard := by
  intro base hw cluster htwo
  let mu := orderedCompletionSpectrum hlam completion hcard
  have hmono := orderedCompletionSpectrum_strictMono
    hlam completion hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  obtain ⟨endpoints⟩ := cluster.nonempty_twoFaceEndpointData hord htwo
  refine ⟨{
    gamma := endpoints.gamma
    beta := endpoints.beta
    pivot := endpoints.pivot
    gamma_ne_beta := endpoints.gamma_ne_beta
    gamma_ne_pivot := endpoints.gamma_ne_pivot
    beta_ne_pivot := endpoints.beta_ne_pivot
    order := endpoints.order
    base_gamma := endpoints.base_gamma
    base_beta := endpoints.base_beta
    base_retained := endpoints.base_retained
    quadratic := ?_
    transverseProduct := htransverseProduct base hw cluster endpoints }⟩
  intro G A B hG hA hB hPA hQB hcoprime
  exact
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_quadraticGcd
      hord endpoints.gamma_lower endpoints.beta_upper
        endpoints.gamma_ne_beta endpoints.gamma_ne_pivot
          endpoints.beta_ne_pivot endpoints.order endpoints.base_gamma
            endpoints.base_beta endpoints.base_retained cluster.weight_sum
              cluster.det_ne (by
                rw [cluster.energy_eq]
                exact completion.energy_pos.ne')
                cluster.next_det_ne cluster.next_energy_pos.ne'
                  cluster.fixedSheet hG hA hB hPA hQB hcoprime

/-- If the two limiting cubics differ, the coprime/linear/quadratic gcd
trichotomy supplies transverse product identities for every concrete paired core. This is the
actual hypothesis used by the two-face construction; neutrality is only one
way of obtaining it. -/
theorem sixNodeCompletionTwoFaceReturnTransverseProductProvider_of_limitCubics_ne
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hlimitNe : threeStepLimitPolynomial completion.cEven ≠
      threeStepLimitPolynomial completion.cOdd) :
    SixNodeCompletionTwoFaceReturnTransverseProductProvider
      hlam completion hcard := by
  apply sixNodeCompletionTwoFaceReturnTransverseProductProvider_of_products
    hlam completion hcard
  intro base _hw cluster endpoints d
  let mu := orderedCompletionSpectrum hlam completion hcard
  have hmono := orderedCompletionSpectrum_strictMono
    hlam completion hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  have henergy : threeStepWeightEnergy mu base ≠ 0 := by
    rw [cluster.energy_eq]
    exact completion.energy_pos.ne'
  have hne : sixNodeCanonicalCubic mu base ≠
      sixNodeCanonicalCubic mu (threeStepWeightMap mu base) := by
    rw [cluster.cubic_eq, cluster.next_cubic_eq]
    exact hlimitNe
  have hgammaIncidence :=
    (cluster.zero_iff endpoints.gamma).1 endpoints.base_gamma
  have hbetaIncidence :=
    (cluster.zero_iff endpoints.beta).1 endpoints.base_beta
  have hlower : cluster.lowerRoot = mu endpoints.gamma := by
    rcases hgammaIncidence with hgammaLower | hgammaUpper
    · exact hgammaLower.symm
    · exfalso
      rcases endpoints.gamma_lower with hgamma | hgamma
      · rw [hgamma] at hgammaUpper
        linarith [cluster.upperRoot_mem.1, hord.2.1,
          hord.2.2.1]
      · rw [hgamma] at hgammaUpper
        linarith [cluster.upperRoot_mem.1, hord.2.2.1]
  have hupper : cluster.upperRoot = mu endpoints.beta := by
    rcases hbetaIncidence with hbetaLower | hbetaUpper
    · exfalso
      rcases endpoints.beta_upper with hbeta | hbeta
      · rw [hbeta] at hbetaLower
        linarith [cluster.lowerRoot_mem.2, hord.2.2.1]
      · rw [hbeta] at hbetaLower
        linarith [cluster.lowerRoot_mem.2, hord.2.2.1,
          hord.2.2.2.1]
    · exact hbetaUpper.symm
  have hproducts :=
    nonempty_sixNodeSignedEndpointReturnedNormalTransverseProductData_of_ne
      hord endpoints.gamma_lower endpoints.beta_upper
        endpoints.gamma_ne_beta endpoints.gamma_ne_pivot
          endpoints.beta_ne_pivot endpoints.order endpoints.base_gamma
            endpoints.base_beta endpoints.base_retained cluster.weight_sum
              cluster.det_ne henergy cluster.next_det_ne
                cluster.next_energy_pos.ne' cluster.fixedSheet hne d
  simpa only [hlower, hupper] using hproducts

/-- Assemble the full completion provider from exactly its self-dual
residual.  The unequal branch is the unconditional gcd construction. -/
theorem sixNodeCompletionTwoFaceReturnTransverseProductProvider_of_selfDualResidual
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hselfDual : SixNodeCompletionSelfDualTwoFaceReturnTransverseProductProvider
      hlam completion hcard) :
    SixNodeCompletionTwoFaceReturnTransverseProductProvider
      hlam completion hcard := by
  intro base hw cluster htwo
  by_cases hself : threeStepLimitPolynomial completion.cEven =
      threeStepLimitPolynomial completion.cOdd
  · exact hselfDual base hw cluster htwo hself
  · exact
      (sixNodeCompletionTwoFaceReturnTransverseProductProvider_of_limitCubics_ne
        hlam completion hcard hself) base hw cluster htwo

/-- At a completion with a neutral mode, self-duality is excluded.  Hence
the preceding unequal-limit constructor closes the completion-wide
two-face provider. -/
theorem sixNodeCompletionTwoFaceReturnTransverseProductProvider_of_neutral
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hneutral : (threeStepCompletionNeutralIndices completion).Nonempty) :
    SixNodeCompletionTwoFaceReturnTransverseProductProvider
      hlam completion hcard := by
  apply sixNodeCompletionTwoFaceReturnTransverseProductProvider_of_limitCubics_ne
    hlam completion hcard
  exact threeStepCompletion_limitCubics_ne_of_neutralIndices_nonempty
    completion hneutral

end

end ProofProject
