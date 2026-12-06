module

public import ProofProject.SixNodeCompletionTwoFaceReturnTransverseProductProvider
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnPositiveProducts

@[expose] public section


/-!
# Tied two-face transverse product identities from the two colon derivatives

The endpoint-regular coefficients are already strictly positive on
the closed root rectangle. Consequently, for a fixed core the full
product package is equivalent to positivity of the two signed-amplitude
derivatives. This module gives that last scalar reduction and threads it
through the completion tied/self-dual provider.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set

/-- Once the two colon derivatives are positive, divide the already-positive
endpoint-regular coefficients by them. The resulting positive units
give the exact product identities expected by the forward barrier. -/
theorem
    nonempty_sixNodeSignedEndpointReturnedNormalTransverseProductData_of_transverseDerivatives_pos
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {rho sigma : ℝ}
    (hord : SixNodeStrictOrder lam)
    (hbase : ∀ i, 0 ≤ base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : 0 < threeStepWeightEnergy lam base)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      0 < threeStepWeightEnergy lam (threeStepWeightMap lam base))
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hrho : rho ∈ Icc (lam 1) (lam 2))
    (hsigma : sigma ∈ Icc (lam 3) (lam 4))
    (d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot)
    (hlower : 0 < fderiv ℝ d.lowerColonAmp 0 (0, 1))
    (hupper : 0 < fderiv ℝ d.upperColonAmp 0 (0, 1)) :
    Nonempty (SixNodeSignedEndpointReturnedNormalTransverseProductData
      lam base gamma beta pivot rho sigma d) := by
  let lowerCoefficient :=
    sixNodeLowerReturnedNormalRegularizedTransverseCoefficient
      lam (sixNodeCanonicalCubic lam base)
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
        (threeStepWeightEnergy lam base) rho sigma
  let upperCoefficient :=
    sixNodeUpperReturnedNormalRegularizedTransverseCoefficient
      lam (sixNodeCanonicalCubic lam base)
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
        (threeStepWeightEnergy lam base) rho sigma
  have hcoeff :=
    sixNodeCanonicalBoundaryFixedSheet_returnedNormalRegularizedTransverseCoefficients_pos
      hord hbase hdet henergy hdetNext henergyNext hfixed hrho hsigma
  refine ⟨{
    lowerUnit := lowerCoefficient /
      fderiv ℝ d.lowerColonAmp 0 (0, 1)
    upperUnit := upperCoefficient /
      fderiv ℝ d.upperColonAmp 0 (0, 1)
    lowerUnit_pos := div_pos (by simpa only [lowerCoefficient] using hcoeff.1)
      hlower
    upperUnit_pos := div_pos (by simpa only [upperCoefficient] using hcoeff.2)
      hupper
    lower_product := ?_
    upper_product := ?_ }⟩
  · dsimp only [lowerCoefficient]
    exact div_mul_cancel₀ _ (ne_of_gt hlower)
  · dsimp only [upperCoefficient]
    exact div_mul_cancel₀ _ (ne_of_gt hupper)

variable {iota : Type*} [Fintype iota] [DecidableEq iota]

/-- The exact remaining sign input on the tied two-face stratum.
It is intentionally quantified over the concrete paired core chosen
downstream: no compatibility between independently chosen square/colon
representatives is hidden in the wrapper. -/
def SixNodeCompletionSelfDualTwoFaceColonDerivativePosProvider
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
    ∀ endpoints : SixNodeCompletionTwoFaceEndpointData
      (orderedCompletionSpectrum hlam completion hcard) base,
    ∀ d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      (orderedCompletionSpectrum hlam completion hcard) base
        endpoints.gamma endpoints.beta endpoints.pivot,
    threeStepLimitPolynomial completion.cEven =
        threeStepLimitPolynomial completion.cOdd →
    0 < fderiv ℝ d.lowerColonAmp 0 (0, 1) ∧
      0 < fderiv ℝ d.upperColonAmp 0 (0, 1)

/-- Positive colon derivatives for every concrete paired core close exactly
the completion tied/self-dual provider. -/
theorem sixNodeCompletionSelfDualTwoFaceReturnTransverseProductProvider_of_colonDerivativePos
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hcolon : SixNodeCompletionSelfDualTwoFaceColonDerivativePosProvider
      hlam completion hcard) :
    SixNodeCompletionSelfDualTwoFaceReturnTransverseProductProvider
      hlam completion hcard := by
  intro base hw cluster htwo hself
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
    transverseProduct := ?_ }⟩
  · intro G A B hG hA hB hPA hQB hcoprime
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
  · intro d
    have hderiv := hcolon base hw cluster endpoints d hself
    have henergyPos : 0 < threeStepWeightEnergy mu base := by
      rw [cluster.energy_eq]
      exact completion.energy_pos
    exact
      nonempty_sixNodeSignedEndpointReturnedNormalTransverseProductData_of_transverseDerivatives_pos
        hord cluster.weight_nonneg cluster.det_ne henergyPos
          cluster.next_det_ne cluster.next_energy_pos cluster.fixedSheet
            cluster.lowerRoot_mem cluster.upperRoot_mem d hderiv.1 hderiv.2

end

end ProofProject
