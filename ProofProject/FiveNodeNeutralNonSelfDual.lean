module

public import ProofProject.FiveNodeCurrentNormalSubmersion
public import ProofProject.FiveNodeCompletionClusterRegularity

@[expose] public section


/-!
# A neutral completion mode excludes the self-dual five-node stratum

The five-node transverse argument is needed only when the completion has a
signed-neutral external mode.  Its limiting multiplier equation has negative
product, so the two limiting monic cubics cannot coincide.  At every positive
completion cluster point this gives exactly the non-self-duality hypothesis
needed by the current-normal submersion theorem.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A signed-neutral external mode has limiting cubic product `-H`; hence the
two limiting cubics cannot be equal because `H > 0`. -/
theorem threeStepLimitPolynomials_ne_of_completionNeutralIndex
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y) {external : ι}
    (hneutral : ThreeStepCompletionNeutralIndex data external) :
    threeStepLimitPolynomial data.cEven ≠
      threeStepLimitPolynomial data.cOdd := by
  intro heq
  have heval :
      threeStepLimitEval data.cEven (lam external) =
        threeStepLimitEval data.cOdd (lam external) := by
    rw [← threeStepLimitPolynomial_eval,
      ← threeStepLimitPolynomial_eval, heq]
  dsimp only [ThreeStepCompletionNeutralIndex] at hneutral
  rw [← heval] at hneutral
  nlinarith [sq_nonneg (threeStepLimitEval data.cEven (lam external)),
    data.energy_pos]

/-- Nonemptiness of the finite neutral set is the convenient orbit-level
form of the preceding result. -/
theorem threeStepLimitPolynomials_ne_of_completionNeutralIndices_nonempty
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y)
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty) :
    threeStepLimitPolynomial data.cEven ≠
      threeStepLimitPolynomial data.cOdd := by
  obtain ⟨external, hexternal⟩ := hneutral
  exact threeStepLimitPolynomials_ne_of_completionNeutralIndex data
    ((mem_threeStepCompletionNeutralIndices_iff data external).mp hexternal)

/-- At a positive five-node completion cluster point, a neutral external mode
rules out equality of the current and returned canonical cubics. -/
theorem fiveNodeCompletion_positiveCluster_canonicalCubics_ne_of_neutral
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty)
    {w : Fin 5 → ℝ}
    (hwCluster : MapClusterPt w atTop
      (orderedCompletionRetraction hlam data hcard))
    (hwpos : ∀ i, 0 < w i) :
    threeStepWeightPolynomial
        (orderedCompletionSpectrum hlam data hcard) w ≠
      threeStepWeightPolynomial
        (orderedCompletionSpectrum hlam data hcard)
        (threeStepWeightMap
          (orderedCompletionSpectrum hlam data hcard) w) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let P := threeStepLimitPolynomial data.cEven
  let Q := threeStepLimitPolynomial data.cOdd
  let raw := threeStepUnnormalizedNextWeight mu w
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  obtain ⟨_hw, _hdetP, hPcanonical, _henergy, _hdetRaw,
      hQcanonical, hprod⟩ :=
    fiveNodeCompletion_cluster_fixedPairRegularData
      hlam hblock hnonzero data hcard hwCluster
  have heval (i : Fin 5) :
      (threeStepWeightPolynomial mu w).eval (mu i) ≠ 0 := by
    intro hzero
    have hi := hprod i
    rw [← hPcanonical] at hi
    rw [hzero, zero_mul] at hi
    exact data.energy_pos.ne' hi.symm
  have hmap := fiveNode_threeStepWeightPolynomial_map_eq_unnormalized
    hmu hwpos heval
  intro heq
  apply threeStepLimitPolynomials_ne_of_completionNeutralIndices_nonempty
    data hneutral
  calc
    P = threeStepWeightPolynomial mu w := hPcanonical.symm
    _ = threeStepWeightPolynomial mu (threeStepWeightMap mu w) := heq
    _ = threeStepWeightPolynomial mu raw := hmap
    _ = Q := hQcanonical

end

end ProofProject
