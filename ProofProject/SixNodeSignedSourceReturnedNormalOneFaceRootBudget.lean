module

public import ProofProject.SixNodeSignedSourceReturnedNormalOneFaceGeometry
public import ProofProject.SixNodeCompletionExceptionalTailEnergy

@[expose] public section


/-!
# Root-budget closure from the one-face/two-face split

This file connects the sharp clusterwise returned-normal reducer to the
root neutral case split used by `RestartThreeCompletionClosure`.
The exceptional inputs are kept at the summable-cocycle witness interface,
so either the reduced SourceProductData construction or any stronger
constructor can discharge them.
-/

namespace ProofProject

noncomputable section

open Filter Set
open SixNodePseudoOrbitFactorSequenceData

variable {iota : Type*} [Fintype iota] [DecidableEq iota]

/-- Completion-wide constructors for the only clusterwise core-forward
inputs not already supplied by compactness. Unique-zero clusters are split
into the two reflected one-face geometries; two-face clusters use
the existing package unchanged. -/
structure SixNodeCompletionNeutralOneFaceTwoFaceForwardInputs
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) : Prop where
  lowerFace :
    ∀ (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ),
      ∀ factorData : SixNodePseudoOrbitFactorSequenceData
        (orderedCompletionSpectrum hlam completion hcard)
        (fun n ↦ orderedCompletionRetraction
          hlam completion hcard (N + n))
        rho sigma rhoReturn sigmaReturn,
      ∀ (base : Fin 6 → ℝ),
        ∀ hw : MapClusterPt base atTop
          (orderedCompletionRetraction hlam completion hcard),
        ∀ cluster : SixNodeCompletionClusterFixedPairData
          (orderedCompletionSpectrum hlam completion hcard) base
          (threeStepLimitPolynomial completion.cEven)
          (threeStepLimitPolynomial completion.cOdd) completion.energy,
        (cluster.lowerRoot =
            orderedCompletionSpectrum hlam completion hcard 1 ∨
          cluster.lowerRoot =
            orderedCompletionSpectrum hlam completion hcard 2) →
        cluster.upperRoot ∈ Ioo
            (orderedCompletionSpectrum hlam completion hcard 3)
            (orderedCompletionSpectrum hlam completion hcard 4) →
          Nonempty (SixNodeClusterSubsequenceForwardData factorData base)
  upperFace :
    ∀ (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ),
      ∀ factorData : SixNodePseudoOrbitFactorSequenceData
        (orderedCompletionSpectrum hlam completion hcard)
        (fun n ↦ orderedCompletionRetraction
          hlam completion hcard (N + n))
        rho sigma rhoReturn sigmaReturn,
      ∀ (base : Fin 6 → ℝ),
        ∀ hw : MapClusterPt base atTop
          (orderedCompletionRetraction hlam completion hcard),
        ∀ cluster : SixNodeCompletionClusterFixedPairData
          (orderedCompletionSpectrum hlam completion hcard) base
          (threeStepLimitPolynomial completion.cEven)
          (threeStepLimitPolynomial completion.cOdd) completion.energy,
        cluster.lowerRoot ∈ Ioo
            (orderedCompletionSpectrum hlam completion hcard 1)
            (orderedCompletionSpectrum hlam completion hcard 2) →
        (cluster.upperRoot =
            orderedCompletionSpectrum hlam completion hcard 3 ∨
          cluster.upperRoot =
            orderedCompletionSpectrum hlam completion hcard 4) →
          Nonempty (SixNodeClusterSubsequenceForwardData factorData base)
  twoFace :
    ∀ (base : Fin 6 → ℝ),
      ∀ hw : MapClusterPt base atTop
        (orderedCompletionRetraction hlam completion hcard),
      ∀ cluster : SixNodeCompletionClusterFixedPairData
        (orderedCompletionSpectrum hlam completion hcard) base
        (threeStepLimitPolynomial completion.cEven)
        (threeStepLimitPolynomial completion.cOdd) completion.energy,
      (∃ gamma beta : Fin 6,
        gamma ≠ beta ∧ base gamma = 0 ∧ base beta = 0) →
        Nonempty (SixNodeNeutralClusterTwoFaceReturnTransverseProductInput
          hlam completion hcard cluster)

namespace SixNodeCompletionNeutralOneFaceTwoFaceForwardInputs

/-- The completion-wide local input packages exactly the two eventual
core-forward implications for any neutral shifted factor sequence. -/
theorem eventually_forward
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    (inputs : SixNodeCompletionNeutralOneFaceTwoFaceForwardInputs
      hlam completion hcard)
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (hneutral : (threeStepCompletionNeutralIndices completion).Nonempty)
    (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ)
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction
        hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) :
    (∀ᶠ n in atTop, 0 ≤ factorData.lowerIncomingNormal n →
        0 ≤ factorData.lowerReturnedNormal n) ∧
      ∀ᶠ n in atTop, 0 ≤ factorData.upperIncomingNormal n →
        0 ≤ factorData.upperReturnedNormal n := by
  exact
    factorData.eventually_forward_of_neutralCompletion_lowerFace_upperFace_twoFace_split
      hlam hblock hnonzero completion hcard hneutral
        (inputs.lowerFace N rho sigma rhoReturn sigmaReturn factorData)
        (inputs.upperFace N rho sigma rhoReturn sigmaReturn factorData)
        inputs.twoFace

end SixNodeCompletionNeutralOneFaceTwoFaceForwardInputs

/-- Root-budget constructor at the exact interface consumed by
`RestartThreeCompletionClosure`.

The two core-forward laws are no longer separate premises: compactness and
the sharp one-face/two-face local package construct them internally.  The
neutral-free branch remains explicit because it is logically disjoint from
the neutral one-crossing argument. -/
theorem
    sixNodeCompletionRootConvergenceFromBudgets_of_oneFaceTwoFace_and_exceptionalWitnesses
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (core : SixNodeCompletionNeutralOneFaceTwoFaceForwardInputs
      hlam completion hcard)
    (huniform :
      (threeStepCompletionNeutralIndices completion).Nonempty →
        ∀ (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ),
          ∀ factorData : SixNodePseudoOrbitFactorSequenceData
            (orderedCompletionSpectrum hlam completion hcard)
            (fun n ↦ orderedCompletionRetraction
              hlam completion hcard (N + n))
            rho sigma rhoReturn sigmaReturn,
            ∃ M : ℕ, Nonempty
              (UniformCurrentReturnRootNormalForm
                (by
                  have hmono := orderedCompletionSpectrum_strictMono
                    hlam completion hcard
                  exact ⟨hmono (by decide), hmono (by decide),
                    hmono (by decide), hmono (by decide), hmono (by decide)⟩)
                (factorData.shift M)))
    (hneutralFreeRoots :
      ¬(threeStepCompletionNeutralIndices completion).Nonempty →
        SixNodeCompletionRootConvergenceFromBudgets
          hlam completion hcard)
    (hupperExceptionalWitness :
      ∀ (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ),
        ∀ factorData : SixNodePseudoOrbitFactorSequenceData
          (orderedCompletionSpectrum hlam completion hcard)
          (fun n ↦ orderedCompletionRetraction
            hlam completion hcard (N + n))
          rho sigma rhoReturn sigmaReturn,
        Summable (fun n ↦ |rho (n + 1) - rhoReturn n|) →
        Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|) →
        Summable (fun n ↦ |factorData.lowerIncomingNormalError n|) →
        Summable (fun n ↦ |factorData.upperIncomingNormalError n|) →
        ∀ external,
          ThreeStepCompletionNeutralIndex completion external →
            lam external ∈ Ioo
                (orderedCompletionSpectrum hlam completion hcard 0)
                (orderedCompletionSpectrum hlam completion hcard 1) →
              (∀ k ∈ threeStepCompletionNeutralIndices completion,
                lam k < orderedCompletionSpectrum hlam completion hcard 3) →
              Tendsto sigma atTop
                  (nhds (orderedCompletionSpectrum
                    hlam completion hcard 4)) →
                Nonempty (SixNodeUpperExceptionalSummableCocycleWitness
                  hlam completion hcard N rho external))
    (hlowerExceptionalWitness :
      ∀ (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ),
        ∀ factorData : SixNodePseudoOrbitFactorSequenceData
          (orderedCompletionSpectrum hlam completion hcard)
          (fun n ↦ orderedCompletionRetraction
            hlam completion hcard (N + n))
          rho sigma rhoReturn sigmaReturn,
        Summable (fun n ↦ |rho (n + 1) - rhoReturn n|) →
        Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|) →
        Summable (fun n ↦ |factorData.lowerIncomingNormalError n|) →
        Summable (fun n ↦ |factorData.upperIncomingNormalError n|) →
        ∀ external,
          ThreeStepCompletionNeutralIndex completion external →
            lam external ∈ Ioo
                (orderedCompletionSpectrum hlam completion hcard 4)
                (orderedCompletionSpectrum hlam completion hcard 5) →
              (∀ k ∈ threeStepCompletionNeutralIndices completion,
                orderedCompletionSpectrum hlam completion hcard 2 < lam k) →
              Tendsto rho atTop
                  (nhds (orderedCompletionSpectrum
                    hlam completion hcard 1)) →
                Nonempty (SixNodeLowerExceptionalSummableCocycleWitness
                  hlam completion hcard N sigma external)) :
    SixNodeCompletionRootConvergenceFromBudgets
      hlam completion hcard := by
  intro N rho sigma rhoReturn sigmaReturn factorData
    hrootRho hrootSigma hnormalRho hnormalSigma hweightedRho hweightedSigma
  by_cases hneutral :
      (threeStepCompletionNeutralIndices completion).Nonempty
  · obtain ⟨hlowerForward, hupperForward⟩ :=
      core.eventually_forward hblock hnonzero hneutral N rho sigma
        rhoReturn sigmaReturn factorData
    apply factorData.roots_tendsto_of_shifted_completion_neutralCaseSplit
      hlam hblock hnonzero completion hcard
        (huniform hneutral N rho sigma rhoReturn sigmaReturn factorData)
        hlowerForward hupperForward hrootRho hrootSigma
        hweightedRho hweightedSigma
    · exact hupperExceptionalWitness N rho sigma rhoReturn sigmaReturn
        factorData hrootRho hrootSigma hnormalRho hnormalSigma
    · exact hlowerExceptionalWitness N rho sigma rhoReturn sigmaReturn
        factorData hrootRho hrootSigma hnormalRho hnormalSigma
    · exact hneutral
  · exact hneutralFreeRoots hneutral N rho sigma rhoReturn sigmaReturn
      factorData hrootRho hrootSigma hnormalRho hnormalSigma
        hweightedRho hweightedSigma

end

end ProofProject
