module

public import ProofProject.SixNodeCompletionOrdinaryOneCrossingClosure
public import ProofProject.SixNodeCompletionIncomingNormalErrors

@[expose] public section


/-!
# Cardinality-six closure with the exceptional-cocycle interface

The endpoint consumers require a summable cocycle witness, not a pointwise
nonnegative raw multiplier. This wrapper exposes that exact interface and
passes the four summable pseudo-orbit budgets to the two exceptional
constructors. It also requests the uniform root normal form only when a
neutral completion index exists.
-/

namespace ProofProject

noncomputable section

open Filter Set
open SixNodePseudoOrbitFactorSequenceData

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem
    threeStepOrbit_even_odd_tendsto_of_completion_card_six_of_neutralTailWitnessConstructors
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (huniform :
      (threeStepCompletionNeutralIndices completion).Nonempty →
        ∀ (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ),
          ∀ factorData : SixNodePseudoOrbitFactorSequenceData
            (orderedCompletionSpectrum hlam completion hcard)
            (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
            rho sigma rhoReturn sigmaReturn,
            ∃ M : ℕ, Nonempty
              (UniformCurrentReturnRootNormalForm
                (by
                  have hmono := orderedCompletionSpectrum_strictMono
                    hlam completion hcard
                  exact ⟨hmono (by decide), hmono (by decide),
                    hmono (by decide), hmono (by decide), hmono (by decide)⟩)
                (factorData.shift M)))
    (hlowerCoreForward :
      ∀ (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ),
        ∀ factorData : SixNodePseudoOrbitFactorSequenceData
          (orderedCompletionSpectrum hlam completion hcard)
          (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
          rho sigma rhoReturn sigmaReturn,
          ∀ᶠ n in atTop, 0 ≤ factorData.lowerIncomingNormal n →
            0 ≤ factorData.lowerReturnedNormal n)
    (hupperCoreForward :
      ∀ (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ),
        ∀ factorData : SixNodePseudoOrbitFactorSequenceData
          (orderedCompletionSpectrum hlam completion hcard)
          (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
          rho sigma rhoReturn sigmaReturn,
          ∀ᶠ n in atTop, 0 ≤ factorData.upperIncomingNormal n →
            0 ≤ factorData.upperReturnedNormal n)
    (hneutralFree :
      ¬(threeStepCompletionNeutralIndices completion).Nonempty →
        ∃ u v : ι → ℝ,
          Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
            Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v))
    (hupperExceptionalWitness :
      ∀ (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ),
        ∀ factorData : SixNodePseudoOrbitFactorSequenceData
          (orderedCompletionSpectrum hlam completion hcard)
          (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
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
              Tendsto sigma atTop
                  (nhds (orderedCompletionSpectrum hlam completion hcard 4)) →
                Nonempty (SixNodeUpperExceptionalSummableCocycleWitness
                  hlam completion hcard N rho external))
    (hlowerExceptionalWitness :
      ∀ (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ),
        ∀ factorData : SixNodePseudoOrbitFactorSequenceData
          (orderedCompletionSpectrum hlam completion hcard)
          (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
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
              Tendsto rho atTop
                  (nhds (orderedCompletionSpectrum hlam completion hcard 1)) →
                Nonempty (SixNodeLowerExceptionalSummableCocycleWitness
                  hlam completion hcard N sigma external)) :
    ∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
        Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  by_cases hneutral :
      (threeStepCompletionNeutralIndices completion).Nonempty
  · obtain ⟨N, rho, sigma, rhoReturn, sigmaReturn, factorData,
        hrootRho, hrootSigma, hnormalRho, hnormalSigma⟩ :=
      completion.exists_shifted_sixNodePseudoOrbitFactorSequenceData_with_summableIncomingNormalErrors
        hlam hblock hnonzero hcard
    exact
      factorData.threeStepOrbit_even_odd_tendsto_of_shifted_completion_neutralCaseSplit_of_exists_shift_uniform
        hlam hblock hnonzero completion hcard
        (huniform hneutral N rho sigma rhoReturn sigmaReturn factorData)
        (hlowerCoreForward N rho sigma rhoReturn sigmaReturn factorData)
        (hupperCoreForward N rho sigma rhoReturn sigmaReturn factorData)
        hrootRho hrootSigma hneutralFree
        (hupperExceptionalWitness N rho sigma rhoReturn sigmaReturn factorData
          hrootRho hrootSigma hnormalRho hnormalSigma)
        (hlowerExceptionalWitness N rho sigma rhoReturn sigmaReturn factorData
          hrootRho hrootSigma hnormalRho hnormalSigma)
  · exact hneutralFree hneutral

end

end ProofProject
