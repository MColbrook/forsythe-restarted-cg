module

public import ProofProject.SixNodeCompletionAdaptedQuotientDynamicSourceProduct

@[expose] public section


/-!
# Root-budget assembly with dynamic energy

This is the completion version of the existing one-face/two-face
root-budget theorem, with the obsolete fixed-energy exceptional providers
replaced by the checked dynamic local providers.
-/

namespace ProofProject

noncomputable section

open Filter Set
open SixNodePseudoOrbitFactorSequenceData

/-- The card-six root budget follows from the common primary sampler, the
one-face/two-face forward split, and the two reduced dynamic exceptional
providers. -/
theorem
    sixNodeCompletionRootConvergenceFromBudgets_of_dynamicFaceCoefficientAndQuotient_dynamicPrimary_oneFaceTwoFace
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hprimary : SixNodeCompletionDynamicPrimaryTailSampler
      hlam completion hcard
        (by
          have hmono := orderedCompletionSpectrum_strictMono
            hlam completion hcard
          exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
            hmono (by decide), hmono (by decide)⟩))
    (hone : SixNodeCompletionOneFaceForwardProvider
      hlam completion hcard)
    (htwo : SixNodeCompletionTwoFaceReturnTransverseProductProvider
      hlam completion hcard)
    (hupper : SixNodeCompletionUpperFaceCoefficientAndQuotientDynamicProvider
      hlam completion hcard)
    (hlower : SixNodeCompletionLowerFaceCoefficientAndQuotientDynamicProvider
      hlam completion hcard)
    (hneutralFreeEven :
      ¬(threeStepCompletionNeutralIndices completion).Nonempty →
        ∃ u : iota → ℝ,
          Tendsto (fun n ↦ y (2 * n)) atTop (nhds u)) :
    SixNodeCompletionRootConvergenceFromBudgets
      hlam completion hcard := by
  intro N rho sigma rhoReturn sigmaReturn factorData
    hrootRho hrootSigma _hnormalRho _hnormalSigma
      hweightedRho hweightedSigma
  let mu := orderedCompletionSpectrum hlam completion hcard
  have hmono := orderedCompletionSpectrum_strictMono
    hlam completion hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  by_cases hneutral :
      (threeStepCompletionNeutralIndices completion).Nonempty
  · obtain ⟨M, uniform, _hprimaryRho, _hprimarySigma⟩ :=
      hprimary factorData
    have huniform : ∃ M : ℕ, Nonempty
        (UniformCurrentReturnRootNormalForm hord (factorData.shift M)) :=
      ⟨M, ⟨UniformCurrentReturnRootNormalForm.toShift_of_completionTail
        hlam completion hcard hord M uniform⟩⟩
    have hforward :=
      factorData.eventually_forward_of_neutralCompletion_oneFace_twoFace_split
        hlam hblock hnonzero completion hcard hneutral
          (hone factorData) htwo
    apply factorData.roots_tendsto_of_shifted_completion_neutralCaseSplit
      hlam hblock hnonzero completion hcard huniform hforward.1 hforward.2
        hrootRho hrootSigma hweightedRho hweightedSigma
    · intro external hneutralExternal hexternal hside hsigma
      obtain ⟨data⟩ := hupper factorData external
        hneutralExternal hexternal hside hsigma
      exact
        nonempty_sixNodeUpperExceptionalSummableCocycleWitness_of_dynamicFaceCoefficientAndQuotient_and_dynamicPrimaryTailSampler
          hlam hblock hnonzero completion hcard factorData external
            hneutralExternal hside hexternal hsigma hrootRho data hord
              hprimary
    · intro external hneutralExternal hexternal hside hrho
      obtain ⟨data⟩ := hlower factorData external
        hneutralExternal hexternal hside hrho
      exact
        nonempty_sixNodeLowerExceptionalSummableCocycleWitness_of_dynamicFaceCoefficientAndQuotient_and_dynamicPrimaryTailSampler
          hlam hblock hnonzero completion hcard factorData external
            hneutralExternal hside hexternal hrho hrootSigma data hord
              hprimary
    · exact hneutral
  · obtain ⟨u, heven⟩ := hneutralFreeEven hneutral
    exact (sixNodeCompletionRootConvergenceFromBudgets_of_evenOrbit_tendsto
      hlam hblock hnonzero completion hcard heven)
        N rho sigma rhoReturn sigmaReturn factorData
          hrootRho hrootSigma _hnormalRho _hnormalSigma
            hweightedRho hweightedSigma

end

end ProofProject
