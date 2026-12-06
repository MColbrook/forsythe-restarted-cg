module

public import ProofProject.RestartThreeFinalDynamicResidualClosure
public import ProofProject.SixNodeCompletionActualPrimarySampler
public import ProofProject.SixNodeCompletionAdaptedQuotientSelectedDynamicLocal
public import ProofProject.AnalyticFourLineHorizontalFaceDivisionReduction
public import ProofProject.SixNodeCompletionTwoFaceSelfDualTwoFaceReturnDirectAdapter

@[expose] public section


/-!
# Restart-three closure at the selected-source analytic boundary

This file joins the reductions that precede the final
card-six convergence argument.

* the ordinary actual-weight primary sampler is transported to the dynamic
 exceptional coefficients;
* the source and the increment are selected jointly, so the
 coefficient occurring in the dynamic `kappa` estimate is the
 coefficient used by the representation;
* the single normalized four-line division law supplies the self-dual
 two-face core.

Thus the completion-local fields below are the remaining analytic
inputs rather than already-assembled root-budget providers.
-/

namespace ProofProject

noncomputable section

/-- The remaining completion-dependent inputs after the actual-primary,
selected-source, and two-face analytic adapters have been
made explicit. -/
structure SixNodeCompletionFinalSelectedSourceInputs
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) : Prop where
  actualPrimary : SixNodeCompletionActualPrimaryTailSampler
    hlam completion hcard
      (by
        have hmono := orderedCompletionSpectrum_strictMono
          hlam completion hcard
        exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
          hmono (by decide), hmono (by decide)⟩)
  upperSelected :
    SixNodeCompletionUpperFaceCoefficientAndQuotientSelectedDynamicKappaProvider
      hlam completion hcard
  lowerSelected :
    SixNodeCompletionLowerFaceCoefficientAndQuotientSelectedDynamicKappaProvider
      hlam completion hcard

namespace SixNodeCompletionFinalSelectedSourceInputs

/-- The selected-source package, the common four-line law, and the
one-face endpoint jets produce the exact final dynamic input consumed by
the card-six root-budget theorem. -/
theorem toFinalDynamicResidualInputs
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    (inputs : SixNodeCompletionFinalSelectedSourceInputs
      hlam completion hcard)
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hdivision : AnalyticFourLineNormalizedPrimaryFaceDivisionLaw) :
    SixNodeCompletionFinalDynamicResidualInputs
      hlam completion hcard := by
  have hmono := orderedCompletionSpectrum_strictMono
    hlam completion hcard
  let hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard) :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  let reducedDivision : AnalyticFourLineHorizontalReducedFaceDivisionLaw :=
    analyticFourLineHorizontalReducedFaceDivisionLaw_of_normalizedPrimary
      hdivision
  exact {
    primary :=
      sixNodeCompletionDynamicPrimaryTailSampler_of_actualPrimaryTailSampler
        hlam hblock completion hcard hord inputs.actualPrimary
    upperDynamic :=
      sixNodeCompletionUpperFaceCoefficientAndQuotientDynamicProvider_of_selectedKappa
        inputs.upperSelected
    lowerDynamic :=
      sixNodeCompletionLowerFaceCoefficientAndQuotientDynamicProvider_of_selectedKappa
        inputs.lowerSelected
    twoFaceSelfDualCore :=
      sixNodeCompletionTwoFaceSelfDualTwoFaceReturnCoreProvider_of_fourLineReducedFaceDivision
        hlam completion hcard reducedDivision }

/-- Root bounds for a completion on the selected branch. -/
theorem rootBudgets
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    (inputs : SixNodeCompletionFinalSelectedSourceInputs
      hlam completion hcard)
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (hdivision : AnalyticFourLineNormalizedPrimaryFaceDivisionLaw)
    (hjets : SixNodeOneFaceSelfDualCubicGcdEndpointJetProvider) :
    SixNodeCompletionRootConvergenceFromBudgets
      hlam completion hcard := by
  exact (inputs.toFinalDynamicResidualInputs hblock hdivision).rootBudgets
    hblock hnonzero hjets

end SixNodeCompletionFinalSelectedSourceInputs

/-- Global restart-three convergence from the actual primary sampler and
the two jointly selected sources. The two-face core is a
conclusion of the normalized four-line division law. -/
theorem restartThree_forsytheConvergence_of_finalSelectedSourceInputs
    (hdivision : AnalyticFourLineNormalizedPrimaryFaceDivisionLaw)
    (hjets : SixNodeOneFaceSelfDualCubicGcdEndpointJetProvider)
    (hsix :
      ∀ {iota : Type} [Fintype iota] [DecidableEq iota]
        (lam : iota → ℝ),
        ∀ (hlam : Function.Injective lam),
        ∀ (y : ℕ → iota → ℝ),
          (∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) →
          (∀ k i, y k i ≠ 0) →
          ∀ completion : ThreeStepCompletionData lam y,
            ∀ hcard : completion.completion.card = 6,
              Nonempty (SixNodeCompletionFinalSelectedSourceInputs
                hlam completion hcard)) :
    ForsytheConvergenceAt 3 := by
  apply restartThree_forsytheConvergence_of_completionClosureInputs
  · intro iota _ _ lam hlam y hblock hnonzero completion hcard
    exact
      threeStepCompletion_exists_factor_and_oneSidedRigidity_of_zeroExternalUnforced
        hlam hblock hnonzero completion hcard
  · intro iota _ _ lam hlam y hblock hnonzero completion hcard
    obtain ⟨inputs⟩ := hsix lam hlam y hblock hnonzero completion hcard
    exact inputs.rootBudgets hblock hnonzero hdivision hjets

end

end ProofProject
