module

public import ProofProject.RestartThreeAnalyticDivisionClosure
public import ProofProject.SixNodeCompletionActualPrimaryUniformClosure
public import ProofProject.SixNodeCompletionAllLocalUniformActualPrimary
public import ProofProject.SixNodeCompletionFaceCoefficientDynamicDominatingSource

@[expose] public section


/-!
# Restart three with only the two sources outstanding

The actual-primary provider is supplied by the compact family of local
charts. Each source gives its selected coefficient by the
dominating-source construction. Thus the remaining assumptions are the
upper and lower intrinsic estimates, in the actual spectral-block context.
-/

namespace ProofProject

noncomputable section

/-- Close every global provider other than the two reflected intrinsic estimates. The assumptions include the block and nonvanishing
hypotheses available at the call site. -/
theorem restartThree_forsytheConvergence_of_intrinsicSourceProviders
    (hupper :
      ∀ {iota : Type} [Fintype iota] [DecidableEq iota]
        (lam : iota → ℝ) (hlam : Function.Injective lam)
        (y : ℕ → iota → ℝ),
          (∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) →
          (∀ k i, y k i ≠ 0) →
          ∀ (completion : ThreeStepCompletionData lam y)
            (hcard : completion.completion.card = 6),
              SixNodeCompletionUpperFaceCoefficientIntrinsicProvider
                hlam completion hcard)
    (hlower :
      ∀ {iota : Type} [Fintype iota] [DecidableEq iota]
        (lam : iota → ℝ) (hlam : Function.Injective lam)
        (y : ℕ → iota → ℝ),
          (∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) →
          (∀ k i, y k i ≠ 0) →
          ∀ (completion : ThreeStepCompletionData lam y)
            (hcard : completion.completion.card = 6),
              SixNodeCompletionLowerFaceCoefficientIntrinsicProvider
                hlam completion hcard) :
    ForsytheConvergenceAt 3 := by
  apply
    restartThree_forsytheConvergence_of_finalSelectedSourceInputs_provedDivision
  intro iota _ _ lam hlam y hblock hnonzero completion hcard
  have hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard) := by
    have hmono := orderedCompletionSpectrum_strictMono
      hlam completion hcard
    exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  exact ⟨{
    actualPrimary :=
      SixNodeCompletionUniformlyBoundedActualPrimarySubsequenceProvider.toActualPrimaryTailSampler
        hord (sixNodeCompletion_uniformlyBoundedActualPrimarySubsequenceProvider
          hlam hblock hnonzero completion hcard)
    upperSelected :=
      sixNodeCompletionUpperFaceCoefficientAndQuotientSelectedDynamicKappaProvider_of_intrinsic
        hblock (hupper lam hlam y hblock hnonzero completion hcard)
    lowerSelected :=
      sixNodeCompletionLowerFaceCoefficientAndQuotientSelectedDynamicKappaProvider_of_intrinsic
        hblock (hlower lam hlam y hblock hnonzero completion hcard) }⟩

end

end ProofProject
