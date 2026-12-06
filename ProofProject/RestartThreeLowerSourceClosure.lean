module

public import ProofProject.RestartThreeIntrinsicSourceClosure
public import ProofProject.SixNodeCompletionUpperFaceCoefficientIntrinsic

@[expose] public section


/-! # Restart three with only the lower provider outstanding -/

namespace ProofProject

noncomputable section

theorem restartThree_forsytheConvergence_of_lowerIntrinsicSourceProvider
    (hlower :
      ∀ {iota : Type} [Fintype iota] [DecidableEq iota]
        (lam : iota → ℝ) (hlam : Function.Injective lam)
        (y : ℕ → iota → ℝ),
          (∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) →
          (∀ k i, y k i ≠ 0) →
          ∀ (completion : ThreeStepCompletionData lam y)
            (hcard : completion.completion.card = 6),
              SixNodeCompletionLowerFaceCoefficientIntrinsicProvider hlam completion hcard) :
    ForsytheConvergenceAt 3 := by
  apply restartThree_forsytheConvergence_of_intrinsicSourceProviders
    (hlower := hlower)
  intro iota _ _ lam hlam y hblock hnonzero completion hcard
  exact sixNodeCompletion_upperFaceCoefficientIntrinsicProvider
    hlam hblock hnonzero completion hcard

end

end ProofProject
