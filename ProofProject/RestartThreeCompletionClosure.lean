module

public import ProofProject.RestartThreeCoreReduction
public import ProofProject.FiveNodeCompletionConvergenceClosure
public import ProofProject.SixNodeCompletionConvergenceClosure

@[expose] public section


/-!
# Final restart-three completion closure

This module joins the cardinality-five and cardinality-six completion
closures to the global reduction.  Its hypotheses are the two remaining
local dynamical assertions, stated after all algebraic recovery and all
automatic summability inputs have already been removed.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

/-- The global restart-three theorem follows from the one-sided-neutral
five-node rigidity and the budget-level six-node root assertion. -/
theorem restartThree_forsytheConvergence_of_completionClosureInputs
    (hfive :
      ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (lam : κ → ℝ),
        ∀ (hlam : Function.Injective lam),
        ∀ (y : ℕ → κ → ℝ),
          (∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) →
          (∀ k i, y k i ≠ 0) →
          ∀ data : ThreeStepCompletionData lam y,
            ∀ hcard : data.completion.card = 5,
              ∃ alpha : ℝ,
                threeStepCompletionPolynomial
                    data.cEven data.cOdd data.energy =
                  Lagrange.nodal data.completion lam * (X - C alpha) ∧
                FiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity
                  hlam data hcard alpha)
    (hsix :
      ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (lam : κ → ℝ),
        ∀ (hlam : Function.Injective lam),
        ∀ (y : ℕ → κ → ℝ),
          (∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) →
          (∀ k i, y k i ≠ 0) →
          ∀ data : ThreeStepCompletionData lam y,
            ∀ hcard : data.completion.card = 6,
              SixNodeCompletionRootConvergenceFromBudgets
                hlam data hcard) :
    ForsytheConvergenceAt 3 := by
  apply restartThree_forsytheConvergence_of_completion_five_six
  · intro κ _ _ lam hlam y hblock hnonzero data hcard
    exact
      threeStepOrbit_even_odd_tendsto_of_completion_card_five_of_oneSidedNeutralRigidity
        hlam hblock hnonzero data hcard
          (hfive lam hlam y hblock hnonzero data hcard)
  · intro κ _ _ lam hlam y hblock hnonzero data hcard
    exact
      threeStepOrbit_even_odd_tendsto_of_completion_card_six_of_rootConvergenceFromBudgets
        hlam hblock hnonzero data hcard
          (hsix lam hlam y hblock hnonzero data hcard)

end

end ProofProject
