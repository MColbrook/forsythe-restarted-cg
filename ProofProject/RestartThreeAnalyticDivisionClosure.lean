module

public import ProofProject.AnalyticMonicQuadraticDivisionLaw
public import ProofProject.RestartThreeFinalMonicDivisionClosure

@[expose] public section


/-!
# Analytic quadratic division for restart three

Monic quadratic division reduces the convergence criterion to the local
data for each six-node completion.
-/

namespace ProofProject

noncomputable section

/-- Restart-three convergence reduced solely to the completion-local
selected-source data. -/
theorem
    restartThree_forsytheConvergence_of_finalSelectedSourceInputs_provedDivision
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
    ForsytheConvergenceAt 3 :=
  restartThree_forsytheConvergence_of_finalSelectedSourceInputs_of_monicQuadratic
    proved_analyticFourLineMonicQuadraticDivisionLawFor_real hsix

end

end ProofProject
