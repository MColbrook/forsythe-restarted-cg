module

public import ProofProject.RestartThreeReduction
public import ProofProject.ThreeStepGlobalReduction
public import ProofProject.ThreeStepCompletionData

@[expose] public section


/-!
# Exact remaining core for restart-three Forsythe convergence
-/

namespace ProofProject

noncomputable section

open Filter

/-- The specified restart-three theorem is reduced to convergence of persistent,
injectively indexed large-support spectral orbits.  Every other layer—CG
recognition, repeated eigenvalues, exact deletions, supports of size at most
five, parity shifts, and Euclidean reconstruction—is already discharged. -/
theorem restartThree_forsytheConvergence_of_largePersistentCore
    (hlarge :
      ∀ {κ : Type} [Fintype κ] (lam : κ → ℝ),
        Function.Injective lam →
        ∀ (y : ℕ → κ → ℝ),
          (∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) →
          (∀ k i, y k i ≠ 0) →
          6 ≤ Fintype.card κ →
          ∃ u v : κ → ℝ,
            Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
            Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v)) :
    ForsytheConvergenceAt 3 := by
  apply restartThree_forsytheConvergence_of_spectralOrbit_convergence
  intro n lam y _hlamPos hblock
  exact threeStepSpectralOrbit_even_odd_tendsto_of_largePersistentCore
    hlarge hblock

/-- Final case split for the restart-three proof.  The global argument,
including repeated-eigenvalue compression and all finite deletions, reduces
the theorem to the two nonlinear completion cases of cardinality
five and six.  Cardinality four is discharged internally. -/
theorem restartThree_forsytheConvergence_of_completion_five_six
    (hfive :
      ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (lam : κ → ℝ),
        Function.Injective lam →
        ∀ (y : ℕ → κ → ℝ),
          (∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) →
          (∀ k i, y k i ≠ 0) →
          ∀ data : ThreeStepCompletionData lam y,
            data.completion.card = 5 →
            ∃ u v : κ → ℝ,
              Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
              Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v))
    (hsix :
      ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (lam : κ → ℝ),
        Function.Injective lam →
        ∀ (y : ℕ → κ → ℝ),
          (∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) →
          (∀ k i, y k i ≠ 0) →
          ∀ data : ThreeStepCompletionData lam y,
            data.completion.card = 6 →
            ∃ u v : κ → ℝ,
              Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
              Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v)) :
    ForsytheConvergenceAt 3 := by
  apply restartThree_forsytheConvergence_of_largePersistentCore
  intro κ _ lam hlam y hblock hnonzero _hlarge
  classical
  obtain ⟨data⟩ := threeStepOrbit_exists_completionData hlam hblock
  rcases data.card_eq_four_or_five_or_six with hfour | hfiveCard | hsixCard
  · exact threeStepOrbit_even_odd_tendsto_of_completion_card_four
      hlam hblock data hfour
  · exact hfive lam hlam y hblock hnonzero data hfiveCard
  · exact hsix lam hlam y hblock hnonzero data hsixCard

end

end ProofProject
