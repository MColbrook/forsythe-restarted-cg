module

public import ProofProject.SixNodeCompletionIncomingNormalErrors
public import ProofProject.SixNodeCompletionSignedChordTransport
public import ProofProject.SixNodeCompletionRootRecovery

@[expose] public section


/-!
# Closing the cardinality-six completion case from root convergence

All geometric series needed by the six-node argument are already automatic:
the completion retraction supplies summable labelled-root errors and incoming
normal errors, while signed-chord coercivity supplies the two weighted normal
square series. This module gives the remaining mathematical assertion as
root convergence under precisely those budgets and composes it with recovery.
-/

namespace ProofProject

noncomputable section

open Filter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The remaining sequence-level six-node assertion after every summability
and recovery input has been discharged. This is a interface, not
part of the trusted theorem statement. -/
def SixNodeCompletionRootConvergenceFromBudgets
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) : Prop :=
  ∀ (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ),
    ∀ factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn,
      Summable (fun n ↦ |rho (n + 1) - rhoReturn n|) →
      Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|) →
      Summable (fun n ↦ |factorData.lowerIncomingNormalError n|) →
      Summable (fun n ↦ |factorData.upperIncomingNormalError n|) →
      Summable (fun n ↦
        sixNodeLowerRootGapWeight
            (orderedCompletionSpectrum hlam completion hcard) (rho n) *
          factorData.lowerIncomingNormal n ^ 2) →
      Summable (fun n ↦
        sixNodeUpperRootGapWeight
            (orderedCompletionSpectrum hlam completion hcard) (sigma n) *
          factorData.upperIncomingNormal n ^ 2) →
      ∃ rhoStar sigmaStar : ℝ,
        Tendsto rho atTop (nhds rhoStar) ∧
          Tendsto sigma atTop (nhds sigmaStar)

/-- Once the budget-level root assertion is available, the whole
cardinality-six completion case follows with no further dynamical premise. -/
theorem threeStepOrbit_even_odd_tendsto_of_completion_card_six_of_rootConvergenceFromBudgets
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hroots : SixNodeCompletionRootConvergenceFromBudgets
      hlam completion hcard) :
    ∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
      Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  obtain ⟨N, rho, sigma, rhoReturn, sigmaReturn, factorData,
      hrootRho, hrootSigma, hnormalRho, hnormalSigma⟩ :=
    completion.exists_shifted_sixNodePseudoOrbitFactorSequenceData_with_summableIncomingNormalErrors
      hlam hblock hnonzero hcard
  obtain ⟨hweightedRho, hweightedSigma⟩ :=
    completion.shifted_sixNode_weightedIncomingNormals_summable
      hlam hblock hcard factorData
  obtain ⟨rhoStar, sigmaStar, hrho, hsigma⟩ :=
    hroots N rho sigma rhoReturn sigmaReturn factorData
      hrootRho hrootSigma hnormalRho hnormalSigma
      hweightedRho hweightedSigma
  exact
    threeStepOrbit_even_odd_tendsto_of_shifted_orderedCompletionRoots_tendsto
      hlam hblock hnonzero completion hcard factorData hrho hsigma

end

end ProofProject
