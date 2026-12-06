module

public import ProofProject.ThreeStepCompletionExternalModes

@[expose] public section


/-!
# A neutral completion mode excludes the fully self-dual limit

A persistent neutral mode has limiting two-block multiplier product
`-energy`.  Since the completion energy is positive, the two limiting cubics
cannot coincide: at a common evaluation their product would be a square.

This only removes the fully tied stratum `P = Q`.  Proper common-factor
collisions remain possible and still require the reduced collision-ideal
argument.
-/

namespace ProofProject

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Any signed-neutral external mode rules out equality of the two limiting
cubics. -/
theorem threeStepCompletion_limitCubics_ne_of_neutral
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y) {external : ι}
    (hneutral : ThreeStepCompletionNeutralIndex data external) :
    threeStepLimitPolynomial data.cEven ≠
      threeStepLimitPolynomial data.cOdd := by
  intro hself
  have hproduct := hneutral
  dsimp only [ThreeStepCompletionNeutralIndex] at hproduct
  have heval := congrArg
    (fun P : Polynomial ℝ ↦ P.eval (lam external)) hself
  simp only [threeStepLimitPolynomial_eval] at heval
  rw [heval] at hproduct
  nlinarith [sq_nonneg
    ((threeStepLimitPolynomial data.cOdd).eval (lam external)),
    data.energy_pos]

/-- Finite-set form used by neutral-tail case splits. -/
theorem threeStepCompletion_limitCubics_ne_of_neutralIndices_nonempty
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y)
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty) :
    threeStepLimitPolynomial data.cEven ≠
      threeStepLimitPolynomial data.cOdd := by
  obtain ⟨external, hexternal⟩ := hneutral
  exact threeStepCompletion_limitCubics_ne_of_neutral data
    (mem_threeStepCompletionNeutralIndices_iff data external |>.mp hexternal)

end

end ProofProject
