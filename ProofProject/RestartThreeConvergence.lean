module

public import ProofProject.RestartThreeLowerSourceClosure
public import ProofProject.SixNodeCompletionLowerFaceCoefficientIntrinsic

@[expose] public section


/-!
# Forsythe convergence at restart length three

Both intrinsic providers are proved from the actual spectral data.
The remaining global convergence argument is supplied by the checked
completion, root-selection, signed-recovery, and spectral-reduction lemmas.
No local-source provider remains as a hypothesis of this theorem.
-/

namespace ProofProject

noncomputable section

theorem restartThree_forsytheConvergence : ForsytheConvergenceAt 3 := by
  apply restartThree_forsytheConvergence_of_lowerIntrinsicSourceProvider
  intro iota _ _ lam hlam y hblock hnonzero completion hcard
  exact sixNodeCompletion_lowerFaceCoefficientIntrinsicProvider
    hlam hblock hnonzero completion hcard

end

end ProofProject
