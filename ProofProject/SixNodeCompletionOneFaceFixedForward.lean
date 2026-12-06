module

public import ProofProject.SixNodeCompletionOneFaceFixedForwardAssembly
public import ProofProject.SixNodeCompletionOneFaceLinearGcdFixedForward
public import ProofProject.SixNodeCompletionOneFaceQuadraticGcdFixedForward

@[expose] public section


/-!
# One-face fixed-forward assembly with the self-dual branch isolated

The coprime branch is closed by the base GCD assembly, while the proper
linear- and quadratic-GCD collision branches now have concrete providers.
Consequently the hypothesis is the self-dual cubic
branch.
-/

namespace ProofProject

noncomputable section

/-- All non-self-dual one-face cases are now unconditional.  A completion
self-dual provider is the sole remaining input to the full one-face
fixed-forward provider. -/
theorem sixNodeCompletionOneFaceFixedForwardProvider_of_selfDual
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hselfDual : SixNodeCompletionOneFaceSelfDualFixedForwardProvider
      hlam completion hcard) :
    SixNodeCompletionOneFaceFixedForwardProvider
      hlam completion hcard := by
  exact sixNodeCompletionOneFaceFixedForwardProvider_of_gcdGeometry
    hlam hnonzero completion hcard
      (sixNodeCompletionOneFaceLinearGcdFixedForwardProvider
        hlam hnonzero completion hcard)
      (sixNodeCompletionOneFaceQuadraticGcdFixedForwardProvider
        hlam hnonzero completion hcard)
      hselfDual

end

end ProofProject
