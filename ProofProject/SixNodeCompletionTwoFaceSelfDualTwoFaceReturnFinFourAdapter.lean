module

public import ProofProject.AnalyticFourLineFinFourTransport
public import ProofProject.SixNodeCompletionTwoFaceSelfDualTwoFaceReturnDirectAdapter

@[expose] public section


/-!
# Finite-coordinate adapter for the self-dual two-face core

This is the short conditional bridge from the `Fin 4` analytic
preparation output to the existing ordered completion adapter. It keeps the
analytic coordinate transport and the six-node completion argument separate.
-/

namespace ProofProject

noncomputable section

variable {iota : Type*} [Fintype iota] [DecidableEq iota]

/-- A `Fin 4` variable-quadratic division theorem supplies the exact
completion two-face core provider. -/
theorem
    sixNodeCompletionTwoFaceSelfDualTwoFaceReturnCoreProvider_of_finFourVariableQuadraticDivision
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hdivision : AnalyticFinFourVariableQuadraticDivisionLaw) :
    SixNodeCompletionTwoFaceSelfDualTwoFaceReturnCoreProvider
      hlam completion hcard :=
  sixNodeCompletionTwoFaceSelfDualTwoFaceReturnCoreProvider_of_fourLineReducedFaceDivision
    hlam completion hcard
      (analyticFourLineHorizontalReducedFaceDivisionLaw_of_monicQuadratic
        (analyticFourLineMonicQuadraticDivisionLawFor_real_of_finFour
          hdivision))

end

end ProofProject
