module

public import ProofProject.AnalyticMonicQuadraticPreparationIFT
public import ProofProject.AnalyticMonicQuadraticPreparationToDivision

@[expose] public section


/-!
# The real analytic variable-quadratic division law

The implicit-function preparation theorem supplies the abstract preparation
boundary.  Cancelling its analytic unit gives division by the original
variable four-line quadratic, and the explicit finite-coordinate transport
then gives the product-coordinate law used by the restart-three proof.
-/

namespace ProofProject

noncomputable section

/-- The companion/implicit-function construction proves the complete
`Fin 4` monic-quadratic preparation boundary over the reals. -/
theorem proved_analyticFinFourMonicQuadraticPreparationLaw :
    AnalyticFinFourMonicQuadraticPreparationLaw := by
  intro g hg haxis
  exact exists_analyticAt_finFour_monicQuadratic_preparation hg haxis

/-- Division by the actual variable-coefficient quadratic in `Fin 4`
coordinates. -/
theorem proved_analyticFinFourVariableQuadraticDivisionLaw :
    AnalyticFinFourVariableQuadraticDivisionLaw :=
  analyticFinFourVariableQuadraticDivisionLaw_of_preparation
    proved_analyticFinFourMonicQuadraticPreparationLaw

/-- The public real four-line monic-quadratic division law. -/
theorem proved_analyticFourLineMonicQuadraticDivisionLawFor_real :
    AnalyticFourLineMonicQuadraticDivisionLawFor ℝ :=
  analyticFourLineMonicQuadraticDivisionLawFor_real_of_finFour
    proved_analyticFinFourVariableQuadraticDivisionLaw

end

end ProofProject
