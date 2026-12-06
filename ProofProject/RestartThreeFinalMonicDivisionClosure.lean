module

public import ProofProject.RestartThreeFinalSelectedSourceClosure
public import ProofProject.SixNodeOneFaceSelfDualCubicGcdAnalyticEndpointActual
public import ProofProject.AnalyticFourLineMonicQuadraticDivisionBoundary

@[expose] public section


/-!
# Restart-three convergence from monic division at the endpoints
-/

namespace ProofProject

noncomputable section

open Filter

namespace SixNodeCompletionFinalDynamicResidualInputs

/-- Direct face division replaces the abstract one-face endpoint-jet input
in the card-six root-budget assembly. -/
theorem rootBudgets_of_faceDivision
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    (inputs : SixNodeCompletionFinalDynamicResidualInputs
      hlam completion hcard)
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (hdivision : AnalyticFourLineHorizontalReducedFaceDivisionLaw) :
    SixNodeCompletionRootConvergenceFromBudgets
      hlam completion hcard := by
  let oneFace : SixNodeCompletionOneFaceFixedForwardProvider
      hlam completion hcard :=
    sixNodeCompletionOneFaceFixedForwardProvider_of_faceDivision
      hlam hblock hnonzero completion hcard hdivision
  let twoFace : SixNodeCompletionTwoFaceReturnTransverseProductProvider
      hlam completion hcard :=
    sixNodeCompletionTwoFaceReturnTransverseProductProvider_of_selfDualResidual
      hlam completion hcard
        (sixNodeCompletionSelfDualTwoFaceReturnTransverseProductProvider_of_colonDerivativePos
          hlam completion hcard
            (sixNodeCompletionSelfDualTwoFaceColonDerivativePosProvider_actual
              hlam completion hcard))
  let positiveProper :
      SixNodeCompletionPositiveProperCollisionFixedForwardProvider
        hlam completion hcard :=
    proved_sixNodeCompletionPositiveProperCollisionFixedForwardProvider
      hlam hnonzero completion hcard
  let positiveSelfDual :
      SixNodeCompletionPositiveSelfDualFixedForwardProvider
        hlam completion hcard :=
    sixNodeCompletionPositiveSelfDualFixedForwardProvider_actual
      hlam hnonzero completion hcard
  let selfDual : SixNodeCompletionSelfDualFixedForwardProvider
      hlam completion hcard :=
    sixNodeCompletionSelfDualFixedForwardProvider_of_supportGeometry
      hlam hnonzero completion hcard oneFace positiveSelfDual twoFace
        inputs.twoFaceSelfDualCore
  let neutralFree : SixNodeCompletionNeutralFreeFixedForwardProvider
      hlam completion hcard :=
    sixNodeCompletionNeutralFreeFixedForwardProvider_of_clusterGeometry
      hlam hblock hnonzero completion hcard oneFace positiveProper selfDual
  apply
    sixNodeCompletionRootConvergenceFromBudgets_of_dynamicFaceCoefficientAndQuotient_dynamicPrimary_oneFaceTwoFace
      hlam hblock hnonzero completion hcard inputs.primary
        (SixNodeCompletionOneFaceFixedForwardProvider.toForwardProvider
          oneFace) twoFace inputs.upperDynamic inputs.lowerDynamic
  intro hneutral
  exact
    sixNodeCompletion_evenOrbit_tendsto_of_neutralFree_dynamicPrimary_fixedForward
      hlam hblock hnonzero completion hcard inputs.primary neutralFree hneutral

end SixNodeCompletionFinalDynamicResidualInputs

namespace SixNodeCompletionFinalSelectedSourceInputs

/-- One monic-quadratic division law simultaneously supplies the selected
two-face core and the direct one-face endpoint closure. -/
theorem rootBudgets_of_monicQuadratic
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    (inputs : SixNodeCompletionFinalSelectedSourceInputs
      hlam completion hcard)
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (hdivision : AnalyticFourLineMonicQuadraticDivisionLawFor ℝ) :
    SixNodeCompletionRootConvergenceFromBudgets
      hlam completion hcard := by
  let normalized : AnalyticFourLineNormalizedPrimaryFaceDivisionLaw :=
    analyticFourLineNormalizedPrimaryFaceDivisionLaw_of_monicQuadratic
      hdivision
  let reduced : AnalyticFourLineHorizontalReducedFaceDivisionLaw :=
    analyticFourLineHorizontalReducedFaceDivisionLaw_of_monicQuadratic
      hdivision
  exact
    (inputs.toFinalDynamicResidualInputs hblock normalized).rootBudgets_of_faceDivision
      hblock hnonzero reduced

end SixNodeCompletionFinalSelectedSourceInputs

/-- Global restart-three convergence at the final selected-source boundary,
with the two analytic face uses reduced to one monic-quadratic division law. -/
theorem
    restartThree_forsytheConvergence_of_finalSelectedSourceInputs_of_monicQuadratic
    (hdivision : AnalyticFourLineMonicQuadraticDivisionLawFor ℝ)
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
    ForsytheConvergenceAt 3 := by
  apply restartThree_forsytheConvergence_of_completionClosureInputs
  · intro iota _ _ lam hlam y hblock hnonzero completion hcard
    exact
      threeStepCompletion_exists_factor_and_oneSidedRigidity_of_zeroExternalUnforced
        hlam hblock hnonzero completion hcard
  · intro iota _ _ lam hlam y hblock hnonzero completion hcard
    obtain ⟨inputs⟩ := hsix lam hlam y hblock hnonzero completion hcard
    exact inputs.rootBudgets_of_monicQuadratic hblock hnonzero hdivision

end

end ProofProject
