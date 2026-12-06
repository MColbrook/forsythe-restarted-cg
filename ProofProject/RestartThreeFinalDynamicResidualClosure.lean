module

public import ProofProject.RestartThreeCompletionClosure
public import ProofProject.SixNodeCompletionAdaptedQuotientDynamicRootBudget
public import ProofProject.SixNodeCompletionDynamicSamplerClosure
public import ProofProject.SixNodeCompletionNeutralFreeActualClosure
public import ProofProject.SixNodeCompletionNeutralFreeFixedForwardAssembly
public import ProofProject.SixNodeCompletionOneFaceSelfDualEndpointJetClosure
public import ProofProject.SixNodeCompletionSelfDualFixedForward
public import ProofProject.SixNodePositiveQuadraticGcdNormalCrossingChartLaw
public import ProofProject.SixNodePositiveSelfDualCubicGcdDeterminantProvider
public import ProofProject.SixNodeSelfDualTwoFaceColonDerivativeActual

@[expose] public section


/-!
# Restart-three closure at the reduced dynamic local boundary

This file replaces the fixed-product exceptional assumptions in
`RestartThreeFinalResidualClosure` by the strictly weaker dynamic local
data. The dynamic product estimates and the exceptional
summable cocycles are then derived by the checked sequence-level machinery.

The remaining fields are therefore only the common moving-primary sampler,
the two reflected intrinsic exceptional estimates, and the tied two-face
core. All other support geometries are assembled here.
-/

namespace ProofProject

noncomputable section

open Filter

/-- Completion-local inputs after the exceptional product estimates have
been reduced to their intrinsic dynamic source data. -/
structure SixNodeCompletionFinalDynamicResidualInputs
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) : Prop where
  primary : SixNodeCompletionDynamicPrimaryTailSampler
    hlam completion hcard
      (by
        have hmono := orderedCompletionSpectrum_strictMono
          hlam completion hcard
        exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
          hmono (by decide), hmono (by decide)⟩)
  upperDynamic : SixNodeCompletionUpperFaceCoefficientAndQuotientDynamicProvider
    hlam completion hcard
  lowerDynamic : SixNodeCompletionLowerFaceCoefficientAndQuotientDynamicProvider
    hlam completion hcard
  twoFaceSelfDualCore : SixNodeCompletionTwoFaceSelfDualTwoFaceReturnCoreProvider
    hlam completion hcard

namespace SixNodeCompletionFinalDynamicResidualInputs

/-- The endpoint jets and the four reduced residual fields give the exact
card-six root budget. -/
theorem rootBudgets
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    (inputs : SixNodeCompletionFinalDynamicResidualInputs
      hlam completion hcard)
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (hjets : SixNodeOneFaceSelfDualCubicGcdEndpointJetProvider) :
    SixNodeCompletionRootConvergenceFromBudgets
      hlam completion hcard := by
  let oneFace : SixNodeCompletionOneFaceFixedForwardProvider
      hlam completion hcard :=
    sixNodeCompletionOneFaceFixedForwardProvider_of_endpointJets
      hlam hblock hnonzero completion hcard hjets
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

/-- Global restart-three convergence from the reduced dynamic local boundary.
The dynamic product estimates are conclusions, not hypotheses. -/
theorem restartThree_forsytheConvergence_of_finalDynamicResidualInputs
    (hjets : SixNodeOneFaceSelfDualCubicGcdEndpointJetProvider)
    (hsix :
      ∀ {iota : Type} [Fintype iota] [DecidableEq iota]
        (lam : iota → ℝ),
        ∀ (hlam : Function.Injective lam),
        ∀ (y : ℕ → iota → ℝ),
          (∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) →
          (∀ k i, y k i ≠ 0) →
          ∀ completion : ThreeStepCompletionData lam y,
            ∀ hcard : completion.completion.card = 6,
              Nonempty (SixNodeCompletionFinalDynamicResidualInputs
                hlam completion hcard)) :
    ForsytheConvergenceAt 3 := by
  apply restartThree_forsytheConvergence_of_completionClosureInputs
  · intro iota _ _ lam hlam y hblock hnonzero completion hcard
    exact
      threeStepCompletion_exists_factor_and_oneSidedRigidity_of_zeroExternalUnforced
        hlam hblock hnonzero completion hcard
  · intro iota _ _ lam hlam y hblock hnonzero completion hcard
    obtain ⟨inputs⟩ := hsix lam hlam y hblock hnonzero completion hcard
    exact inputs.rootBudgets hblock hnonzero hjets

end

end ProofProject
