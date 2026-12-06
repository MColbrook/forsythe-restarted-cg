module

public import ProofProject.SixNodeCompletionIncomingNormalErrors
public import ProofProject.SixNodeOrbitIncomingNormalRecurrence
public import ProofProject.SixNodePerturbedRootConvergence

@[expose] public section


/-!
# Exact normal and root recurrences for a six-node completion pseudo-orbit

Within each independently chosen canonical block, the returned normal is an
exact nonlinear function of the incoming normal.  Across two consecutive
pseudo-orbit times this exact recurrence acquires precisely the signed error
defined in `SixNodeCompletionIncomingNormalErrors`; no returned phase is
identified with the next chosen phase.

The analogous root decomposition separates the exact current-to-return
increment from the labelled-root pseudo-orbit error.  The final theorem is a
thin adapter to `sixNode_twoRoot_tendsto_of_positive_normal_form_with_summable_error`.
The one-sided barrier for the signed normal errors remains an explicit
hypothesis.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped Topology

namespace SixNodePseudoOrbitFactorSequenceData

/-- The labelled return roots factor the recovered quadratic of the actual
two-block returned weight. -/
theorem explicitRecoveredQuadratic_return_factorization
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    sixNodeExplicitRecoveredQuadratic lam
        (threeStepWeightReturn lam (w n)) =
      (Polynomial.X - Polynomial.C (rhoReturn n)) *
        (Polynomial.X - Polynomial.C (sigmaReturn n)) := by
  have hphase2 : IsSixNodeCanonicalFactorPhase lam
      (threeStepWeightReturn lam (w n)) (data.block n).phase2 := by
    simpa [threeStepWeightReturn, sixNodeCanonicalWeightOrbit] using
      (data.block n).phase2_canonical
  rw [sixNodeExplicitRecoveredQuadratic_eq_secondKind hlam hphase2]
  exact monicQuadratic_eq_of_returnedRootPair
    (data.block n).phase2.secondKind_monic (data.rootReturn n).1

/-- The affine-normal coordinate intrinsically reconstructed at the exact
returned weight is the phase-two normal of the same block. -/
theorem factorCoordinateNormal_return_eq_normal2
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    sixNodeFactorCoordinateNormal
        (sixNodeExplicitFactorCoordinates lam
          (threeStepWeightReturn lam (w n))) =
      (data.block n).normal2 := by
  have hphase2 : IsSixNodeCanonicalFactorPhase lam
      (threeStepWeightReturn lam (w n)) (data.block n).phase2 := by
    simpa [threeStepWeightReturn, sixNodeCanonicalWeightOrbit] using
      (data.block n).phase2_canonical
  have hphase3 : IsSixNodeCanonicalFactorPhase lam
      (threeStepWeightMap lam (threeStepWeightReturn lam (w n)))
      (data.block n).phase3 := by
    simpa [threeStepWeightReturn, sixNodeCanonicalWeightOrbit] using
      (data.block n).phase3_canonical
  have hexplicit : sixNodeExplicitFactorNormal lam
      (threeStepWeightReturn lam (w n)) = (data.block n).normal2 :=
    sixNodeExplicitFactorNormal_eq hlam hphase2 hphase3
      (data.block n).chain.2.2
  have hdegree : (sixNodeExplicitFactorNormal lam
      (threeStepWeightReturn lam (w n))).natDegree ≤ 1 := by
    rw [hexplicit]
    exact (data.block n).chain.2.2.1
  exact (sixNodeFactorCoordinateNormal_explicitFactorCoordinates hdegree).trans
    hexplicit

/-- Intrinsic lower moving-root normal of the actual returned weight equals
the chosen phase-two lower evaluation, with no reference to time `n + 1`. -/
theorem actualWeightMovingLowerRootNormalReturn_eq_returned
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    sixNodeActualWeightMovingLowerRootNormalReturn lam (w n) =
      data.lowerReturnedNormal n := by
  have hKreturn :=
    data.explicitRecoveredQuadratic_return_factorization
      hord.injective n
  have hroot :
      sixNodeLowerRootOfCoefficients
          (sixNodeExplicitFactorCoordinates lam
            (threeStepWeightReturn lam (w n))).2.1 = rhoReturn n := by
    apply sixNodeLowerRootOfCoefficients_eq
    · change (sixNodeExplicitRecoveredQuadratic lam
          (threeStepWeightReturn lam (w n))).coeff 0 = _
      rw [hKreturn]
      exact sixNode_factoredMonicQuadratic_coeff_zero _ _
    · change (sixNodeExplicitRecoveredQuadratic lam
          (threeStepWeightReturn lam (w n))).coeff 1 = _
      rw [hKreturn]
      exact sixNode_factoredMonicQuadratic_coeff_one _ _
    · exact (data.rootReturn n).2.1.2.trans
        (hord.2.2.1.trans (data.rootReturn n).2.2.1)
  have hnormal :=
    data.factorCoordinateNormal_return_eq_normal2 hord.injective n
  unfold sixNodeActualWeightMovingLowerRootNormalReturn
  dsimp only
  rw [hroot]
  have heval := congrArg
    (fun U : Polynomial ℝ ↦ U.eval (rhoReturn n)) hnormal
  simpa [lowerReturnedNormal, sixNodeFactorCoordinateNormal,
    sixNodeAffinePolynomialOfCoefficients,
    sixNodeAffineCoefficientEval_apply] using heval

/-- Upper-root analogue of
`actualWeightMovingLowerRootNormalReturn_eq_returned`. -/
theorem actualWeightMovingUpperRootNormalReturn_eq_returned
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    sixNodeActualWeightMovingUpperRootNormalReturn lam (w n) =
      data.upperReturnedNormal n := by
  have hKreturn :=
    data.explicitRecoveredQuadratic_return_factorization
      hord.injective n
  have hroot :
      sixNodeUpperRootOfCoefficients
          (sixNodeExplicitFactorCoordinates lam
            (threeStepWeightReturn lam (w n))).2.1 = sigmaReturn n := by
    apply sixNodeUpperRootOfCoefficients_eq
    · change (sixNodeExplicitRecoveredQuadratic lam
          (threeStepWeightReturn lam (w n))).coeff 0 = _
      rw [hKreturn]
      exact sixNode_factoredMonicQuadratic_coeff_zero _ _
    · change (sixNodeExplicitRecoveredQuadratic lam
          (threeStepWeightReturn lam (w n))).coeff 1 = _
      rw [hKreturn]
      exact sixNode_factoredMonicQuadratic_coeff_one _ _
    · exact (data.rootReturn n).2.1.2.trans
        (hord.2.2.1.trans (data.rootReturn n).2.2.1)
  have hnormal :=
    data.factorCoordinateNormal_return_eq_normal2 hord.injective n
  unfold sixNodeActualWeightMovingUpperRootNormalReturn
  dsimp only
  rw [hroot]
  have heval := congrArg
    (fun U : Polynomial ℝ ↦ U.eval (sigmaReturn n)) hnormal
  simpa [upperReturnedNormal, sixNodeFactorCoordinateNormal,
    sixNodeAffinePolynomialOfCoefficients,
    sixNodeAffineCoefficientEval_apply] using heval

/-- Pointwise cone control for the exact returned normal of each independent
canonical block.  In contrast with `SixNodeIncomingNormalConeControl`, the
conclusion is the phase-two returned normal, not the next pseudo-orbit
incoming normal. -/
structure ReturnedNormalConeControl
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) : Prop where
  lower_forward : ∀ n, 0 ≤ data.lowerIncomingNormal n →
    0 ≤ data.lowerReturnedNormal n
  upper_forward : ∀ n, 0 ≤ data.upperIncomingNormal n →
    0 ≤ data.upperReturnedNormal n
  lower_axis : ∀ n, data.upperIncomingNormal n = 0 →
    ∃ m : ℝ, 0 ≤ m ∧ data.lowerReturnedNormal n =
      m * data.lowerIncomingNormal n
  upper_axis : ∀ n, data.lowerIncomingNormal n = 0 →
    ∃ m : ℝ, 0 ≤ m ∧ data.upperReturnedNormal n =
      m * data.upperIncomingNormal n

/-- Nonnegative coefficient package for the exact within-block returned
normal recurrence. -/
structure NonnegativeReturnedNormalRecurrence
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) where
  multiplierRho : ℕ → ℝ
  multiplierSigma : ℕ → ℝ
  forcingCoeffRho : ℕ → ℝ
  forcingCoeffSigma : ℕ → ℝ
  multiplierRho_nonneg : ∀ n, 0 ≤ multiplierRho n
  multiplierSigma_nonneg : ∀ n, 0 ≤ multiplierSigma n
  forcingCoeffRho_nonneg : ∀ n, 0 ≤ forcingCoeffRho n
  forcingCoeffSigma_nonneg : ∀ n, 0 ≤ forcingCoeffSigma n
  lower_returned_recurrence : ∀ n, data.lowerReturnedNormal n =
    multiplierRho n * data.lowerIncomingNormal n +
      sixNodeUpperRootGapWeight lam (sigma n) *
        data.upperIncomingNormal n ^ 2 * forcingCoeffRho n
  upper_returned_recurrence : ∀ n, data.upperReturnedNormal n =
    multiplierSigma n * data.upperIncomingNormal n +
      sixNodeLowerRootGapWeight lam (rho n) *
        data.lowerIncomingNormal n ^ 2 * forcingCoeffSigma n

namespace ReturnedNormalConeControl

/-- The ordered-field cone decomposition produces the exact returned-normal
recurrence independently in every pseudo-orbit block. -/
theorem exists_nonnegativeReturnedNormalRecurrence
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn}
    (control : ReturnedNormalConeControl data) :
    Nonempty (NonnegativeReturnedNormalRecurrence data) := by
  have hlower : ∀ n, ∃ m q : ℝ, 0 ≤ m ∧ 0 ≤ q ∧
      data.lowerReturnedNormal n =
        m * data.lowerIncomingNormal n +
          sixNodeUpperRootGapWeight lam (sigma n) *
            data.upperIncomingNormal n ^ 2 * q := by
    intro n
    exact exists_nonnegative_linear_square_decomposition
      (sixNodeUpperRootGapWeight_pos (data.root0 n).2.2)
      (control.lower_forward n) (control.lower_axis n)
  have hupper : ∀ n, ∃ m q : ℝ, 0 ≤ m ∧ 0 ≤ q ∧
      data.upperReturnedNormal n =
        m * data.upperIncomingNormal n +
          sixNodeLowerRootGapWeight lam (rho n) *
            data.lowerIncomingNormal n ^ 2 * q := by
    intro n
    exact exists_nonnegative_linear_square_decomposition
      (sixNodeLowerRootGapWeight_pos (data.root0 n).2.1)
      (control.upper_forward n) (control.upper_axis n)
  choose multiplierRho forcingCoeffRho hMultiplierRho
    hForcingCoeffRho hrecRho using hlower
  choose multiplierSigma forcingCoeffSigma hMultiplierSigma
    hForcingCoeffSigma hrecSigma using hupper
  exact ⟨{
    multiplierRho := multiplierRho
    multiplierSigma := multiplierSigma
    forcingCoeffRho := forcingCoeffRho
    forcingCoeffSigma := forcingCoeffSigma
    multiplierRho_nonneg := hMultiplierRho
    multiplierSigma_nonneg := hMultiplierSigma
    forcingCoeffRho_nonneg := hForcingCoeffRho
    forcingCoeffSigma_nonneg := hForcingCoeffSigma
    lower_returned_recurrence := hrecRho
    upper_returned_recurrence := hrecSigma }⟩

end ReturnedNormalConeControl

namespace NonnegativeReturnedNormalRecurrence

/-- Exact lower cross-time recurrence.  The only additional term is the
signed returned-versus-next error; this is an algebraic consequence of its
definition. -/
theorem lower_crossTime_recurrence
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn}
    (recurrence : NonnegativeReturnedNormalRecurrence data) (n : ℕ) :
    data.lowerIncomingNormal (n + 1) =
      recurrence.multiplierRho n * data.lowerIncomingNormal n +
        sixNodeUpperRootGapWeight lam (sigma n) *
          data.upperIncomingNormal n ^ 2 * recurrence.forcingCoeffRho n +
        data.lowerIncomingNormalError n := by
  rw [lowerIncomingNormalError, recurrence.lower_returned_recurrence]
  ring

/-- Exact upper cross-time recurrence. -/
theorem upper_crossTime_recurrence
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn}
    (recurrence : NonnegativeReturnedNormalRecurrence data) (n : ℕ) :
    data.upperIncomingNormal (n + 1) =
      recurrence.multiplierSigma n * data.upperIncomingNormal n +
        sixNodeLowerRootGapWeight lam (rho n) *
          data.lowerIncomingNormal n ^ 2 * recurrence.forcingCoeffSigma n +
        data.upperIncomingNormalError n := by
  rw [upperIncomingNormalError, recurrence.upper_returned_recurrence]
  ring

end NonnegativeReturnedNormalRecurrence

/-- A choice of strict intermediate roots for the phase-one quadratic in
each independent canonical block.  Such roots require a separate phase-one
sign input and are therefore not silently inferred from the current/return
root fields of `SixNodePseudoOrbitFactorSequenceData`. -/
structure IntermediateRootData
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) where
  rhoIntermediate : ℕ → ℝ
  sigmaIntermediate : ℕ → ℝ
  root1 : ∀ n, IsSixNodeInteriorRootPair lam
    (data.block n).phase1.secondKind
      (rhoIntermediate n) (sigmaIntermediate n)

/-- Exact signed two-phase current-to-return root increments inside each
independent block. -/
structure SignedCurrentReturnRootIncrements
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (intermediate : IntermediateRootData data) where
  coefficientRho0 : ℕ → ℝ
  coefficientRho1 : ℕ → ℝ
  coefficientSigma0 : ℕ → ℝ
  coefficientSigma1 : ℕ → ℝ
  coefficientRho0_neg : ∀ n, coefficientRho0 n < 0
  coefficientRho1_neg : ∀ n, coefficientRho1 n < 0
  coefficientSigma0_pos : ∀ n, 0 < coefficientSigma0 n
  coefficientSigma1_pos : ∀ n, 0 < coefficientSigma1 n
  lower_currentToReturn : ∀ n, rhoReturn n - rho n =
    coefficientRho0 n * (data.block n).normal0.eval (rho n) +
      coefficientRho1 n * (data.block n).normal1.eval
        (intermediate.rhoIntermediate n)
  upper_currentToReturn : ∀ n, sigmaReturn n - sigma n =
    coefficientSigma0 n * (data.block n).normal0.eval (sigma n) +
      coefficientSigma1 n * (data.block n).normal1.eval
        (intermediate.sigmaIntermediate n)

namespace IntermediateRootData

/-- Once strict intermediate roots are supplied, factor-chain algebra
constructs all four signed coefficients and both exact current-to-return
increments. -/
theorem exists_signedCurrentReturnRootIncrements
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn}
    (intermediate : IntermediateRootData data) :
    Nonempty (SignedCurrentReturnRootIncrements data intermediate) := by
  have henergy1 (n : ℕ) : 0 < (data.block n).phase1.energy := by
    rw [(data.block n).phase1_canonical.energy_eq]
    exact sixNode_threeStepWeightEnergy_pos_of_positive hord.injective
      ((data.block n).weight_positive (1 : Fin 4))
  have henergy2 (n : ℕ) : 0 < (data.block n).phase2.energy := by
    rw [(data.block n).phase2_canonical.energy_eq]
    exact sixNode_threeStepWeightEnergy_pos_of_positive hord.injective
      ((data.block n).weight_positive (2 : Fin 4))
  have hinc (n : ℕ) :=
    (data.block n).chain.signedRootIncrements hord
      (henergy1 n) (henergy2 n) (data.root0 n)
      (intermediate.root1 n) (data.rootReturn n)
  choose coefficientRho0 coefficientRho1 coefficientSigma0
    coefficientSigma1 hRho0 hRho1 hSigma0 hSigma1 hLower hUpper
      using hinc
  exact ⟨{
    coefficientRho0 := coefficientRho0
    coefficientRho1 := coefficientRho1
    coefficientSigma0 := coefficientSigma0
    coefficientSigma1 := coefficientSigma1
    coefficientRho0_neg := hRho0
    coefficientRho1_neg := hRho1
    coefficientSigma0_pos := hSigma0
    coefficientSigma1_pos := hSigma1
    lower_currentToReturn := hLower
    upper_currentToReturn := hUpper }⟩

end IntermediateRootData

/-- Signed lower labelled-root error between the exact return and the next
pseudo-orbit state. -/
def lowerRootCoordinateError
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (_data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (n : ℕ) : ℝ :=
  rho (n + 1) - rhoReturn n

/-- Upper labelled-root analogue of `lowerRootCoordinateError`. -/
def upperRootCoordinateError
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (_data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (n : ℕ) : ℝ :=
  sigma (n + 1) - sigmaReturn n

namespace SignedCurrentReturnRootIncrements

/-- Exact lower cross-time root increment: within-block signed increment
plus the labelled-root pseudo-orbit error. -/
theorem lower_crossTime_decomposition
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn}
    {intermediate : IntermediateRootData data}
    (increments : SignedCurrentReturnRootIncrements data intermediate)
    (n : ℕ) :
    rho (n + 1) - rho n =
      increments.coefficientRho0 n *
          (data.block n).normal0.eval (rho n) +
        increments.coefficientRho1 n *
          (data.block n).normal1.eval (intermediate.rhoIntermediate n) +
        data.lowerRootCoordinateError n := by
  have h := increments.lower_currentToReturn n
  unfold lowerRootCoordinateError
  linarith

/-- Exact upper cross-time root increment. -/
theorem upper_crossTime_decomposition
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn}
    {intermediate : IntermediateRootData data}
    (increments : SignedCurrentReturnRootIncrements data intermediate)
    (n : ℕ) :
    sigma (n + 1) - sigma n =
      increments.coefficientSigma0 n *
          (data.block n).normal0.eval (sigma n) +
        increments.coefficientSigma1 n *
          (data.block n).normal1.eval (intermediate.sigmaIntermediate n) +
        data.upperRootCoordinateError n := by
  have h := increments.upper_currentToReturn n
  unfold upperRootCoordinateError
  linarith

end SignedCurrentReturnRootIncrements

/-- The exact divided current-to-return root normal form required by the
perturbed convergence theorem.  This isolates the still-analytic Taylor and
boundary-division input from the already formalized pseudo-orbit algebra. -/
structure CurrentReturnRootNormalForm
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) where
  coefficientRho : ℕ → ℝ
  coefficientSigma : ℕ → ℝ
  crossCoeffRho : ℕ → ℝ
  crossCoeffSigma : ℕ → ℝ
  lower_currentToReturn : ∀ n, rhoReturn n - rho n =
    sixNodeLowerRootGapWeight lam (rho n) * coefficientRho n *
        data.lowerIncomingNormal n +
      sixNodeLowerRootGapWeight lam (rho n) *
        sixNodeUpperRootGapWeight lam (sigma n) *
        data.upperIncomingNormal n ^ 2 * crossCoeffRho n
  upper_currentToReturn : ∀ n, sigmaReturn n - sigma n =
    sixNodeUpperRootGapWeight lam (sigma n) * coefficientSigma n *
        data.upperIncomingNormal n +
      sixNodeUpperRootGapWeight lam (sigma n) *
        sixNodeLowerRootGapWeight lam (rho n) *
        data.lowerIncomingNormal n ^ 2 * crossCoeffSigma n

namespace CurrentReturnRootNormalForm

/-- Add the lower labelled-root pseudo-orbit error to an exact
current-to-return normal form. -/
theorem lower_crossTime_decomposition
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn}
    (normalForm : CurrentReturnRootNormalForm data) (n : ℕ) :
    rho (n + 1) - rho n =
      sixNodeLowerRootGapWeight lam (rho n) * normalForm.coefficientRho n *
          data.lowerIncomingNormal n +
        sixNodeLowerRootGapWeight lam (rho n) *
          sixNodeUpperRootGapWeight lam (sigma n) *
          data.upperIncomingNormal n ^ 2 * normalForm.crossCoeffRho n +
        data.lowerRootCoordinateError n := by
  have h := normalForm.lower_currentToReturn n
  unfold lowerRootCoordinateError
  linarith

/-- Upper-root analogue. -/
theorem upper_crossTime_decomposition
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn}
    (normalForm : CurrentReturnRootNormalForm data) (n : ℕ) :
    sigma (n + 1) - sigma n =
      sixNodeUpperRootGapWeight lam (sigma n) * normalForm.coefficientSigma n *
          data.upperIncomingNormal n +
        sixNodeUpperRootGapWeight lam (sigma n) *
          sixNodeLowerRootGapWeight lam (rho n) *
          data.lowerIncomingNormal n ^ 2 * normalForm.crossCoeffSigma n +
        data.upperRootCoordinateError n := by
  have h := normalForm.upper_currentToReturn n
  unfold upperRootCoordinateError
  linarith

end CurrentReturnRootNormalForm

/-- Direct pseudo-orbit adapter to
`sixNode_twoRoot_tendsto_of_positive_normal_form_with_summable_error`.

The two external barrier hypotheses are stated in their sharp intrinsic
form: if the current incoming normal is nonnegative, the summable signed
cross-time error must not push the next incoming normal below zero.  No
uniform barrier is inferred here. -/
theorem roots_tendsto_of_currentReturnRootNormalForm_and_externalBarrier
    {lam : Fin 6 → ℝ}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (recurrence : NonnegativeReturnedNormalRecurrence data)
    (normalForm : CurrentReturnRootNormalForm data)
    {N : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hbarrierRho : ∀ n, N ≤ n → 0 ≤ data.lowerIncomingNormal n →
      -data.lowerReturnedNormal n ≤ data.lowerIncomingNormalError n)
    (hbarrierSigma : ∀ n, N ≤ n → 0 ≤ data.upperIncomingNormal n →
      -data.upperReturnedNormal n ≤ data.upperIncomingNormalError n)
    (hweightedRho : Summable (fun n ↦
      sixNodeLowerRootGapWeight lam (rho n) *
        data.lowerIncomingNormal n ^ 2))
    (hweightedSigma : Summable (fun n ↦
      sixNodeUpperRootGapWeight lam (sigma n) *
        data.upperIncomingNormal n ^ 2))
    (hCoefficientRho : ∀ n, N ≤ n → normalForm.coefficientRho n ≤ 0)
    (hCoefficientSigma : ∀ n, N ≤ n → 0 ≤ normalForm.coefficientSigma n)
    (hCrossCoeffRho : ∀ n,
      |sixNodeLowerRootGapWeight lam (rho n) *
        normalForm.crossCoeffRho n| ≤ C)
    (hCrossCoeffSigma : ∀ n,
      |sixNodeUpperRootGapWeight lam (sigma n) *
        normalForm.crossCoeffSigma n| ≤ C)
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|))
    (hrootSigma : Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|)) :
    Summable (fun n ↦ |rho (n + 1) - rho n|) ∧
      Summable (fun n ↦ |sigma (n + 1) - sigma n|) ∧
      (∃ rhoStar : ℝ, Tendsto rho atTop (nhds rhoStar)) ∧
      ∃ sigmaStar : ℝ, Tendsto sigma atTop (nhds sigmaStar) := by
  let dRho : ℕ → ℝ := fun n ↦ sixNodeLowerRootGapWeight lam (rho n)
  let dSigma : ℕ → ℝ := fun n ↦ sixNodeUpperRootGapWeight lam (sigma n)
  let errorRho : ℕ → ℝ := fun n ↦ data.lowerRootCoordinateError n
  let errorSigma : ℕ → ℝ := fun n ↦ data.upperRootCoordinateError n
  let external : ℕ → ℝ := fun n ↦ |errorRho n| + |errorSigma n|
  let C' : ℝ := max 1 C
  have hrhoClosed (n : ℕ) : rho n ∈ Icc (lam 1) (lam 2) :=
    ⟨(data.root0 n).2.1.1.le, (data.root0 n).2.1.2.le⟩
  have hsigmaClosed (n : ℕ) : sigma n ∈ Icc (lam 3) (lam 4) :=
    ⟨(data.root0 n).2.2.1.le, (data.root0 n).2.2.2.le⟩
  have hdRho (n : ℕ) : 0 ≤ dRho n :=
    sixNodeLowerRootGapWeight_nonneg (hrhoClosed n)
  have hdSigma (n : ℕ) : 0 ≤ dSigma n :=
    sixNodeUpperRootGapWeight_nonneg (hsigmaClosed n)
  have hrhoBelow : BddBelow (Set.range rho) := by
    refine ⟨lam 1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hrhoClosed n).1
  have hrhoAbove : BddAbove (Set.range rho) := by
    refine ⟨lam 2, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hrhoClosed n).2
  have hsigmaBelow : BddBelow (Set.range sigma) := by
    refine ⟨lam 3, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hsigmaClosed n).1
  have hsigmaAbove : BddAbove (Set.range sigma) := by
    refine ⟨lam 4, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hsigmaClosed n).2
  have hExternalNonneg (n : ℕ) : 0 ≤ external n :=
    add_nonneg (abs_nonneg _) (abs_nonneg _)
  have herrorRhoSummable : Summable (fun n ↦ |errorRho n|) := by
    simpa [errorRho, lowerRootCoordinateError] using hrootRho
  have herrorSigmaSummable : Summable (fun n ↦ |errorSigma n|) := by
    simpa [errorSigma, upperRootCoordinateError] using hrootSigma
  have hExternalSummable : Summable external := by
    exact herrorRhoSummable.add herrorSigmaSummable
  have hC' : 0 ≤ C' := hC.trans (le_max_right 1 C)
  apply sixNode_twoRoot_tendsto_of_positive_normal_form_with_summable_error
      (rho := rho) (sigma := sigma)
      (zRho := data.lowerIncomingNormal)
      (zSigma := data.upperIncomingNormal)
      (dRho := dRho) (dSigma := dSigma)
      (multiplierRho := recurrence.multiplierRho)
      (multiplierSigma := recurrence.multiplierSigma)
      (forcingCoeffRho := recurrence.forcingCoeffRho)
      (forcingCoeffSigma := recurrence.forcingCoeffSigma)
      (xiRho := data.lowerIncomingNormalError)
      (xiSigma := data.upperIncomingNormalError)
      (coefficientRho := normalForm.coefficientRho)
      (coefficientSigma := normalForm.coefficientSigma)
      (crossCoeffRho := normalForm.crossCoeffRho)
      (crossCoeffSigma := normalForm.crossCoeffSigma)
      (errorRho := errorRho) (errorSigma := errorSigma)
      (external := external) (N := N) (C := C')
      hC' hrhoBelow hrhoAbove hsigmaBelow hsigmaAbove
      hdRho hdSigma hExternalNonneg hExternalSummable
      recurrence.multiplierRho_nonneg recurrence.multiplierSigma_nonneg
      recurrence.forcingCoeffRho_nonneg recurrence.forcingCoeffSigma_nonneg
  · intro n
    simpa [dSigma] using recurrence.lower_crossTime_recurrence n
  · intro n
    simpa [dRho] using recurrence.upper_crossTime_recurrence n
  · intro n hn hz
    have h := hbarrierRho n hn hz
    rw [recurrence.lower_returned_recurrence] at h
    simpa [dSigma] using h
  · intro n hn hz
    have h := hbarrierSigma n hn hz
    rw [recurrence.upper_returned_recurrence] at h
    simpa [dRho] using h
  · exact hweightedRho
  · exact hweightedSigma
  · exact hCoefficientRho
  · exact hCoefficientSigma
  · intro n
    exact (hCrossCoeffRho n).trans (le_max_right 1 C)
  · intro n
    exact (hCrossCoeffSigma n).trans (le_max_right 1 C)
  · intro n
    have hfirst : |errorRho n| ≤ external n :=
      le_add_of_nonneg_right (abs_nonneg _)
    have hscale : external n ≤ C' * external n := by
      have := mul_le_mul_of_nonneg_right (le_max_left 1 C)
        (hExternalNonneg n)
      simpa using this
    exact hfirst.trans hscale
  · intro n
    have hfirst : |errorSigma n| ≤ external n :=
      le_add_of_nonneg_left (abs_nonneg _)
    have hscale : external n ≤ C' * external n := by
      have := mul_le_mul_of_nonneg_right (le_max_left 1 C)
        (hExternalNonneg n)
      simpa using this
    exact hfirst.trans hscale
  · intro n
    simpa [dRho, dSigma, errorRho] using
      normalForm.lower_crossTime_decomposition n
  · intro n
    simpa [dRho, dSigma, errorSigma] using
      normalForm.upper_crossTime_decomposition n

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
