module

public import ProofProject.SixNodeCompletionPseudoOrbitRecurrence

@[expose] public section


/-!
# Tail shifts for six-node completion factor sequences

All analytic and external-mode statements used by the completion argument are
eventual statements. This module gives the purely algebraic reindexing
once, including the structures whose fields depend on the factor sequence.
No dynamical estimate is proved here.
-/

namespace ProofProject

noncomputable section

open Filter

namespace SixNodePseudoOrbitFactorSequenceData

/-- Discard the first `N` independently chosen exact-return blocks. -/
def shift
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (N : ℕ) :
    SixNodePseudoOrbitFactorSequenceData
      lam (fun n ↦ w (N + n))
      (fun n ↦ rho (N + n)) (fun n ↦ sigma (N + n))
      (fun n ↦ rhoReturn (N + n)) (fun n ↦ sigmaReturn (N + n)) where
  block n := data.block (N + n)
  root0 n := data.root0 (N + n)
  rootReturn n := data.rootReturn (N + n)

@[simp]
theorem shift_block
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (N n : ℕ) :
    (data.shift N).block n = data.block (N + n) := rfl

@[simp]
theorem shift_lowerIncomingNormal
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (N n : ℕ) :
    (data.shift N).lowerIncomingNormal n =
      data.lowerIncomingNormal (N + n) := rfl

@[simp]
theorem shift_upperIncomingNormal
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (N n : ℕ) :
    (data.shift N).upperIncomingNormal n =
      data.upperIncomingNormal (N + n) := rfl

@[simp]
theorem shift_lowerReturnedNormal
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (N n : ℕ) :
    (data.shift N).lowerReturnedNormal n =
      data.lowerReturnedNormal (N + n) := rfl

@[simp]
theorem shift_upperReturnedNormal
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (N n : ℕ) :
    (data.shift N).upperReturnedNormal n =
      data.upperReturnedNormal (N + n) := rfl

/-- Strict intermediate roots shift with the underlying block sequence. -/
def IntermediateRootData.shift
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn}
    (intermediate : IntermediateRootData data) (N : ℕ) :
    IntermediateRootData (data.shift N) where
  rhoIntermediate n := intermediate.rhoIntermediate (N + n)
  sigmaIntermediate n := intermediate.sigmaIntermediate (N + n)
  root1 n := intermediate.root1 (N + n)

/-- Exact signed one-block increment data are stable under tail shifts. -/
def SignedCurrentReturnRootIncrements.shift
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn}
    {intermediate : IntermediateRootData data}
    (increments : SignedCurrentReturnRootIncrements data intermediate)
    (N : ℕ) :
    SignedCurrentReturnRootIncrements
      (data.shift N) (intermediate.shift N) where
  coefficientRho0 n := increments.coefficientRho0 (N + n)
  coefficientRho1 n := increments.coefficientRho1 (N + n)
  coefficientSigma0 n := increments.coefficientSigma0 (N + n)
  coefficientSigma1 n := increments.coefficientSigma1 (N + n)
  coefficientRho0_neg n := increments.coefficientRho0_neg (N + n)
  coefficientRho1_neg n := increments.coefficientRho1_neg (N + n)
  coefficientSigma0_pos n := increments.coefficientSigma0_pos (N + n)
  coefficientSigma1_pos n := increments.coefficientSigma1_pos (N + n)
  lower_currentToReturn n := increments.lower_currentToReturn (N + n)
  upper_currentToReturn n := increments.upper_currentToReturn (N + n)

/-- A nonnegative returned-normal recurrence restricts to every tail. -/
def NonnegativeReturnedNormalRecurrence.shift
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn}
    (recurrence : NonnegativeReturnedNormalRecurrence data) (N : ℕ) :
    NonnegativeReturnedNormalRecurrence (data.shift N) where
  multiplierRho n := recurrence.multiplierRho (N + n)
  multiplierSigma n := recurrence.multiplierSigma (N + n)
  forcingCoeffRho n := recurrence.forcingCoeffRho (N + n)
  forcingCoeffSigma n := recurrence.forcingCoeffSigma (N + n)
  multiplierRho_nonneg n := recurrence.multiplierRho_nonneg (N + n)
  multiplierSigma_nonneg n := recurrence.multiplierSigma_nonneg (N + n)
  forcingCoeffRho_nonneg n := recurrence.forcingCoeffRho_nonneg (N + n)
  forcingCoeffSigma_nonneg n := recurrence.forcingCoeffSigma_nonneg (N + n)
  lower_returned_recurrence n := recurrence.lower_returned_recurrence (N + n)
  upper_returned_recurrence n := recurrence.upper_returned_recurrence (N + n)

/-- The exact divided root normal form restricts to every tail. -/
def CurrentReturnRootNormalForm.shift
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn}
    (normalForm : CurrentReturnRootNormalForm data) (N : ℕ) :
    CurrentReturnRootNormalForm (data.shift N) where
  coefficientRho n := normalForm.coefficientRho (N + n)
  coefficientSigma n := normalForm.coefficientSigma (N + n)
  crossCoeffRho n := normalForm.crossCoeffRho (N + n)
  crossCoeffSigma n := normalForm.crossCoeffSigma (N + n)
  lower_currentToReturn n := normalForm.lower_currentToReturn (N + n)
  upper_currentToReturn n := normalForm.upper_currentToReturn (N + n)

/-- Absolute lower labelled-root retraction errors remain summable on a
tail, in the exact indexing used by `shift`. -/
theorem summable_shift_lowerRootCoordinateError
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (N : ℕ)
    (h : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|)) :
    Summable (fun n ↦
      |rho (N + (n + 1)) - rhoReturn (N + n)|) := by
  have htail := (summable_nat_add_iff N).2 h
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htail

/-- Upper labelled-root counterpart. -/
theorem summable_shift_upperRootCoordinateError
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (N : ℕ)
    (h : Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|)) :
    Summable (fun n ↦
      |sigma (N + (n + 1)) - sigmaReturn (N + n)|) := by
  have htail := (summable_nat_add_iff N).2 h
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htail

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
