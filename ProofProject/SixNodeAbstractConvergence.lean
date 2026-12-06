module

public import ProofProject.RobustOneCrossing

@[expose] public section


/-!
# Abstract convergence of the two separated six-node root parameters

This is the sequence-theoretic endpoint of the clean six-node calculation.
The normal returns have a positive one-crossing form, while each root drifts
in its own normal direction plus a cross term controlled by the other
weighted square budget.  All analytic work is thereby isolated in the
displayed recurrence hypotheses.
-/

namespace ProofProject

noncomputable section

open Filter Set

/-- The source's six-node root-normal form implies finite total variation of
both second-kind roots. -/
theorem sixNode_twoRoot_tendsto_of_positive_normal_form
    {rho sigma zRho zSigma dRho dSigma
      multiplierRho multiplierSigma forcingCoeffRho forcingCoeffSigma
      coefficientRho coefficientSigma crossCoeffRho crossCoeffSigma : ℕ → ℝ}
    {C : ℝ}
    (hC : 0 ≤ C)
    (hrhoBelow : BddBelow (Set.range rho))
    (hrhoAbove : BddAbove (Set.range rho))
    (hsigmaBelow : BddBelow (Set.range sigma))
    (hsigmaAbove : BddAbove (Set.range sigma))
    (hdRho : ∀ n, 0 ≤ dRho n)
    (hdSigma : ∀ n, 0 ≤ dSigma n)
    (hMultiplierRho : ∀ n, 0 ≤ multiplierRho n)
    (hMultiplierSigma : ∀ n, 0 ≤ multiplierSigma n)
    (hForcingCoeffRho : ∀ n, 0 ≤ forcingCoeffRho n)
    (hForcingCoeffSigma : ∀ n, 0 ≤ forcingCoeffSigma n)
    (hrecRho : ∀ n,
      zRho (n + 1) = multiplierRho n * zRho n +
        dSigma n * zSigma n ^ 2 * forcingCoeffRho n)
    (hrecSigma : ∀ n,
      zSigma (n + 1) = multiplierSigma n * zSigma n +
        dRho n * zRho n ^ 2 * forcingCoeffSigma n)
    (hweightedRho : Summable (fun n ↦ dRho n * zRho n ^ 2))
    (hweightedSigma : Summable (fun n ↦ dSigma n * zSigma n ^ 2))
    (hCoefficientRho : ∀ n, coefficientRho n ≤ 0)
    (hCoefficientSigma : ∀ n, 0 ≤ coefficientSigma n)
    (hCrossCoeffRho : ∀ n, |dRho n * crossCoeffRho n| ≤ C)
    (hCrossCoeffSigma : ∀ n, |dSigma n * crossCoeffSigma n| ≤ C)
    (hstepRho : ∀ n, rho (n + 1) - rho n =
      dRho n * coefficientRho n * zRho n +
        dRho n * dSigma n * zSigma n ^ 2 * crossCoeffRho n)
    (hstepSigma : ∀ n, sigma (n + 1) - sigma n =
      dSigma n * coefficientSigma n * zSigma n +
        dSigma n * dRho n * zRho n ^ 2 * crossCoeffSigma n) :
    Summable (fun n ↦ |rho (n + 1) - rho n|) ∧
      Summable (fun n ↦ |sigma (n + 1) - sigma n|) ∧
      (∃ rhoStar : ℝ, Tendsto rho atTop (nhds rhoStar)) ∧
      ∃ sigmaStar : ℝ, Tendsto sigma atTop (nhds sigmaStar) := by
  let forcingRho : ℕ → ℝ := fun n ↦
    dSigma n * zSigma n ^ 2 * forcingCoeffRho n
  let forcingSigma : ℕ → ℝ := fun n ↦
    dRho n * zRho n ^ 2 * forcingCoeffSigma n
  let rootCoefficientRho : ℕ → ℝ := fun n ↦
    dRho n * coefficientRho n
  let rootCoefficientSigma : ℕ → ℝ := fun n ↦
    dSigma n * coefficientSigma n
  let crossRho : ℕ → ℝ := fun n ↦
    dRho n * dSigma n * zSigma n ^ 2 * crossCoeffRho n
  let crossSigma : ℕ → ℝ := fun n ↦
    dSigma n * dRho n * zRho n ^ 2 * crossCoeffSigma n
  have hforcingRho (n : ℕ) : 0 ≤ forcingRho n := by
    dsimp [forcingRho]
    exact mul_nonneg
      (mul_nonneg (hdSigma n) (sq_nonneg _)) (hForcingCoeffRho n)
  have hforcingSigma (n : ℕ) : 0 ≤ forcingSigma n := by
    dsimp [forcingSigma]
    exact mul_nonneg
      (mul_nonneg (hdRho n) (sq_nonneg _)) (hForcingCoeffSigma n)
  have hbarrierRho (n : ℕ) (_hn : 0 ≤ n) (hz : 0 ≤ zRho n) :
      -(multiplierRho n * zRho n + forcingRho n) ≤ 0 := by
    have hm := mul_nonneg (hMultiplierRho n) hz
    linarith [hforcingRho n]
  have hbarrierSigma (n : ℕ) (_hn : 0 ≤ n) (hz : 0 ≤ zSigma n) :
      -(multiplierSigma n * zSigma n + forcingSigma n) ≤ 0 := by
    have hm := mul_nonneg (hMultiplierSigma n) hz
    linarith [hforcingSigma n]
  have hcrossRho (n : ℕ) :
      |crossRho n| ≤ C * (dSigma n * zSigma n ^ 2) := by
    have hbudget : 0 ≤ dSigma n * zSigma n ^ 2 :=
      mul_nonneg (hdSigma n) (sq_nonneg _)
    calc
      |crossRho n| =
          |(dRho n * crossCoeffRho n) *
            (dSigma n * zSigma n ^ 2)| := by
        congr 1
        dsimp [crossRho]
        ring
      _ = |dRho n * crossCoeffRho n| *
          (dSigma n * zSigma n ^ 2) := by
        rw [abs_mul, abs_of_nonneg hbudget]
      _ ≤ C * (dSigma n * zSigma n ^ 2) :=
        mul_le_mul_of_nonneg_right (hCrossCoeffRho n) hbudget
  have hcrossSigma (n : ℕ) :
      |crossSigma n| ≤ C * (dRho n * zRho n ^ 2) := by
    have hbudget : 0 ≤ dRho n * zRho n ^ 2 :=
      mul_nonneg (hdRho n) (sq_nonneg _)
    calc
      |crossSigma n| =
          |(dSigma n * crossCoeffSigma n) *
            (dRho n * zRho n ^ 2)| := by
        congr 1
        dsimp [crossSigma]
        ring
      _ = |dSigma n * crossCoeffSigma n| *
          (dRho n * zRho n ^ 2) := by
        rw [abs_mul, abs_of_nonneg hbudget]
      _ ≤ C * (dRho n * zRho n ^ 2) :=
        mul_le_mul_of_nonneg_right (hCrossCoeffSigma n) hbudget
  apply robust_twoRoot_finiteVariation
      (N := 0) (C := C)
      (multiplierRho := multiplierRho)
      (multiplierSigma := multiplierSigma)
      (forcingRho := forcingRho) (forcingSigma := forcingSigma)
      (xiRho := fun _ ↦ 0) (xiSigma := fun _ ↦ 0)
      (coefficientRho := rootCoefficientRho)
      (coefficientSigma := rootCoefficientSigma)
      (crossRho := crossRho) (crossSigma := crossSigma)
      (errorRho := fun _ ↦ 0) (errorSigma := fun _ ↦ 0)
      (external := fun _ ↦ 0)
      hC hrhoBelow hrhoAbove hsigmaBelow hsigmaAbove
  · intro n
    simpa [forcingRho] using hrecRho n
  · intro n
    simpa [forcingSigma] using hrecSigma n
  · exact hbarrierRho
  · exact hbarrierSigma
  · exact hdRho
  · exact hdSigma
  · intro n
    exact le_rfl
  · exact hweightedRho
  · exact hweightedSigma
  · simpa using (summable_zero : Summable (fun _ : ℕ ↦ (0 : ℝ)))
  · exact hcrossRho
  · exact hcrossSigma
  · intro n
    simp
  · intro n
    simp
  · intro n
    simpa [rootCoefficientRho, crossRho] using hstepRho n
  · intro n
    simpa [rootCoefficientSigma, crossSigma] using hstepSigma n
  · intro n _hn
    exact mul_nonpos_of_nonneg_of_nonpos (hdRho n) (hCoefficientRho n)
  · intro n _hn
    exact mul_nonneg (hdSigma n) (hCoefficientSigma n)

end

end ProofProject
