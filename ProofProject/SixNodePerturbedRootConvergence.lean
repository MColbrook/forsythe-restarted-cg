module

public import ProofProject.SixNodeRootNormalBudget
public import ProofProject.RobustOneCrossing

@[expose] public section


/-!
# Six-node root convergence with a summable face-pseudoorbit error

The completion-face sequence in the global restart-three reduction is a
summably perturbed two-block orbit, rather than an exact orbit.  This file
packages the sequence-theoretic endpoint needed to use the local six-node
normal form in that setting.  The intrinsic cross terms are paid for by the
weighted root-normal budget, while both root-coordinate defects are paid for
by one common summable external budget.

No analytic estimate is assumed implicitly: preservation of the selected
normal half-lines remains an explicit one-sided barrier hypothesis.
-/

namespace ProofProject

noncomputable section

open Filter Set

/-- The positive six-node normal form remains convergent after adding a
summable perturbation to both root increments and to both returned normals.

This is the perturbed counterpart of
`sixNode_twoRoot_tendsto_of_positive_normal_form`. -/
theorem sixNode_twoRoot_tendsto_of_positive_normal_form_with_summable_error
    {rho sigma zRho zSigma dRho dSigma
      multiplierRho multiplierSigma forcingCoeffRho forcingCoeffSigma
      xiRho xiSigma coefficientRho coefficientSigma
      crossCoeffRho crossCoeffSigma errorRho errorSigma external :
        ℕ → ℝ}
    {N : ℕ} {C : ℝ}
    (hC : 0 ≤ C)
    (hrhoBelow : BddBelow (Set.range rho))
    (hrhoAbove : BddAbove (Set.range rho))
    (hsigmaBelow : BddBelow (Set.range sigma))
    (hsigmaAbove : BddAbove (Set.range sigma))
    (hdRho : ∀ n, 0 ≤ dRho n)
    (hdSigma : ∀ n, 0 ≤ dSigma n)
    (hexternal : ∀ n, 0 ≤ external n)
    (hexternalSummable : Summable external)
    (hMultiplierRho : ∀ n, 0 ≤ multiplierRho n)
    (hMultiplierSigma : ∀ n, 0 ≤ multiplierSigma n)
    (hForcingCoeffRho : ∀ n, 0 ≤ forcingCoeffRho n)
    (hForcingCoeffSigma : ∀ n, 0 ≤ forcingCoeffSigma n)
    (hrecRho : ∀ n,
      zRho (n + 1) = multiplierRho n * zRho n +
        dSigma n * zSigma n ^ 2 * forcingCoeffRho n + xiRho n)
    (hrecSigma : ∀ n,
      zSigma (n + 1) = multiplierSigma n * zSigma n +
        dRho n * zRho n ^ 2 * forcingCoeffSigma n + xiSigma n)
    (hbarrierRho : ∀ n, N ≤ n → 0 ≤ zRho n →
      -(multiplierRho n * zRho n +
          dSigma n * zSigma n ^ 2 * forcingCoeffRho n) ≤ xiRho n)
    (hbarrierSigma : ∀ n, N ≤ n → 0 ≤ zSigma n →
      -(multiplierSigma n * zSigma n +
          dRho n * zRho n ^ 2 * forcingCoeffSigma n) ≤ xiSigma n)
    (hweightedRho : Summable (fun n ↦ dRho n * zRho n ^ 2))
    (hweightedSigma : Summable (fun n ↦ dSigma n * zSigma n ^ 2))
    (hCoefficientRho : ∀ n, N ≤ n → coefficientRho n ≤ 0)
    (hCoefficientSigma : ∀ n, N ≤ n → 0 ≤ coefficientSigma n)
    (hCrossCoeffRho : ∀ n, |dRho n * crossCoeffRho n| ≤ C)
    (hCrossCoeffSigma : ∀ n, |dSigma n * crossCoeffSigma n| ≤ C)
    (herrorRho : ∀ n, |errorRho n| ≤ C * external n)
    (herrorSigma : ∀ n, |errorSigma n| ≤ C * external n)
    (hstepRho : ∀ n, rho (n + 1) - rho n =
      dRho n * coefficientRho n * zRho n +
        dRho n * dSigma n * zSigma n ^ 2 * crossCoeffRho n +
        errorRho n)
    (hstepSigma : ∀ n, sigma (n + 1) - sigma n =
      dSigma n * coefficientSigma n * zSigma n +
        dSigma n * dRho n * zRho n ^ 2 * crossCoeffSigma n +
        errorSigma n) :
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
      (N := N) (C := C)
      (forcingRho := forcingRho) (forcingSigma := forcingSigma)
      (coefficientRho := rootCoefficientRho)
      (coefficientSigma := rootCoefficientSigma)
      (crossRho := crossRho) (crossSigma := crossSigma)
      hC hrhoBelow hrhoAbove hsigmaBelow hsigmaAbove
  · intro n
    simpa [forcingRho, add_assoc] using hrecRho n
  · intro n
    simpa [forcingSigma, add_assoc] using hrecSigma n
  · intro n hn hz
    simpa [forcingRho] using hbarrierRho n hn hz
  · intro n hn hz
    simpa [forcingSigma] using hbarrierSigma n hn hz
  · exact hdRho
  · exact hdSigma
  · exact hexternal
  · exact hweightedRho
  · exact hweightedSigma
  · exact hexternalSummable
  · exact hcrossRho
  · exact hcrossSigma
  · exact herrorRho
  · exact herrorSigma
  · intro n
    simpa [rootCoefficientRho, crossRho, add_assoc] using hstepRho n
  · intro n
    simpa [rootCoefficientSigma, crossSigma, add_assoc] using hstepSigma n
  · intro n hn
    exact mul_nonpos_of_nonneg_of_nonpos (hdRho n)
      (hCoefficientRho n hn)
  · intro n hn
    exact mul_nonneg (hdSigma n) (hCoefficientSigma n hn)

/-- Chord-budget form of the perturbed convergence theorem.  A single
coercive summable scalar budget supplies both weighted normal series. -/
theorem sixNode_twoRoot_tendsto_of_positive_normal_form_with_chordBudget
    {rho sigma zRho zSigma dRho dSigma chord
      multiplierRho multiplierSigma forcingCoeffRho forcingCoeffSigma
      xiRho xiSigma coefficientRho coefficientSigma
      crossCoeffRho crossCoeffSigma errorRho errorSigma external :
        ℕ → ℝ}
    {N : ℕ} {c C : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C)
    (hrhoBelow : BddBelow (Set.range rho))
    (hrhoAbove : BddAbove (Set.range rho))
    (hsigmaBelow : BddBelow (Set.range sigma))
    (hsigmaAbove : BddAbove (Set.range sigma))
    (hdRho : ∀ n, 0 ≤ dRho n)
    (hdSigma : ∀ n, 0 ≤ dSigma n)
    (hchord : Summable chord)
    (hcoercive : ∀ n,
      c * (dRho n * zRho n ^ 2 + dSigma n * zSigma n ^ 2) ≤ chord n)
    (hexternal : ∀ n, 0 ≤ external n)
    (hexternalSummable : Summable external)
    (hMultiplierRho : ∀ n, 0 ≤ multiplierRho n)
    (hMultiplierSigma : ∀ n, 0 ≤ multiplierSigma n)
    (hForcingCoeffRho : ∀ n, 0 ≤ forcingCoeffRho n)
    (hForcingCoeffSigma : ∀ n, 0 ≤ forcingCoeffSigma n)
    (hrecRho : ∀ n,
      zRho (n + 1) = multiplierRho n * zRho n +
        dSigma n * zSigma n ^ 2 * forcingCoeffRho n + xiRho n)
    (hrecSigma : ∀ n,
      zSigma (n + 1) = multiplierSigma n * zSigma n +
        dRho n * zRho n ^ 2 * forcingCoeffSigma n + xiSigma n)
    (hbarrierRho : ∀ n, N ≤ n → 0 ≤ zRho n →
      -(multiplierRho n * zRho n +
          dSigma n * zSigma n ^ 2 * forcingCoeffRho n) ≤ xiRho n)
    (hbarrierSigma : ∀ n, N ≤ n → 0 ≤ zSigma n →
      -(multiplierSigma n * zSigma n +
          dRho n * zRho n ^ 2 * forcingCoeffSigma n) ≤ xiSigma n)
    (hCoefficientRho : ∀ n, N ≤ n → coefficientRho n ≤ 0)
    (hCoefficientSigma : ∀ n, N ≤ n → 0 ≤ coefficientSigma n)
    (hCrossCoeffRho : ∀ n, |dRho n * crossCoeffRho n| ≤ C)
    (hCrossCoeffSigma : ∀ n, |dSigma n * crossCoeffSigma n| ≤ C)
    (herrorRho : ∀ n, |errorRho n| ≤ C * external n)
    (herrorSigma : ∀ n, |errorSigma n| ≤ C * external n)
    (hstepRho : ∀ n, rho (n + 1) - rho n =
      dRho n * coefficientRho n * zRho n +
        dRho n * dSigma n * zSigma n ^ 2 * crossCoeffRho n +
        errorRho n)
    (hstepSigma : ∀ n, sigma (n + 1) - sigma n =
      dSigma n * coefficientSigma n * zSigma n +
        dSigma n * dRho n * zRho n ^ 2 * crossCoeffSigma n +
        errorSigma n) :
    Summable (fun n ↦ |rho (n + 1) - rho n|) ∧
      Summable (fun n ↦ |sigma (n + 1) - sigma n|) ∧
      (∃ rhoStar : ℝ, Tendsto rho atTop (nhds rhoStar)) ∧
      ∃ sigmaStar : ℝ, Tendsto sigma atTop (nhds sigmaStar) := by
  have hweightedSum : Summable (fun n ↦
      dRho n * zRho n ^ 2 + dSigma n * zSigma n ^ 2) := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ add_nonneg
        (mul_nonneg (hdRho n) (sq_nonneg _))
        (mul_nonneg (hdSigma n) (sq_nonneg _))) (fun n ↦ ?_)
      (hchord.mul_left (1 / c))
    calc
      dRho n * zRho n ^ 2 + dSigma n * zSigma n ^ 2 ≤
          chord n / c := (le_div_iff₀ hc).2 (by
            simpa [mul_comm] using hcoercive n)
      _ = (1 / c) * chord n := by ring
  have hweightedRho : Summable (fun n ↦ dRho n * zRho n ^ 2) := by
    exact Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (hdRho n) (sq_nonneg _))
      (fun n ↦ le_add_of_nonneg_right
        (mul_nonneg (hdSigma n) (sq_nonneg _))) hweightedSum
  have hweightedSigma : Summable (fun n ↦ dSigma n * zSigma n ^ 2) := by
    exact Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (hdSigma n) (sq_nonneg _))
      (fun n ↦ le_add_of_nonneg_left
        (mul_nonneg (hdRho n) (sq_nonneg _))) hweightedSum
  exact sixNode_twoRoot_tendsto_of_positive_normal_form_with_summable_error
    hC hrhoBelow hrhoAbove hsigmaBelow hsigmaAbove hdRho hdSigma
      hexternal hexternalSummable hMultiplierRho hMultiplierSigma
      hForcingCoeffRho hForcingCoeffSigma hrecRho hrecSigma
      hbarrierRho hbarrierSigma hweightedRho hweightedSigma
      hCoefficientRho hCoefficientSigma hCrossCoeffRho hCrossCoeffSigma
      herrorRho herrorSigma hstepRho hstepSigma

end

end ProofProject
