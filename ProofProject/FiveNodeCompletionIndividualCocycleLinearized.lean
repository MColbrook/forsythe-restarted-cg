module

public import ProofProject.FiveNodeCompletionIndividualCocycleSummable
public import ProofProject.FiveNodeCompletionIndividualCocycleUniform

@[expose] public section


/-!
# Linearized individual cocycles on the actual moving pivot

The endpoint-safe completion pivot already tracks the affine specified
coordinate and has square-summable shear. Consequently the nonlinear
one-dimensional correction can be left as a summable error. The only
termwise sign estimate still required is the *linearized* multiplier
increment, after inserting the explicitly displayed derivative of the gap
correction.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Build a summably controlled cocycle witness from a linearized weight
increment and a quadratic moving-pivot correction.

This theorem discharges the root selection, tracking, and sequence budget.
Its two eventual hypotheses are finite-dimensional local statements: the
linearized weight expression is nonnegative, and the scalar correction has
its ordinary quadratic Taylor bound. -/
def fiveNodeCompletionIndividualSummableCocycleWitness_of_movingPivot_linearized
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (external : ι) (ell r desired : ℝ)
    (beta : Fin 5 → ℝ) (correction : ℝ → ℝ)
    (hcorrectionContinuous :
      ∀ t ∈ Icc ell r, ContinuousAt correction t)
    (hbetaPos : ∀ i : Fin 5,
      orderedCompletionSpectrum hlam data hcard i ∈ Icc ell r →
      orderedCompletionSpectrum hlam data hcard i ≠ desired →
      0 < beta i)
    (linear : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hlinearized : ∀ᶠ n in atTop,
      0 ≤
        (fiveNodeCompletionNormalizedWeightLogCocycle
              hlam data hcard external beta (n + 1) -
          fiveNodeCompletionNormalizedWeightLogCocycle
              hlam data hcard external beta n) + linear n)
    (hcorrection :
      let theta := fiveNodeCompletionMovingPivot hlam data hcard
      ∀ᶠ n in atTop,
        |(correction (theta (n + 1)) - correction (theta n)) - linear n| ≤
          K * (theta (n + 1) - theta n) ^ 2) :
    FiveNodeCompletionIndividualSummableCocycleWitness
      hlam data hcard external ell r desired := by
  let theta : ℕ → ℝ := fiveNodeCompletionMovingPivot hlam data hcard
  let error : ℕ → ℝ := fun n ↦
    K * (theta (n + 1) - theta n) ^ 2
  have hthetaTracks : Tendsto
      (fun n ↦ theta n -
        fiveNodeCompletionRecoveryPivot hlam data hcard
          (orderedCompletionRetraction hlam data hcard n))
      atTop (nhds 0) := by
    simpa only [theta] using
      data.fiveNodeCompletionMovingPivot_tracks
        hlam hblock hnonzero hcard
  have hthetaSq : Summable (fun n ↦
      (theta (n + 1) - theta n) ^ 2) := by
    simpa only [theta] using
      data.fiveNodeCompletionMovingPivot_step_sq_summable
        hlam hblock hcard
  have herror : Summable error := by
    simpa only [error] using hthetaSq.mul_left K
  refine
    { beta := beta
      theta := theta
      correction := correction
      theta_tracks := hthetaTracks
      correction_continuous := hcorrectionContinuous
      beta_pos_at_possible_zero := hbetaPos
      error := error
      error_summable := herror
      eventually_increment_ge_neg_error := ?_ }
  dsimp only at hcorrection
  filter_upwards [hlinearized, hcorrection] with n hlinear hcorr
  rw [fiveNodeCompletionIndividualLogCocycle_increment_eq]
  dsimp only [error]
  have hlower := neg_abs_le
    ((correction (theta (n + 1)) - correction (theta n)) - linear n)
  linarith

/-- Variant allowing the linearized normalized-weight inequality itself to
lose a summable amount.  This is useful for paying the face-normalization
logarithm separately from the collision-safe signed multiplier chart. -/
def fiveNodeCompletionIndividualSummableCocycleWitness_of_movingPivot_linearized_summableError
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (external : ι) (ell r desired : ℝ)
    (beta : Fin 5 → ℝ) (correction : ℝ → ℝ)
    (hcorrectionContinuous :
      ∀ t ∈ Icc ell r, ContinuousAt correction t)
    (hbetaPos : ∀ i : Fin 5,
      orderedCompletionSpectrum hlam data hcard i ∈ Icc ell r →
      orderedCompletionSpectrum hlam data hcard i ≠ desired →
      0 < beta i)
    (linear weightError : ℕ → ℝ)
    (hweightError : Summable weightError)
    {K : ℝ} (hK : 0 ≤ K)
    (hlinearized : ∀ᶠ n in atTop,
      -weightError n ≤
        (fiveNodeCompletionNormalizedWeightLogCocycle
              hlam data hcard external beta (n + 1) -
          fiveNodeCompletionNormalizedWeightLogCocycle
              hlam data hcard external beta n) + linear n)
    (hcorrection :
      let theta := fiveNodeCompletionMovingPivot hlam data hcard
      ∀ᶠ n in atTop,
        |(correction (theta (n + 1)) - correction (theta n)) - linear n| ≤
          K * (theta (n + 1) - theta n) ^ 2) :
    FiveNodeCompletionIndividualSummableCocycleWitness
      hlam data hcard external ell r desired := by
  let theta : ℕ → ℝ := fiveNodeCompletionMovingPivot hlam data hcard
  let rootError : ℕ → ℝ := fun n ↦
    K * (theta (n + 1) - theta n) ^ 2
  let error : ℕ → ℝ := fun n ↦ weightError n + rootError n
  have hthetaTracks : Tendsto
      (fun n ↦ theta n -
        fiveNodeCompletionRecoveryPivot hlam data hcard
          (orderedCompletionRetraction hlam data hcard n))
      atTop (nhds 0) := by
    simpa only [theta] using
      data.fiveNodeCompletionMovingPivot_tracks
        hlam hblock hnonzero hcard
  have hthetaSq : Summable (fun n ↦
      (theta (n + 1) - theta n) ^ 2) := by
    simpa only [theta] using
      data.fiveNodeCompletionMovingPivot_step_sq_summable
        hlam hblock hcard
  have hrootError : Summable rootError := by
    simpa only [rootError] using hthetaSq.mul_left K
  have herror : Summable error := by
    simpa only [error] using hweightError.add hrootError
  refine
    { beta := beta
      theta := theta
      correction := correction
      theta_tracks := hthetaTracks
      correction_continuous := hcorrectionContinuous
      beta_pos_at_possible_zero := hbetaPos
      error := error
      error_summable := herror
      eventually_increment_ge_neg_error := ?_ }
  dsimp only at hcorrection
  filter_upwards [hlinearized, hcorrection] with n hlinear hcorr
  rw [fiveNodeCompletionIndividualLogCocycle_increment_eq]
  dsimp only [error, rootError]
  have hlower := neg_abs_le
    ((correction (theta (n + 1)) - correction (theta n)) - linear n)
  linarith

end

end ProofProject
