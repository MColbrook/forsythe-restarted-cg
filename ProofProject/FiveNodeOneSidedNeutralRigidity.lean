module

public import ProofProject.FiveNodePositiveOmegaReduction

@[expose] public section


/-!
# One-sided neutral modes for five-node orbits

The transverse bound on the exact orbit and the sign of the pivot drift
exclude persistent neutral mass on one side of the pivot.
-/

namespace ProofProject

noncomputable section

open Filter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Eventual orientation of the exact face-return pivot drift for the
unshifted ordered completion retraction.  This is strictly smaller than
`FiveNodeCompletionExactPivotDriftEventuallyOriented`, whose definition asks
for the same conclusion separately after every finite shift. -/
def FiveNodeCompletionExactPivotDriftEventuallyOrientedAtZero
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) : Prop :=
  let v : ℕ → ι → ℝ := fun n ↦
    faceRetraction data.completion (spectralWeight (y (2 * n)))
  let drift : ℕ → ℝ := fun n ↦
    fiveNodeCompletionAmbientRecoveryPivot hlam data hcard
        (threeStepWeightReturn lam (v n)) -
      fiveNodeCompletionAmbientRecoveryPivot hlam data hcard (v n)
  (∀ᶠ n in atTop, 0 ≤ drift n) ∨
    (∀ᶠ n in atTop, drift n ≤ 0)

/-- Orientation at the original origin automatically holds on every shifted
tail. -/
theorem fiveNodeCompletion_exactPivotDriftEventuallyOriented_of_atZero
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (horiented :
      FiveNodeCompletionExactPivotDriftEventuallyOrientedAtZero
        hlam data hcard) :
    FiveNodeCompletionExactPivotDriftEventuallyOriented
      hlam data hcard := by
  let v : ℕ → ι → ℝ := fun n ↦
    faceRetraction data.completion (spectralWeight (y (2 * n)))
  let drift : ℕ → ℝ := fun n ↦
    fiveNodeCompletionAmbientRecoveryPivot hlam data hcard
        (threeStepWeightReturn lam (v n)) -
      fiveNodeCompletionAmbientRecoveryPivot hlam data hcard (v n)
  have hzero :
      (∀ᶠ n in atTop, 0 ≤ drift n) ∨
        (∀ᶠ n in atTop, drift n ≤ 0) := by
    simpa only [FiveNodeCompletionExactPivotDriftEventuallyOrientedAtZero,
      v, drift] using horiented
  intro N
  dsimp only
  rcases hzero with hpos | hneg
  · left
    have hshift := (tendsto_add_atTop_nat N).eventually hpos
    simpa only [Function.comp_apply, v, drift, Nat.add_comm] using hshift
  · right
    have hshift := (tendsto_add_atTop_nat N).eventually hneg
    simpa only [Function.comp_apply, v, drift, Nat.add_comm] using hshift

/-- The unshifted exact-drift orientation is enough for the full scalar
pivot omega set to be a singleton. -/
theorem fiveNodeCompletionPivotOmegaSubsingleton_of_exactPivotDriftEventuallyOrientedAtZero
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (horiented :
      FiveNodeCompletionExactPivotDriftEventuallyOrientedAtZero
        hlam data hcard) :
    FiveNodeCompletionPivotOmegaSubsingleton hlam data hcard := by
  exact fiveNodeCompletionPivotOmegaSubsingleton_of_exactDriftEventuallyOriented
    hlam hblock hnonzero data hcard
      (fiveNodeCompletion_exactPivotDriftEventuallyOriented_of_atZero
        hlam data hcard horiented)

/-- In particular, exact-drift orientation fixes the pivot of every omega
point relative to every positive omega point. -/
theorem fiveNodeCompletionPositiveOmegaPivotRigidity_of_exactPivotDriftEventuallyOrientedAtZero
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (horiented :
      FiveNodeCompletionExactPivotDriftEventuallyOrientedAtZero
        hlam data hcard) :
    FiveNodeCompletionPositiveOmegaPivotRigidity hlam data hcard := by
  have hpivot : FiveNodeCompletionPivotOmegaSubsingleton hlam data hcard :=
    fiveNodeCompletionPivotOmegaSubsingleton_of_exactPivotDriftEventuallyOrientedAtZero
      hlam hblock hnonzero data hcard horiented
  intro w hw _hwpos z hz
  exact hpivot hz hw

/-- Narrow conditional closure of the one-sided neutral case.  The sole
remaining analytic input is now the implication from the already-defined
one-sided neutral condition to unshifted exact face-drift orientation. -/
theorem fiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity_of_atZeroDrift
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (alpha : ℝ)
    (horiented : FiveNodeCompletionNeutralIndicesOneSided data alpha →
      FiveNodeCompletionExactPivotDriftEventuallyOrientedAtZero
        hlam data hcard) :
    FiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity
      hlam data hcard alpha := by
  intro honeSided
  exact
    fiveNodeCompletionPositiveOmegaPivotRigidity_of_exactPivotDriftEventuallyOrientedAtZero
      hlam hblock hnonzero data hcard (horiented honeSided)

end

end ProofProject
