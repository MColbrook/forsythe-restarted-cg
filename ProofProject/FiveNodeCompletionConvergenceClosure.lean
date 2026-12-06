module

public import ProofProject.FiveNodeOneSidedNeutralRigidity

@[expose] public section


/-!
# Closing the cardinality-five completion case

The five-node development has three separate layers:

* endpoint-safe recovery reduces uniqueness of the full omega set to
  uniqueness of its affine pivot;
* connectedness reduces pivot uniqueness to rigidity relative to a positive
  omega point;
* the paired-neutral argument reduces that rigidity to the case in which all
  neutral external nodes lie on one side of the sixth completion root.

This file composes those layers.  It contains no new analytic assertion: the
only input in the strongest theorem below is the one-sided-neutral rigidity
which the finite-external-mass barrier is designed to supply.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Eventual orientation of the unshifted exact face-return pivot is already
enough to close the whole cardinality-five completion case. -/
theorem threeStepOrbit_even_odd_tendsto_of_completion_card_five_of_atZeroDrift
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (horiented :
      FiveNodeCompletionExactPivotDriftEventuallyOrientedAtZero
        hlam data hcard) :
    ∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
      Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  have hpivot : FiveNodeCompletionPivotOmegaSubsingleton hlam data hcard :=
    fiveNodeCompletionPivotOmegaSubsingleton_of_exactPivotDriftEventuallyOrientedAtZero
      hlam hblock hnonzero data hcard horiented
  exact
    threeStepOrbit_even_odd_tendsto_of_completion_card_five_of_pivotOmegaSubsingleton
      hlam hblock hnonzero data hcard hpivot

/-- If the remaining one-sided-neutral rigidity holds for one exact linear
cofactor of the completion polynomial, then the entire five-node completion
orbit converges. The cofactor is existential because its root is unique once
the monic factorization is fixed, but subsequent arguments never need to
choose that uniqueness proof. -/
theorem threeStepOrbit_even_odd_tendsto_of_completion_card_five_of_oneSidedNeutralRigidity
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (honeSided : ∃ alpha : ℝ,
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
          Lagrange.nodal data.completion lam * (X - C alpha) ∧
        FiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity
          hlam data hcard alpha) :
    ∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
      Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  obtain ⟨alpha, hfactor, hrigidOneSided⟩ := honeSided
  have hpositive :
      FiveNodeCompletionPositiveOmegaPivotRigidity hlam data hcard :=
    fiveNodeCompletion_positiveOmegaPivotRigidity_of_oneSidedNeutral
      hlam hblock hnonzero data hcard hfactor hrigidOneSided
  have hpivot : FiveNodeCompletionPivotOmegaSubsingleton hlam data hcard :=
    fiveNodeCompletionPivotOmegaSubsingleton_of_positiveOmegaPivotRigidity
      hlam hblock hnonzero data hcard hpositive
  exact
    threeStepOrbit_even_odd_tendsto_of_completion_card_five_of_pivotOmegaSubsingleton
      hlam hblock hnonzero data hcard hpivot

/-- Consumer form for an upstream theorem which proves the one-sided-neutral
rigidity at every exact choice of the sixth completion root. -/
theorem threeStepOrbit_even_odd_tendsto_of_completion_card_five_of_all_oneSidedNeutralRigidity
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (honeSided : ∀ alpha : ℝ,
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
          Lagrange.nodal data.completion lam * (X - C alpha) →
        FiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity
          hlam data hcard alpha) :
    ∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
      Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  obtain ⟨alpha, hfactor⟩ :=
    threeStepCompletionPolynomial_factor_of_card_five hlam data hcard
  exact
    threeStepOrbit_even_odd_tendsto_of_completion_card_five_of_oneSidedNeutralRigidity
      hlam hblock hnonzero data hcard
        ⟨alpha, hfactor, honeSided alpha hfactor⟩

end

end ProofProject
