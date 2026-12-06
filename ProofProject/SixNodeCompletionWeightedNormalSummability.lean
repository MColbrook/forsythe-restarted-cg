module

public import ProofProject.SixNodeCompletionPseudoOrbitRecurrence
public import ProofProject.SixNodeOrbitEndpointChordConvergence
public import ProofProject.ThreeStepCompletionPseudoOrbitChord

@[expose] public section


/-!
# Weighted incoming-normal summability for the completion pseudo-orbit

The endpoint convergence theorem consumes two componentwise weighted-normal
series. This module treats the exact comparison needed to obtain them for
the shifted completion pseudo-orbit.

The correct ambient budget is the signed same-parity chord of the original
orbit. A summable multiple of the completion exterior mass is allowed on
the right: this is the natural error term when the endpoint pair-variance
argument is transported from the actual orbit to its normalized completion
face. Both terms are already summable. No cross-time factor identity for
the pseudo-orbit is used.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace SixNodePseudoOrbitFactorSequenceData

/-- An eventual comparison with any summable scalar budget gives exactly
the two weighted incoming-normal series used by the perturbed two-root
convergence theorem. -/
theorem weightedIncomingNormals_summable_of_budget_eventually
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    {budget : ℕ → ℝ} {c : ℝ}
    (hbudget : Summable budget) (hc : 0 < c)
    (hcoercive : ∀ᶠ n in atTop,
      c * sixNodeWeightedRootNormalSq lam (rho n) (sigma n)
          (data.lowerIncomingNormal n) (data.upperIncomingNormal n) ≤
        budget n) :
    Summable (fun n ↦
      sixNodeLowerRootGapWeight lam (rho n) *
        data.lowerIncomingNormal n ^ 2) ∧
      Summable (fun n ↦
        sixNodeUpperRootGapWeight lam (sigma n) *
          data.upperIncomingNormal n ^ 2) := by
  apply sixNode_weightedRootNormals_summable_of_budget_eventually
      hbudget hc
  · intro n
    exact sixNodeLowerRootGapWeight_nonneg
      ⟨(data.root0 n).2.1.1.le, (data.root0 n).2.1.2.le⟩
  · intro n
    exact sixNodeUpperRootGapWeight_nonneg
      ⟨(data.root0 n).2.2.1.le, (data.root0 n).2.2.2.le⟩
  · simpa [sixNodeWeightedRootNormalSq] using hcoercive

/-- Additive summable errors may be retained in the chord comparison.  This
is the convenient form for a pseudo-orbit or a retraction argument. -/
theorem weightedIncomingNormals_summable_of_budget_add_error_eventually
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    {budget error : ℕ → ℝ} {c : ℝ}
    (hbudget : Summable budget) (herror : Summable error) (hc : 0 < c)
    (hcoercive : ∀ᶠ n in atTop,
      c * sixNodeWeightedRootNormalSq lam (rho n) (sigma n)
          (data.lowerIncomingNormal n) (data.upperIncomingNormal n) ≤
        budget n + error n) :
    Summable (fun n ↦
      sixNodeLowerRootGapWeight lam (rho n) *
        data.lowerIncomingNormal n ^ 2) ∧
      Summable (fun n ↦
        sixNodeUpperRootGapWeight lam (sigma n) *
          data.upperIncomingNormal n ^ 2) := by
  apply data.weightedIncomingNormals_summable_of_budget_eventually
      (hbudget.add herror) hc
  simpa only [Pi.add_apply] using hcoercive

end SixNodePseudoOrbitFactorSequenceData

/-- For a shifted ordered completion retraction, an eventual coercivity
estimate against the actual signed even chord, up to an arbitrary summable
error, supplies both weighted incoming-normal series. -/
theorem ThreeStepCompletionData.shifted_sixNode_weightedIncomingNormals_summable_of_actualChord_add_error
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    {error : ℕ → ℝ} (herror : Summable error)
    {c : ℝ} (hc : 0 < c)
    (hcoercive : ∀ᶠ n in atTop,
      c * sixNodeWeightedRootNormalSq
          (orderedCompletionSpectrum hlam completion hcard)
          (rho n) (sigma n)
          (factorData.lowerIncomingNormal n)
          (factorData.upperIncomingNormal n) ≤
        threeStepSameParityChordSq y (2 * (N + n)) + error n) :
    Summable (fun n ↦
      sixNodeLowerRootGapWeight
          (orderedCompletionSpectrum hlam completion hcard) (rho n) *
        factorData.lowerIncomingNormal n ^ 2) ∧
      Summable (fun n ↦
        sixNodeUpperRootGapWeight
            (orderedCompletionSpectrum hlam completion hcard) (sigma n) *
          factorData.upperIncomingNormal n ^ 2) := by
  have hchord : Summable (fun n ↦
      threeStepSameParityChordSq y (2 * (N + n))) := by
    have hEven := threeStepOrbit_even_sameParity_chordSq_summable hblock
    have hShift := (summable_nat_add_iff N).2 hEven
    simpa [Nat.mul_add, Nat.add_comm] using hShift
  exact factorData.weightedIncomingNormals_summable_of_budget_add_error_eventually
    hchord herror hc hcoercive

/-- The completion exterior mass is already summable, so the preceding
adapter reduces the whole weighted-normal summability step to one eventual
pointwise inequality with a fixed exterior-mass coefficient. -/
theorem ThreeStepCompletionData.shifted_sixNode_weightedIncomingNormals_summable_of_actualChord_add_outsideMass
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    {c C : ℝ} (hc : 0 < c)
    (hcoercive : ∀ᶠ n in atTop,
      c * sixNodeWeightedRootNormalSq
          (orderedCompletionSpectrum hlam completion hcard)
          (rho n) (sigma n)
          (factorData.lowerIncomingNormal n)
          (factorData.upperIncomingNormal n) ≤
        threeStepSameParityChordSq y (2 * (N + n)) +
          C * weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n))))) :
    Summable (fun n ↦
      sixNodeLowerRootGapWeight
          (orderedCompletionSpectrum hlam completion hcard) (rho n) *
        factorData.lowerIncomingNormal n ^ 2) ∧
      Summable (fun n ↦
        sixNodeUpperRootGapWeight
            (orderedCompletionSpectrum hlam completion hcard) (sigma n) *
          factorData.upperIncomingNormal n ^ 2) := by
  have houtside : Summable (fun n ↦
      C * weightOutsideMass completion.completion
        (spectralWeight (y (2 * (N + n))))) := by
    have hShift := (summable_nat_add_iff N).2
      completion.even_outside_summable
    have hScaled := hShift.mul_left C
    simpa [Nat.mul_add, Nat.add_comm] using hScaled
  exact completion.shifted_sixNode_weightedIncomingNormals_summable_of_actualChord_add_error
    hlam hblock hcard factorData houtside hc hcoercive

/-- A direct comparison with the exact squared-weight return chord also
implies the two series, since that chord is summable.  This is intentionally
separate from the signed-chord adapter: near a boundary coordinate it is a
strictly stronger pointwise hypothesis. -/
theorem ThreeStepCompletionData.shifted_sixNode_weightedIncomingNormals_summable_of_returnWeightChord
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    {c : ℝ} (hc : 0 < c)
    (hcoercive : ∀ᶠ n in atTop,
      c * sixNodeWeightedRootNormalSq
          (orderedCompletionSpectrum hlam completion hcard)
          (rho n) (sigma n)
          (factorData.lowerIncomingNormal n)
          (factorData.upperIncomingNormal n) ≤
        ‖threeStepWeightReturn
              (orderedCompletionSpectrum hlam completion hcard)
              (orderedCompletionRetraction hlam completion hcard (N + n)) -
            orderedCompletionRetraction hlam completion hcard (N + n)‖ ^ 2) :
    Summable (fun n ↦
      sixNodeLowerRootGapWeight
          (orderedCompletionSpectrum hlam completion hcard) (rho n) *
        factorData.lowerIncomingNormal n ^ 2) ∧
      Summable (fun n ↦
        sixNodeUpperRootGapWeight
            (orderedCompletionSpectrum hlam completion hcard) (sigma n) *
          factorData.upperIncomingNormal n ^ 2) := by
  have hreturn := completion.ordered_retraction_return_chord_sq_summable
    hlam hblock hcard
  have hreturnShift := (summable_nat_add_iff N).2 hreturn
  exact factorData.weightedIncomingNormals_summable_of_budget_eventually
    (by simpa [Nat.add_comm] using hreturnShift) hc hcoercive

end

end ProofProject
