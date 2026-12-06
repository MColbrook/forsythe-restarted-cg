module

public import ProofProject.SixNodeCompletionExternalMovingRootAdapter

@[expose] public section


/-!
# One crossing from the actual moving-root external return

This file is the sequence-level consumer for a finite-mass moving-root
barrier. The previous exact adapter identifies the ambient
finite-external return with the next incoming normal of a shifted
completion factor sequence. Consequently, eventual preservation of one
oriented half-line by that returned normal gives the usual one-crossing
alternative, with no cross-time exact-orbit assertion.

The theorem is independent of how the finite-mass barrier is
proved (compact continuation, neutral/stable absorption, or a stronger
pointwise estimate).
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace SixNodePseudoOrbitFactorSequenceData

variable {lam : ι → ℝ} {y : ℕ → ι → ℝ}
  {hlam : Function.Injective lam}
  {completion : ThreeStepCompletionData lam y}
  {hcard : completion.completion.card = 6}
  {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
  {factorData : SixNodePseudoOrbitFactorSequenceData
    (orderedCompletionSpectrum hlam completion hcard)
    (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
    rho sigma rhoReturn sigmaReturn}

/-- An eventual lower moving-root finite-mass barrier is exactly an
eventual forward-invariance statement for the shifted lower incoming
normal.  Hence the oriented lower normal crosses zero at most once. -/
theorem eventually_oriented_lowerIncoming_of_externalMoving_forward
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (orientation : ℝ)
    (hforward : ∀ᶠ n in atTop,
      0 ≤ orientation * factorData.lowerIncomingNormal n →
        0 ≤ orientation *
          sixNodeExternalReturnedMovingLowerNormalJoint
            (orderedCompletionSpectrum hlam completion hcard) lam
            ((orderedCompletionRetraction hlam completion hcard (N + n),
                rho n),
              sixNodeCompletionExternalMass completion (N + n))) :
    (∀ᶠ n in atTop,
      0 ≤ orientation * factorData.lowerIncomingNormal n) ∨
      (∀ᶠ n in atTop,
        orientation * factorData.lowerIncomingNormal n ≤ 0) := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 hforward
  apply eventually_oneSided_of_eventually_oriented_forward_invariant
    (N := M)
  intro n hn hnonneg
  have hreturned := hM n hn hnonneg
  rw [factorData.externalReturnedMovingLowerNormalJoint_eq_nextIncoming
    hblock hnonzero n (rho n)] at hreturned
  exact hreturned

/-- Upper-root counterpart of
`eventually_oriented_lowerIncoming_of_externalMoving_forward`. -/
theorem eventually_oriented_upperIncoming_of_externalMoving_forward
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (orientation : ℝ)
    (hforward : ∀ᶠ n in atTop,
      0 ≤ orientation * factorData.upperIncomingNormal n →
        0 ≤ orientation *
          sixNodeExternalReturnedMovingUpperNormalJoint
            (orderedCompletionSpectrum hlam completion hcard) lam
            ((orderedCompletionRetraction hlam completion hcard (N + n),
                sigma n),
              sixNodeCompletionExternalMass completion (N + n))) :
    (∀ᶠ n in atTop,
      0 ≤ orientation * factorData.upperIncomingNormal n) ∨
      (∀ᶠ n in atTop,
        orientation * factorData.upperIncomingNormal n ≤ 0) := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 hforward
  apply eventually_oneSided_of_eventually_oriented_forward_invariant
    (N := M)
  intro n hn hnonneg
  have hreturned := hM n hn hnonneg
  rw [factorData.externalReturnedMovingUpperNormalJoint_eq_nextIncoming
    hblock hnonzero n (sigma n)] at hreturned
  exact hreturned

/-- If the chosen orientation is one of the two signs, the oriented lower
alternative becomes ordinary eventual nonnegativity or nonpositivity. -/
theorem eventually_oneSided_lowerIncoming_of_externalMoving_forward
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (orientation : ℝ)
    (horientation : orientation = 1 ∨ orientation = -1)
    (hforward : ∀ᶠ n in atTop,
      0 ≤ orientation * factorData.lowerIncomingNormal n →
        0 ≤ orientation *
          sixNodeExternalReturnedMovingLowerNormalJoint
            (orderedCompletionSpectrum hlam completion hcard) lam
            ((orderedCompletionRetraction hlam completion hcard (N + n),
                rho n),
              sixNodeCompletionExternalMass completion (N + n))) :
    (∀ᶠ n in atTop, 0 ≤ factorData.lowerIncomingNormal n) ∨
      (∀ᶠ n in atTop, factorData.lowerIncomingNormal n ≤ 0) := by
  have horiented :=
    factorData.eventually_oriented_lowerIncoming_of_externalMoving_forward
      hblock hnonzero orientation hforward
  rcases horientation with rfl | rfl
  · simpa using horiented
  · rcases horiented with hnonpos | hnonneg
    · right
      filter_upwards [hnonpos] with n hn
      linarith
    · left
      filter_upwards [hnonneg] with n hn
      linarith

/-- Upper-root ordinary-sign version. -/
theorem eventually_oneSided_upperIncoming_of_externalMoving_forward
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (orientation : ℝ)
    (horientation : orientation = 1 ∨ orientation = -1)
    (hforward : ∀ᶠ n in atTop,
      0 ≤ orientation * factorData.upperIncomingNormal n →
        0 ≤ orientation *
          sixNodeExternalReturnedMovingUpperNormalJoint
            (orderedCompletionSpectrum hlam completion hcard) lam
            ((orderedCompletionRetraction hlam completion hcard (N + n),
                sigma n),
              sixNodeCompletionExternalMass completion (N + n))) :
    (∀ᶠ n in atTop, 0 ≤ factorData.upperIncomingNormal n) ∨
      (∀ᶠ n in atTop, factorData.upperIncomingNormal n ≤ 0) := by
  have horiented :=
    factorData.eventually_oriented_upperIncoming_of_externalMoving_forward
      hblock hnonzero orientation hforward
  rcases horientation with rfl | rfl
  · simpa using horiented
  · rcases horiented with hnonpos | hnonneg
    · right
      filter_upwards [hnonpos] with n hn
      linarith
    · left
      filter_upwards [hnonneg] with n hn
      linarith

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
