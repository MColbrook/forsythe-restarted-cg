module

public import ProofProject.FiveNodeCompletionMovingFactorRoot

@[expose] public section


/-!
# Uniform five-node scalar coordinates on an evaluation-safe compact

The reciprocal pivot itself may approach a retained endpoint. The current
recovery pivot and the canonical regular normal remain smooth there, as long
as the moment determinant, energy, and the five canonical cubic evaluations
stay uniformly away from zero. This module gives exactly that smallest
compact chart and a common Lipschitz estimate for the two scalar coordinates.
-/

namespace ProofProject

noncomputable section

open Set

/-- A regular probability compact with all five canonical cubic evaluations
bounded away from zero. -/
def fiveNodeCoordinateSafeCompact (lam : Fin 5 → ℝ)
    (delta energy evalMargin : ℝ) : Set (Fin 5 → ℝ) :=
  {w | w ∈ threeStepWeightRegularCompact lam delta energy ∧
    ∀ i : Fin 5, evalMargin ≤ |threeStepWeightEval lam w (lam i)|}

theorem isClosed_fiveNodeCoordinateSafeCompact
    (lam : Fin 5 → ℝ) {delta energy evalMargin : ℝ}
    (hdelta : 0 < delta) :
    IsClosed (fiveNodeCoordinateSafeCompact lam delta energy evalMargin) := by
  let K := threeStepWeightRegularCompact lam delta energy
  have hK : IsClosed K :=
    isClosed_threeStepWeightRegularCompact lam hdelta
  have hclosed (i : Fin 5) :
      IsClosed {w ∈ K |
        evalMargin ≤ |threeStepWeightEval lam w (lam i)|} := by
    apply hK.isClosed_le continuousOn_const
    intro w hw
    exact ((contDiffAt_threeStepWeightEval lam
      (threeStepWeightRegularCompact_det_ne hdelta hw) (lam i))
        |>.continuousAt.abs.continuousWithinAt)
  rw [show fiveNodeCoordinateSafeCompact lam delta energy evalMargin =
      ⋂ i : Fin 5,
        {w ∈ K | evalMargin ≤
          |threeStepWeightEval lam w (lam i)|} by
    ext w
    simp only [fiveNodeCoordinateSafeCompact, mem_setOf_eq, mem_iInter]
    constructor
    · rintro ⟨hw, heval⟩ i
      exact ⟨hw, heval i⟩
    · intro hw
      exact ⟨(hw 0).1, fun i ↦ (hw i).2⟩]
  exact isClosed_iInter hclosed

theorem isCompact_fiveNodeCoordinateSafeCompact
    (lam : Fin 5 → ℝ) {delta energy evalMargin : ℝ}
    (hdelta : 0 < delta) :
    IsCompact (fiveNodeCoordinateSafeCompact lam delta energy evalMargin) := by
  exact (isCompact_threeStepWeightRegularCompact lam hdelta)
    |>.of_isClosed_subset
      (isClosed_fiveNodeCoordinateSafeCompact lam hdelta)
      (fun _ hw ↦ hw.1)

theorem fiveNodeCoordinateSafeCompact_eval_ne
    {lam w : Fin 5 → ℝ} {delta energy evalMargin : ℝ}
    (hevalMargin : 0 < evalMargin)
    (hw : w ∈ fiveNodeCoordinateSafeCompact
      lam delta energy evalMargin) (i : Fin 5) :
    threeStepWeightEval lam w (lam i) ≠ 0 := by
  exact abs_pos.mp (hevalMargin.trans_le (hw.2 i))

/-- The two endpoint-safe scalar coordinates used in the perturbed
orientation argument: regular normal first, recovery pivot second. -/
def fiveNodeRegularCoordinates (lam w : Fin 5 → ℝ) : Fin 2 → ℝ
  | 0 => fiveNodeCanonicalRegularNormal lam w
  | 1 => fiveNodeCurrentRecoveryPivot lam w

theorem contDiffAt_fiveNodeRegularCoordinates_of_mem_safeCompact
    (lam : Fin 5 → ℝ) (hlam : Function.Injective lam)
    {delta energy evalMargin : ℝ}
    (hdelta : 0 < delta) (henergy : 0 < energy)
    (hevalMargin : 0 < evalMargin) {w : Fin 5 → ℝ}
    (hw : w ∈ fiveNodeCoordinateSafeCompact
      lam delta energy evalMargin) :
    ContDiffAt ℝ ⊤ (fiveNodeRegularCoordinates lam) w := by
  have hdet : (finiteMomentGram 3 lam w).det ≠ 0 :=
    threeStepWeightRegularCompact_det_ne hdelta hw.1
  have hE : threeStepWeightEnergy lam w ≠ 0 :=
    threeStepWeightRegularCompact_energy_ne henergy hw.1
  rw [contDiffAt_pi]
  intro j
  fin_cases j
  · apply contDiffAt_fiveNodeCanonicalRegularNormal hdet
    intro i
    simpa only [threeStepWeightPolynomial_eval] using
      (fiveNodeCoordinateSafeCompact_eval_ne hevalMargin hw i)
  · exact contDiffAt_fiveNodeCurrentRecoveryPivot hlam hdet hE

/-- One Lipschitz constant controls both endpoint-safe scalar coordinates on
the evaluation-safe compact. -/
theorem exists_real_lipschitz_bound_fiveNodeRegularCoordinates_safeCompact
    (lam : Fin 5 → ℝ) (hlam : Function.Injective lam)
    {delta energy evalMargin : ℝ}
    (hdelta : 0 < delta) (henergy : 0 < energy)
    (hevalMargin : 0 < evalMargin) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ fiveNodeCoordinateSafeCompact lam delta energy evalMargin,
        ∀ v ∈ fiveNodeCoordinateSafeCompact lam delta energy evalMargin,
          dist (fiveNodeRegularCoordinates lam w)
              (fiveNodeRegularCoordinates lam v) ≤ L * dist w v := by
  apply compact_exists_real_lipschitz_bound_of_contDiffAt
    (isCompact_fiveNodeCoordinateSafeCompact lam hdelta)
  intro w hw
  exact (contDiffAt_fiveNodeRegularCoordinates_of_mem_safeCompact
    lam hlam hdelta henergy hevalMargin hw).of_le (by simp)

/-- The sum of the two scalar errors is bounded by twice the product-space
Lipschitz estimate. -/
theorem fiveNode_regularCoordinate_error_sum_le
    {lam w v : Fin 5 → ℝ} {L : ℝ}
    (hcoord : dist (fiveNodeRegularCoordinates lam w)
        (fiveNodeRegularCoordinates lam v) ≤ L * dist w v) :
    |fiveNodeCanonicalRegularNormal lam w -
        fiveNodeCanonicalRegularNormal lam v| +
      |fiveNodeCurrentRecoveryPivot lam w -
        fiveNodeCurrentRecoveryPivot lam v| ≤
        2 * L * dist w v := by
  have hnormal :
      |fiveNodeCanonicalRegularNormal lam w -
          fiveNodeCanonicalRegularNormal lam v| ≤
        dist (fiveNodeRegularCoordinates lam w)
          (fiveNodeRegularCoordinates lam v) := by
    have h := norm_le_pi_norm
      (fiveNodeRegularCoordinates lam w -
        fiveNodeRegularCoordinates lam v) (0 : Fin 2)
    simpa [dist_eq_norm, fiveNodeRegularCoordinates,
      Real.norm_eq_abs] using h
  have hpivot :
      |fiveNodeCurrentRecoveryPivot lam w -
          fiveNodeCurrentRecoveryPivot lam v| ≤
        dist (fiveNodeRegularCoordinates lam w)
          (fiveNodeRegularCoordinates lam v) := by
    have h := norm_le_pi_norm
      (fiveNodeRegularCoordinates lam w -
        fiveNodeRegularCoordinates lam v) (1 : Fin 2)
    simpa [dist_eq_norm, fiveNodeRegularCoordinates,
      Real.norm_eq_abs] using h
  calc
    |fiveNodeCanonicalRegularNormal lam w -
        fiveNodeCanonicalRegularNormal lam v| +
      |fiveNodeCurrentRecoveryPivot lam w -
        fiveNodeCurrentRecoveryPivot lam v| ≤
        2 * dist (fiveNodeRegularCoordinates lam w)
          (fiveNodeRegularCoordinates lam v) := by linarith
    _ ≤ 2 * (L * dist w v) :=
      mul_le_mul_of_nonneg_left hcoord (by norm_num)
    _ = 2 * L * dist w v := by ring

end

end ProofProject
