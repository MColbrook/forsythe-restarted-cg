module

public import ProofProject.SixNodeBoundaryFactorCoordinates

@[expose] public section


/-!
# Uniqueness of a regular six-node weight from its `(P,K)` data

On the locus where the canonical cubic does not vanish at a node, the
recovery identity determines all weights up to the common energy scale.
Unit total mass fixes that scale.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

set_option maxHeartbeats 2000000

/-- Two regular unit-mass weights with the same canonical cubic and
recovered quadratic are equal, provided the common cubic misses all nodes. -/
theorem sixNode_weight_eq_of_same_canonicalCubic_recoveredQuadratic
    {lam w v : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hwSum : ∑ i : Fin 6, w i = 1) (hvSum : ∑ i : Fin 6, v i = 1)
    (hwDet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hwEnergy : threeStepWeightEnergy lam w ≠ 0)
    (hvDet : (finiteMomentGram 3 lam v).det ≠ 0)
    (hvEnergy : threeStepWeightEnergy lam v ≠ 0)
    (hP : sixNodeCanonicalCubic lam w = sixNodeCanonicalCubic lam v)
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      sixNodeExplicitRecoveredQuadratic lam v)
    (hPnode : ∀ i : Fin 6,
      (sixNodeCanonicalCubic lam w).eval (lam i) ≠ 0) :
    w = v := by
  have hscale (i : Fin 6) :
      threeStepWeightEnergy lam v * w i =
        threeStepWeightEnergy lam w * v i := by
    have hw := sixNode_explicit_recovery_identity_of_regular
      hlam hwDet hwEnergy i
    have hv := sixNode_explicit_recovery_identity_of_regular
      hlam hvDet hvEnergy i
    rw [← hP, ← hK] at hv
    have hmul :
        (threeStepWeightEnergy lam v * w i -
          threeStepWeightEnergy lam w * v i) *
            (sixNodeCanonicalCubic lam w).eval (lam i) = 0 := by
      linear_combination
        threeStepWeightEnergy lam v * hw -
          threeStepWeightEnergy lam w * hv
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (hPnode i))
  have henergyEq : threeStepWeightEnergy lam v =
      threeStepWeightEnergy lam w := by
    calc
      threeStepWeightEnergy lam v =
          ∑ i : Fin 6, threeStepWeightEnergy lam v * w i := by
        rw [← Finset.mul_sum, hwSum]
        ring
      _ = ∑ i : Fin 6, threeStepWeightEnergy lam w * v i := by
        exact Finset.sum_congr rfl fun i _ ↦ hscale i
      _ = threeStepWeightEnergy lam w := by
        rw [← Finset.mul_sum, hvSum]
        ring
  funext i
  have hi := hscale i
  rw [henergyEq] at hi
  exact mul_left_cancel₀ hwEnergy hi

end

end ProofProject
