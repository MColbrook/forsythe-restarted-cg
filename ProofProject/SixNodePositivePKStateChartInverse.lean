module

public import ProofProject.SixNodePositivePKStateChart

@[expose] public section


/-!
# A total local inverse for the positive `(P,K)` state chart

The collision-safe `(P,K)` map has an invertible differential at every
positive fixed sheet.  This file exposes Mathlib's chosen total local
inverse, its two eventual inverse identities, and its exact first jet.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 3000000

/-- A total-function local inverse of the centered positive `(P,K)` map. -/
noncomputable def sixNodePositivePKCoordinateInverse_of_positive_fixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    SixNodePositivePKCoordinateSpace → SixNodeProbabilityTangent :=
  (contDiffAt_sixNodePositivePKCoordinateMap_of_positive hlam hw).localInverse
    (hasFDerivAt_sixNodePositivePKCoordinateMap_equiv_of_positive_fixedSheet
      hlam hw hsum hfixed) (by simp)

@[simp]
theorem sixNodePositivePKCoordinateInverse_zero
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    sixNodePositivePKCoordinateInverse_of_positive_fixedSheet
      hlam hw hsum hfixed 0 = 0 := by
  have h :=
    (contDiffAt_sixNodePositivePKCoordinateMap_of_positive hlam hw).localInverse_apply_image
      (hasFDerivAt_sixNodePositivePKCoordinateMap_equiv_of_positive_fixedSheet
        hlam hw hsum hfixed) (by simp)
  simpa only [sixNodePositivePKCoordinateInverse_of_positive_fixedSheet,
    sixNodePositivePKCoordinateMap_zero] using h

/-- The chosen inverse has more than the nine derivatives needed by the
four-line Hadamard division. -/
theorem contDiffAt_sixNodePositivePKCoordinateInverse_twelve
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    ContDiffAt ℝ 12
      (sixNodePositivePKCoordinateInverse_of_positive_fixedSheet
        hlam hw hsum hfixed) 0 := by
  have h :=
    (contDiffAt_sixNodePositivePKCoordinateMap_of_positive hlam hw).to_localInverse
      (hasFDerivAt_sixNodePositivePKCoordinateMap_equiv_of_positive_fixedSheet
        hlam hw hsum hfixed) (by simp)
  have h12 := h.of_le (by norm_num : (12 : WithTop ℕ∞) ≤ ⊤)
  simpa only [sixNodePositivePKCoordinateInverse_of_positive_fixedSheet,
    sixNodePositivePKCoordinateMap_zero] using h12

/-- The inverse followed by the centered `(P,K)` map is the identity near
the tangent origin. -/
theorem eventually_sixNodePositivePKCoordinateInverse_map
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    ∀ᶠ z : SixNodeProbabilityTangent in nhds 0,
      sixNodePositivePKCoordinateInverse_of_positive_fixedSheet
          hlam hw hsum hfixed
            (sixNodePositivePKCoordinateMap lam w z) = z := by
  have hstrict :=
    (contDiffAt_sixNodePositivePKCoordinateMap_of_positive hlam hw).hasStrictFDerivAt'
      (hasFDerivAt_sixNodePositivePKCoordinateMap_equiv_of_positive_fixedSheet
        hlam hw hsum hfixed) (by simp)
  simpa only [sixNodePositivePKCoordinateInverse_of_positive_fixedSheet,
    ContDiffAt.localInverse] using hstrict.eventually_left_inverse

/-- The centered `(P,K)` map followed by the chosen inverse is the identity
near the coefficient origin. -/
theorem eventually_sixNodePositivePKCoordinateMap_inverse
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    ∀ᶠ p : SixNodePositivePKCoordinateSpace in nhds 0,
      sixNodePositivePKCoordinateMap lam w
        (sixNodePositivePKCoordinateInverse_of_positive_fixedSheet
          hlam hw hsum hfixed p) = p := by
  have hstrict :=
    (contDiffAt_sixNodePositivePKCoordinateMap_of_positive hlam hw).hasStrictFDerivAt'
      (hasFDerivAt_sixNodePositivePKCoordinateMap_equiv_of_positive_fixedSheet
        hlam hw hsum hfixed) (by simp)
  have h := hstrict.eventually_right_inverse
  rw [sixNodePositivePKCoordinateMap_zero] at h
  simpa only [sixNodePositivePKCoordinateInverse_of_positive_fixedSheet,
    ContDiffAt.localInverse] using h

/-- Exact inverse first jet. -/
theorem hasFDerivAt_sixNodePositivePKCoordinateInverse
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    HasFDerivAt
      (sixNodePositivePKCoordinateInverse_of_positive_fixedSheet
        hlam hw hsum hfixed)
      ((sixNodePositivePKCoordinateLinearEquiv_of_positive_fixedSheet
        hlam hw hsum hfixed).symm :
          SixNodePositivePKCoordinateSpace →L[ℝ]
            SixNodeProbabilityTangent) 0 := by
  have hstrict :=
    (contDiffAt_sixNodePositivePKCoordinateMap_of_positive hlam hw).hasStrictFDerivAt'
      (hasFDerivAt_sixNodePositivePKCoordinateMap_equiv_of_positive_fixedSheet
        hlam hw hsum hfixed) (by simp)
  have hinv := hstrict.to_localInverse.hasFDerivAt
  change HasFDerivAt
    (hstrict.localInverse (sixNodePositivePKCoordinateMap lam w)
      (sixNodePositivePKCoordinateLinearEquiv_of_positive_fixedSheet
        hlam hw hsum hfixed) 0)
    ((sixNodePositivePKCoordinateLinearEquiv_of_positive_fixedSheet
      hlam hw hsum hfixed).symm :
        SixNodePositivePKCoordinateSpace →L[ℝ]
          SixNodeProbabilityTangent) 0
  simpa only [sixNodePositivePKCoordinateMap_zero] using hinv

end

end ProofProject
