module

public import ProofProject.SixNodeFiveNodeEndpointConormalIncidence

@[expose] public section


/-!
# Exact deletion of a zero six-node support coordinate

This is the measure-theoretic part of the incidence. A
zero-weight coordinate contributes nothing to either degree-three moment
system. Deleting it therefore commutes with both canonical cubics and with
the complete unnormalised two-block returned shape, even after arbitrary
finite external masses have been inserted.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

set_option maxHeartbeats 5000000

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Ordered coordinates on the five-element face obtained by deleting one
coordinate of `Fin 6`. -/
def sixNodeFaceSpectrum (alpha : Fin 6) (lam : Fin 6 → ℝ) : Fin 5 → ℝ :=
  fun i ↦ lam (alpha.succAbove i)

/-- Restriction of a six-node vector to the face opposite `alpha`. -/
def sixNodeFaceRestriction (alpha : Fin 6) (w : Fin 6 → ℝ) : Fin 5 → ℝ :=
  fun i ↦ w (alpha.succAbove i)

@[simp] theorem sixNodeFaceSpectrum_apply
    (alpha : Fin 6) (lam : Fin 6 → ℝ) (i : Fin 5) :
    sixNodeFaceSpectrum alpha lam i = lam (alpha.succAbove i) := rfl

@[simp] theorem sixNodeFaceRestriction_apply
    (alpha : Fin 6) (w : Fin 6 → ℝ) (i : Fin 5) :
    sixNodeFaceRestriction alpha w i = w (alpha.succAbove i) := rfl

theorem sixNodeFaceSpectrum_injective
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam) (alpha : Fin 6) :
    Function.Injective (sixNodeFaceSpectrum alpha lam) :=
  hlam.comp Fin.succAbove_right_injective

/-- Split a six-term sum at the deleted coordinate. -/
theorem sum_fin_six_eq_face_of_eq_zero
    (alpha : Fin 6) (f : Fin 6 → ℝ) (hzero : f alpha = 0) :
    ∑ i, f i = ∑ i : Fin 5, f (alpha.succAbove i) := by
  rw [Fin.sum_univ_succAbove f alpha, hzero, zero_add]

/-! ## Base moment systems -/

theorem finiteMomentGram_sixNode_eq_face_of_weight_eq_zero
    (r : ℕ) {lam w : Fin 6 → ℝ} {alpha : Fin 6}
    (hzero : w alpha = 0) :
    finiteMomentGram r lam w =
      finiteMomentGram r (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w) := by
  ext j l
  unfold finiteMomentGram
  rw [sum_fin_six_eq_face_of_eq_zero alpha
    (fun i ↦ w i * lam i ^ ((j : ℕ) + (l : ℕ))) (by simp [hzero])]
  rfl

theorem generalMonicMomentTail_sixNode_eq_face_of_weight_eq_zero
    (r : ℕ) {lam w : Fin 6 → ℝ} {alpha : Fin 6}
    (hzero : w alpha = 0) :
    generalMonicMomentTail r lam w =
      generalMonicMomentTail r (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w) := by
  funext j
  unfold generalMonicMomentTail
  rw [sum_fin_six_eq_face_of_eq_zero alpha
    (fun i ↦ w i * lam i ^ (r + (j : ℕ))) (by simp [hzero])]
  rfl

theorem generalMonicCoefficients_sixNode_eq_face_of_weight_eq_zero
    (r : ℕ) {lam w : Fin 6 → ℝ} {alpha : Fin 6}
    (hzero : w alpha = 0) :
    generalMonicCoefficients r lam w =
      generalMonicCoefficients r (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w) := by
  unfold generalMonicCoefficients
  rw [finiteMomentGram_sixNode_eq_face_of_weight_eq_zero r hzero,
    generalMonicMomentTail_sixNode_eq_face_of_weight_eq_zero r hzero]

theorem threeStepWeightPolynomial_sixNode_eq_face_of_weight_eq_zero
    {lam w : Fin 6 → ℝ} {alpha : Fin 6} (hzero : w alpha = 0) :
    threeStepWeightPolynomial lam w =
      threeStepWeightPolynomial (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w) := by
  unfold threeStepWeightPolynomial
  rw [generalMonicCoefficients_sixNode_eq_face_of_weight_eq_zero 3 hzero]

theorem threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero
    {lam w : Fin 6 → ℝ} {alpha : Fin 6} (hzero : w alpha = 0) :
    threeStepWeightEnergy lam w =
      threeStepWeightEnergy (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w) := by
  unfold threeStepWeightEnergy cubicMonicEnergy
  rw [generalMonicCoefficients_sixNode_eq_face_of_weight_eq_zero 3 hzero]
  rw [sum_fin_six_eq_face_of_eq_zero alpha
    (fun i ↦ w i *
      generalMonicEval 3
        (generalMonicCoefficients 3
          (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha w)) (lam i) ^ 2)
      (by simp [hzero])]
  rfl

theorem threeStepUnnormalizedNextWeight_sixNode_face
    {lam w : Fin 6 → ℝ} {alpha : Fin 6} (hzero : w alpha = 0)
    (i : Fin 5) :
    threeStepUnnormalizedNextWeight lam w (alpha.succAbove i) =
      threeStepUnnormalizedNextWeight (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w) i := by
  simp only [threeStepUnnormalizedNextWeight,
    sixNodeFaceSpectrum_apply, sixNodeFaceRestriction_apply]
  rw [threeStepWeightPolynomial_sixNode_eq_face_of_weight_eq_zero hzero]

theorem threeStepUnnormalizedNextWeight_sixNode_deleted
    {lam w : Fin 6 → ℝ} {alpha : Fin 6} (hzero : w alpha = 0) :
    threeStepUnnormalizedNextWeight lam w alpha = 0 := by
  simp [threeStepUnnormalizedNextWeight, hzero]

theorem threeStepWeightMap_sixNode_face
    {lam w : Fin 6 → ℝ} {alpha : Fin 6} (hzero : w alpha = 0)
    (i : Fin 5) :
    threeStepWeightMap lam w (alpha.succAbove i) =
      threeStepWeightMap (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w) i := by
  simp only [threeStepWeightMap, threeStepWeightEval,
    sixNodeFaceSpectrum_apply, sixNodeFaceRestriction_apply]
  rw [generalMonicCoefficients_sixNode_eq_face_of_weight_eq_zero 3 hzero,
    threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero hzero]

theorem threeStepWeightMap_sixNode_deleted
    {lam w : Fin 6 → ℝ} {alpha : Fin 6} (hzero : w alpha = 0) :
    threeStepWeightMap lam w alpha = 0 :=
  threeStepWeightMap_zero_of_zero hzero

/-! ## The full finite-external ambient systems -/

theorem finiteMomentGram_sixNodeExternal_eq_fiveNodeFace
    (r : ℕ) {lam w : Fin 6 → ℝ} (eta : κ → ℝ) (E : κ → ℝ)
    {alpha : Fin 6} (hzero : w alpha = 0) :
    finiteMomentGram r (sixNodeExternalAmbientSpectrum lam eta)
        (sixNodeExternalAmbientWeight w E) =
      finiteMomentGram r
        (fiveNodeExternalAmbientSpectrum
          (sixNodeFaceSpectrum alpha lam) eta)
        (fiveNodeExternalAmbientWeight
          (sixNodeFaceRestriction alpha w) E) := by
  ext j l
  simp only [finiteMomentGram, Fintype.sum_sum_type]
  congr 1
  rw [sum_fin_six_eq_face_of_eq_zero alpha
    (fun i ↦ sixNodeExternalAmbientWeight w E (Sum.inl i) *
      sixNodeExternalAmbientSpectrum lam eta (Sum.inl i) ^
        ((j : ℕ) + (l : ℕ))) (by
      simp [sixNodeExternalAmbientWeight, hzero])]
  rfl

theorem generalMonicMomentTail_sixNodeExternal_eq_fiveNodeFace
    (r : ℕ) {lam w : Fin 6 → ℝ} (eta : κ → ℝ) (E : κ → ℝ)
    {alpha : Fin 6} (hzero : w alpha = 0) :
    generalMonicMomentTail r (sixNodeExternalAmbientSpectrum lam eta)
        (sixNodeExternalAmbientWeight w E) =
      generalMonicMomentTail r
        (fiveNodeExternalAmbientSpectrum
          (sixNodeFaceSpectrum alpha lam) eta)
        (fiveNodeExternalAmbientWeight
          (sixNodeFaceRestriction alpha w) E) := by
  funext j
  simp only [generalMonicMomentTail, Fintype.sum_sum_type]
  congr 1
  rw [sum_fin_six_eq_face_of_eq_zero alpha
    (fun i ↦ sixNodeExternalAmbientWeight w E (Sum.inl i) *
      sixNodeExternalAmbientSpectrum lam eta (Sum.inl i) ^
        (r + (j : ℕ))) (by
      simp [sixNodeExternalAmbientWeight, hzero])]
  rfl

theorem generalMonicCoefficients_sixNodeExternal_eq_fiveNodeFace
    (r : ℕ) {lam w : Fin 6 → ℝ} (eta : κ → ℝ) (E : κ → ℝ)
    {alpha : Fin 6} (hzero : w alpha = 0) :
    generalMonicCoefficients r (sixNodeExternalAmbientSpectrum lam eta)
        (sixNodeExternalAmbientWeight w E) =
      generalMonicCoefficients r
        (fiveNodeExternalAmbientSpectrum
          (sixNodeFaceSpectrum alpha lam) eta)
        (fiveNodeExternalAmbientWeight
          (sixNodeFaceRestriction alpha w) E) := by
  unfold generalMonicCoefficients
  rw [finiteMomentGram_sixNodeExternal_eq_fiveNodeFace r eta E hzero,
    generalMonicMomentTail_sixNodeExternal_eq_fiveNodeFace r eta E hzero]

theorem threeStepWeightPolynomial_sixNodeExternal_eq_fiveNodeFace
    {lam w : Fin 6 → ℝ} (eta : κ → ℝ) (E : κ → ℝ)
    {alpha : Fin 6} (hzero : w alpha = 0) :
    threeStepWeightPolynomial (sixNodeExternalAmbientSpectrum lam eta)
        (sixNodeExternalAmbientWeight w E) =
      threeStepWeightPolynomial
        (fiveNodeExternalAmbientSpectrum
          (sixNodeFaceSpectrum alpha lam) eta)
        (fiveNodeExternalAmbientWeight
          (sixNodeFaceRestriction alpha w) E) := by
  unfold threeStepWeightPolynomial
  rw [generalMonicCoefficients_sixNodeExternal_eq_fiveNodeFace
    3 eta E hzero]

theorem finiteMomentGram_raw_sixNodeExternal_eq_fiveNodeFace
    {lam w : Fin 6 → ℝ} (eta : κ → ℝ) (E : κ → ℝ)
    {alpha : Fin 6} (hzero : w alpha = 0) :
    let lam6A := sixNodeExternalAmbientSpectrum lam eta
    let w6A := sixNodeExternalAmbientWeight w E
    let lam5A := fiveNodeExternalAmbientSpectrum
      (sixNodeFaceSpectrum alpha lam) eta
    let w5A := fiveNodeExternalAmbientWeight
      (sixNodeFaceRestriction alpha w) E
    finiteMomentGram 3 lam6A
        (threeStepUnnormalizedNextWeight lam6A w6A) =
      finiteMomentGram 3 lam5A
        (threeStepUnnormalizedNextWeight lam5A w5A) := by
  dsimp only
  let P6 := threeStepWeightPolynomial
    (sixNodeExternalAmbientSpectrum lam eta)
    (sixNodeExternalAmbientWeight w E)
  let P5 := threeStepWeightPolynomial
    (fiveNodeExternalAmbientSpectrum (sixNodeFaceSpectrum alpha lam) eta)
    (fiveNodeExternalAmbientWeight (sixNodeFaceRestriction alpha w) E)
  have hP : P6 = P5 := by
    simpa [P6, P5] using
      threeStepWeightPolynomial_sixNodeExternal_eq_fiveNodeFace
        eta E hzero
  ext j l
  simp only [finiteMomentGram, Fintype.sum_sum_type,
    threeStepUnnormalizedNextWeight]
  congr 1
  · rw [sum_fin_six_eq_face_of_eq_zero alpha
      (fun i ↦
        sixNodeExternalAmbientWeight w E (Sum.inl i) *
            P6.eval
                (sixNodeExternalAmbientSpectrum lam eta (Sum.inl i)) ^ 2 *
          sixNodeExternalAmbientSpectrum lam eta (Sum.inl i) ^
            ((j : ℕ) + (l : ℕ))) (by
        simp [sixNodeExternalAmbientWeight, hzero])]
    rw [hP]
    rfl
  · rw [threeStepWeightPolynomial_sixNodeExternal_eq_fiveNodeFace
      eta E hzero]
    rfl

theorem generalMonicMomentTail_raw_sixNodeExternal_eq_fiveNodeFace
    {lam w : Fin 6 → ℝ} (eta : κ → ℝ) (E : κ → ℝ)
    {alpha : Fin 6} (hzero : w alpha = 0) :
    let lam6A := sixNodeExternalAmbientSpectrum lam eta
    let w6A := sixNodeExternalAmbientWeight w E
    let lam5A := fiveNodeExternalAmbientSpectrum
      (sixNodeFaceSpectrum alpha lam) eta
    let w5A := fiveNodeExternalAmbientWeight
      (sixNodeFaceRestriction alpha w) E
    generalMonicMomentTail 3 lam6A
        (threeStepUnnormalizedNextWeight lam6A w6A) =
      generalMonicMomentTail 3 lam5A
        (threeStepUnnormalizedNextWeight lam5A w5A) := by
  dsimp only
  let P6 := threeStepWeightPolynomial
    (sixNodeExternalAmbientSpectrum lam eta)
    (sixNodeExternalAmbientWeight w E)
  let P5 := threeStepWeightPolynomial
    (fiveNodeExternalAmbientSpectrum (sixNodeFaceSpectrum alpha lam) eta)
    (fiveNodeExternalAmbientWeight (sixNodeFaceRestriction alpha w) E)
  have hP : P6 = P5 := by
    simpa [P6, P5] using
      threeStepWeightPolynomial_sixNodeExternal_eq_fiveNodeFace
        eta E hzero
  funext j
  simp only [generalMonicMomentTail, Fintype.sum_sum_type,
    threeStepUnnormalizedNextWeight]
  congr 1
  · rw [sum_fin_six_eq_face_of_eq_zero alpha
      (fun i ↦
        sixNodeExternalAmbientWeight w E (Sum.inl i) *
            P6.eval
                (sixNodeExternalAmbientSpectrum lam eta (Sum.inl i)) ^ 2 *
          sixNodeExternalAmbientSpectrum lam eta (Sum.inl i) ^
            (3 + (j : ℕ))) (by
        simp [sixNodeExternalAmbientWeight, hzero])]
    rw [hP]
    rfl
  · rw [threeStepWeightPolynomial_sixNodeExternal_eq_fiveNodeFace
      eta E hzero]
    rfl

theorem threeStepWeightPolynomial_raw_sixNodeExternal_eq_fiveNodeFace
    {lam w : Fin 6 → ℝ} (eta : κ → ℝ) (E : κ → ℝ)
    {alpha : Fin 6} (hzero : w alpha = 0) :
    let lam6A := sixNodeExternalAmbientSpectrum lam eta
    let w6A := sixNodeExternalAmbientWeight w E
    let lam5A := fiveNodeExternalAmbientSpectrum
      (sixNodeFaceSpectrum alpha lam) eta
    let w5A := fiveNodeExternalAmbientWeight
      (sixNodeFaceRestriction alpha w) E
    threeStepWeightPolynomial lam6A
        (threeStepUnnormalizedNextWeight lam6A w6A) =
      threeStepWeightPolynomial lam5A
        (threeStepUnnormalizedNextWeight lam5A w5A) := by
  dsimp only
  unfold threeStepWeightPolynomial generalMonicCoefficients
  rw [finiteMomentGram_raw_sixNodeExternal_eq_fiveNodeFace eta E hzero,
    generalMonicMomentTail_raw_sixNodeExternal_eq_fiveNodeFace eta E hzero]

/-! ## Exact returned-shape incidence -/

theorem sixNodeExternalReturnedCoreShape_face_eq_fiveNode
    {lam w : Fin 6 → ℝ} (eta : κ → ℝ) (E : κ → ℝ)
    {alpha : Fin 6} (hzero : w alpha = 0) (i : Fin 5) :
    sixNodeExternalReturnedCoreShape lam eta w E
        (alpha.succAbove i) =
      fiveNodeExternalReturnedCoreShape
        (sixNodeFaceSpectrum alpha lam) eta
        (sixNodeFaceRestriction alpha w) E i := by
  unfold sixNodeExternalReturnedCoreShape
    sixNodeExternalCoreRestriction
    fiveNodeExternalReturnedCoreShape
    fiveNodeExternalCoreRestriction
    threeStepUnnormalizedReturnShape
  rw [threeStepWeightPolynomial_sixNodeExternal_eq_fiveNodeFace
      eta E hzero,
    threeStepWeightPolynomial_raw_sixNodeExternal_eq_fiveNodeFace
      eta E hzero]
  rfl

theorem sixNodeExternalReturnedCoreShape_deleted_eq_zero
    {lam w : Fin 6 → ℝ} (eta : κ → ℝ) (E : κ → ℝ)
    {alpha : Fin 6} (hzero : w alpha = 0) :
    sixNodeExternalReturnedCoreShape lam eta w E alpha = 0 := by
  unfold sixNodeExternalReturnedCoreShape
    sixNodeExternalCoreRestriction
    threeStepUnnormalizedReturnShape
  simp [sixNodeExternalAmbientWeight, hzero]

/-- After the common return scale is removed, the six-node returned chart
restricts to the adjacent five-node returned chart. -/
theorem sixNodeExternalReturnedCoreChart_face_eq_fiveNodeRescaled
    {lam w : Fin 6 → ℝ} (eta : κ → ℝ) (E : κ → ℝ)
    {alpha : Fin 6} (hzero : w alpha = 0) (i : Fin 5) :
    sixNodeExternalReturnedCoreChart lam eta w E
        (alpha.succAbove i) =
      fiveNodeExternalReturnedCoreRescaled
        (sixNodeFaceSpectrum alpha lam) eta
        (sixNodeFaceRestriction alpha w)
        (threeStepWeightEnergy lam w) E i := by
  rw [sixNodeExternalReturnedCoreChart,
    fiveNodeExternalReturnedCoreRescaled,
    sixNodeExternalReturnedCoreShape_face_eq_fiveNode eta E hzero i]
  ring

theorem sixNodeExternalReturnedCoreChart_deleted_eq_zero
    {lam w : Fin 6 → ℝ} (eta : κ → ℝ) (E : κ → ℝ)
    {alpha : Fin 6} (hzero : w alpha = 0) :
    sixNodeExternalReturnedCoreChart lam eta w E alpha = 0 := by
  simp [sixNodeExternalReturnedCoreChart,
    sixNodeExternalReturnedCoreShape_deleted_eq_zero eta E hzero]

/-- On a deleted-coordinate fixed face, the normalized zero-external return
has exactly its incoming value. This is the base-value half of the six-node normal form;
only the retained five-node product identity and nonzero common energy are
needed. -/
theorem sixNodeExternalReturnedCoreChart_zero_of_faceProduct
    {lam w : Fin 6 → ℝ} (eta : κ → ℝ) {alpha : Fin 6}
    (hzero : w alpha = 0)
    (hH : threeStepWeightEnergy lam w ≠ 0)
    (hproduct : ∀ i : Fin 5,
      (threeStepWeightPolynomial (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha w)).eval
            (sixNodeFaceSpectrum alpha lam i) *
        (threeStepWeightPolynomial (sixNodeFaceSpectrum alpha lam)
          (threeStepUnnormalizedNextWeight
            (sixNodeFaceSpectrum alpha lam)
            (sixNodeFaceRestriction alpha w))).eval
              (sixNodeFaceSpectrum alpha lam i) =
        threeStepWeightEnergy lam w) :
    sixNodeExternalReturnedCoreChart lam eta w 0 = w := by
  funext i
  refine alpha.succAboveCases ?_ (fun j ↦ ?_) i
  · rw [sixNodeExternalReturnedCoreChart_deleted_eq_zero eta 0 hzero,
      hzero]
  · rw [sixNodeExternalReturnedCoreChart_face_eq_fiveNodeRescaled
      eta 0 hzero j]
    exact congrFun
      (fiveNodeExternalReturnedCoreRescaled_zero_of_product
        (eta := eta) hH hproduct) j

/-- Joint-parameter spelling of the preceding face base value. -/
theorem sixNodeExternalReturnedCoreJointChart_zero_of_faceProduct
    {lam w : Fin 6 → ℝ} (eta : κ → ℝ) {alpha : Fin 6} (t : ℝ)
    (hzero : w alpha = 0)
    (hH : threeStepWeightEnergy lam w ≠ 0)
    (hproduct : ∀ i : Fin 5,
      (threeStepWeightPolynomial (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha w)).eval
            (sixNodeFaceSpectrum alpha lam i) *
        (threeStepWeightPolynomial (sixNodeFaceSpectrum alpha lam)
          (threeStepUnnormalizedNextWeight
            (sixNodeFaceSpectrum alpha lam)
            (sixNodeFaceRestriction alpha w))).eval
              (sixNodeFaceSpectrum alpha lam i) =
        threeStepWeightEnergy lam w) :
    sixNodeExternalReturnedCoreJointChart lam eta ((w, t), 0) = w := by
  exact sixNodeExternalReturnedCoreChart_zero_of_faceProduct
    eta hzero hH hproduct

end

end ProofProject
