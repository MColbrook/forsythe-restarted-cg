module

public import ProofProject.FiveNodeCompletionDistinctRawData
public import ProofProject.SixNodeFiveNodeZeroDeletion

@[expose] public section


/-!
# The virtual six-node factor chart on a five-node face

For a missing root distinct from the retained spectrum, adjoining it with
zero weight makes the explicit recovered six-node quadratic exactly
`(X - theta) (X - alpha)`, where `theta` is the endpoint-safe five-node
recovery pivot. This is the exact coordinate identification needed before
the transverse normal can be evaluated on the actual face return.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- Deleting the last coordinate of the virtual spectrum recovers the
original five-node spectrum. -/
@[simp] theorem sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum
    (mu : Fin 5 → ℝ) (alpha : ℝ) :
    sixNodeFaceSpectrum (Fin.last 5) (fiveNodeVirtualSpectrum mu alpha) = mu := by
  funext i
  rw [sixNodeFaceSpectrum_apply, Fin.succAbove_last]
  exact fiveNodeVirtualSpectrum_castSucc mu alpha i

/-- The same deletion for a virtual zero weight. -/
@[simp] theorem sixNodeFaceRestriction_last_fiveNodeVirtualWeight
    (w : Fin 5 → ℝ) :
    sixNodeFaceRestriction (Fin.last 5) (fiveNodeVirtualWeight w) = w := by
  funext i
  rw [sixNodeFaceRestriction_apply, Fin.succAbove_last]
  exact fiveNodeVirtualWeight_castSucc w i

/-- Exact recovered-quadratic identification on the virtual five-node
face. -/
theorem sixNodeExplicitRecoveredQuadratic_fiveNodeVirtualWeight
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {alpha : ℝ} (halpha : ∀ i, alpha ≠ mu i)
    (hw : ∀ i, 0 < w i) :
    sixNodeExplicitRecoveredQuadratic
        (fiveNodeVirtualSpectrum mu alpha) (fiveNodeVirtualWeight w) =
      (X - C (fiveNodeCurrentRecoveryPivot mu w)) * (X - C alpha) := by
  let theta := fiveNodeCurrentRecoveryPivot mu w
  let H := threeStepWeightEnergy mu w
  have hdet : (finiteMomentGram 3 mu w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hw
  have horth : ∀ j : Fin 3,
      ∑ i : Fin 5, w i *
          generalMonicEval 3 (generalMonicCoefficients 3 mu w) (mu i) *
            mu i ^ (j : ℕ) = 0 :=
    generalMonicCoefficients_orthogonal 3 mu w hdet
  have hH : 0 < H := by
    simpa [H] using fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have htheta : theta = fiveNodePivot mu w :=
    fiveNodeCurrentRecoveryPivot_eq_pivot hmu hw
  have hrecovery (i : Fin 5) :
      w i * threeStepWeightEval mu w (mu i) =
        H * fiveNodeNodalWeight mu i * (mu i - theta) := by
    rw [htheta]
    simpa [H, threeStepWeightEval, threeStepWeightEnergy,
      cubicMonicEnergy, generalMonicEnergy] using
      fiveNode_cubic_recovery_pivot hmu hw horth hH i
  let target : ℝ[X] := (X - C theta) * (X - C alpha)
  have hvalue (j : Fin 3) :
      sixNodeRecoveredNodalValue
          (fiveNodeVirtualSpectrum mu alpha) (fiveNodeVirtualWeight w)
            (sixNodeRecoveryIndex j) =
        target.eval
          ((fiveNodeVirtualSpectrum mu alpha ∘ sixNodeRecoveryIndex) j) := by
    let i : Fin 5 := ⟨j, by omega⟩
    have hidx : sixNodeRecoveryIndex j = i.castSucc := by
      apply Fin.ext
      rfl
    have hzero : fiveNodeVirtualWeight w (Fin.last 5) = 0 :=
      fiveNodeVirtualWeight_last w
    have hc : fiveNodeNodalWeight mu i ≠ 0 :=
      fiveNode_nodalWeight_ne_zero hmu i
    have hgap : mu i - alpha ≠ 0 := sub_ne_zero.mpr (Ne.symm (halpha i))
    rw [sixNodeRecoveredNodalValue, hidx]
    unfold threeStepWeightEval
    rw [generalMonicCoefficients_sixNode_eq_face_of_weight_eq_zero 3 hzero,
      threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero hzero]
    simp only [sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum,
      sixNodeFaceRestriction_last_fiveNodeVirtualWeight,
      fiveNodeVirtualSpectrum_castSucc, fiveNodeVirtualWeight_castSucc]
    rw [sixNodeNodalWeight_fiveNodeVirtualSpectrum_castSucc hmu halpha i]
    have hrecovery' := hrecovery i
    unfold threeStepWeightEval at hrecovery'
    rw [hrecovery']
    simp only [Function.comp_apply, hidx,
      fiveNodeVirtualSpectrum_castSucc]
    dsimp only [H]
    field_simp [hH.ne', hc, hgap]
    simp [target, i]
    have hE : threeStepWeightEnergy mu w ≠ 0 := by
      simpa [H] using hH.ne'
    field_simp [hE]
  unfold sixNodeExplicitRecoveredQuadratic
  change Lagrange.interpolate Finset.univ
      (fiveNodeVirtualSpectrum mu alpha ∘ sixNodeRecoveryIndex)
      (fun j ↦ sixNodeRecoveredNodalValue
        (fiveNodeVirtualSpectrum mu alpha) (fiveNodeVirtualWeight w)
          (sixNodeRecoveryIndex j)) = _
  rw [show (fun j ↦ sixNodeRecoveredNodalValue
      (fiveNodeVirtualSpectrum mu alpha) (fiveNodeVirtualWeight w)
        (sixNodeRecoveryIndex j)) =
      fun j ↦ target.eval
        ((fiveNodeVirtualSpectrum mu alpha ∘ sixNodeRecoveryIndex) j) by
    funext j
    exact hvalue j]
  have hnodes : Set.InjOn
      (fiveNodeVirtualSpectrum mu alpha ∘ sixNodeRecoveryIndex)
      (Finset.univ : Finset (Fin 3)) := by
    exact ((fiveNodeVirtualSpectrum_injective hmu halpha).comp
      sixNodeRecoveryIndex_injective).injOn
  have hdegree : target.degree <
      ((Finset.univ : Finset (Fin 3)).card : WithBot ℕ) := by
    dsimp only [target]
    rw [degree_mul, degree_X_sub_C, degree_X_sub_C]
    norm_num
  exact (Lagrange.eq_interpolate hnodes hdegree).symm

end

end ProofProject
