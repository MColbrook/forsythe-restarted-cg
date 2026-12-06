module

public import ProofProject.FiveNodeCompletionTransverseSignGeometry
public import ProofProject.FiveNodeCompletionExternalMassModel

@[expose] public section


/-!
# The transverse coordinate on the actual completion tail

This module puts the source coordinates `a`, `e`, and
`q = sign (alpha - theta) * e` on the ordered completion retraction. The
main identity below is exact: the finite-external returned core represents
the next retraction up to a positive common scale, and the virtual
six-node factor normal is invariant under that scale.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped Topology

set_option maxHeartbeats 5000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual-tail intrinsic normal `a_n`. -/
def fiveNodeCompletionActualTransverseA
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (alpha : ℝ) (n : ℕ) : ℝ :=
  fiveNodeVirtualTransverseA
    (orderedCompletionSpectrum hlam data hcard) alpha
    (orderedCompletionRetraction hlam data hcard n)

/-- The actual-tail source normal `e_n`. -/
def fiveNodeCompletionActualTransverseE
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (alpha : ℝ) (n : ℕ) : ℝ :=
  fiveNodeVirtualTransverseE
    (orderedCompletionSpectrum hlam data hcard) alpha
    (orderedCompletionRetraction hlam data hcard n)

/-- The actual-tail adapted one-sided normal `q_n`. -/
def fiveNodeCompletionActualTransverseQ
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (alpha : ℝ) (n : ℕ) : ℝ :=
  fiveNodeVirtualTransverseQ
    (orderedCompletionSpectrum hlam data hcard) alpha
    (orderedCompletionRetraction hlam data hcard n)

/-- The actual external squared masses at even completion time. -/
def fiveNodeCompletionActualExternalMass
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y) (n : ℕ) : ι → ℝ :=
  fiveNodeCompletionExternalMass data (spectralWeight (y (2 * n)))

/-- The endpoint-safe recovery pivot, like the reciprocal pivot, is
unchanged by a common nonzero scale of all five weights. -/
theorem fiveNodeCurrentRecoveryPivot_const_mul
    {mu w : Fin 5 → ℝ} {c : ℝ}
    (hc : c ≠ 0)
    (hdet : (finiteMomentGram 3 mu w).det ≠ 0)
    (hdetScaled :
      (finiteMomentGram 3 mu (fun i ↦ c * w i)).det ≠ 0) :
    fiveNodeCurrentRecoveryPivot mu (fun i ↦ c * w i) =
      fiveNodeCurrentRecoveryPivot mu w := by
  unfold fiveNodeCurrentRecoveryPivot
  rw [threeStepWeightEval_const_mul hc hdet hdetScaled,
    threeStepWeightEnergy_const_mul hc hdet hdetScaled]
  congr 1
  rw [show (c * w 0 * threeStepWeightEval mu w (mu 0)) /
        (c * threeStepWeightEnergy mu w * fiveNodeNodalWeight mu 0) =
      c * (w 0 * threeStepWeightEval mu w (mu 0)) /
        (c * (threeStepWeightEnergy mu w *
          fiveNodeNodalWeight mu 0)) by ring]
  exact mul_div_mul_left
    (w 0 * threeStepWeightEval mu w (mu 0))
    (threeStepWeightEnergy mu w * fiveNodeNodalWeight mu 0) hc

/-- The finite-external returned core has exactly the same virtual
factor normal as the next ordered retraction. This is the exact
actual-orbit specialization needed before applying a Taylor bound. -/
theorem fiveNodeCompletion_virtualFactorNormal_externalReturn_eq_next
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha : ℝ}
    (halpha : ∀ i,
      alpha ≠ orderedCompletionSpectrum hlam data hcard i)
    (n : ℕ) :
    fiveNodeVirtualFactorNormal
        (orderedCompletionSpectrum hlam data hcard) alpha
        (fiveNodeExternalReturnedCoreRescaled
          (orderedCompletionSpectrum hlam data hcard) lam
          (orderedCompletionRetraction hlam data hcard n) data.energy
          (fiveNodeCompletionActualExternalMass data n)) =
      fiveNodeVirtualFactorNormal
        (orderedCompletionSpectrum hlam data hcard) alpha
        (orderedCompletionRetraction hlam data hcard (n + 1)) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let wNext := orderedCompletionRetraction hlam data hcard (n + 1)
  let lam6 := fiveNodeVirtualSpectrum mu alpha
  let w6 := fiveNodeVirtualWeight wNext
  obtain ⟨c, hc, hreturned⟩ :=
    fiveNodeCompletion_externalReturnedCoreRescaled_eq_pos_mul_next
      hlam hblock hnonzero data hcard n
  rw [show fiveNodeCompletionActualExternalMass data n =
      fiveNodeCompletionExternalMass data
        (spectralWeight (y (2 * n))) by rfl,
    hreturned]
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hlam6 : Function.Injective lam6 := by
    exact fiveNodeVirtualSpectrum_injective hmu (by
      simpa only [mu] using halpha)
  have hwNext : ∀ i, 0 < wNext i := by
    intro i
    exact data.ordered_retraction_pos_of_spectralWeight_ne_zero
      hlam (fun k j ↦ by
        simpa [spectralWeight] using pow_ne_zero 2 (hnonzero k j))
      hcard (n + 1) i
  have hwScaled : ∀ i, 0 < c * wNext i := fun i ↦
    mul_pos hc (hwNext i)
  have hscaleWeight :
      fiveNodeVirtualWeight (fun i ↦ c * wNext i) =
        fun i ↦ c * w6 i := by
    funext i
    cases i using Fin.lastCases with
    | last =>
        rw [fiveNodeVirtualWeight_last, show w6 (Fin.last 5) = 0 by
          exact fiveNodeVirtualWeight_last wNext]
        ring
    | cast i =>
        rw [fiveNodeVirtualWeight_castSucc,
          show w6 i.castSucc = wNext i by
            exact fiveNodeVirtualWeight_castSucc wNext i]
  have hdet : (finiteMomentGram 3 lam6 w6).det ≠ 0 := by
    have hzero : w6 (Fin.last 5) = 0 :=
      fiveNodeVirtualWeight_last wNext
    rw [finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3 hzero]
    rw [show sixNodeFaceSpectrum (Fin.last 5) lam6 = mu by
      exact sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum mu alpha]
    rw [show sixNodeFaceRestriction (Fin.last 5) w6 = wNext by
      exact sixNodeFaceRestriction_last_fiveNodeVirtualWeight wNext]
    exact finiteMomentGram_three_det_ne_zero_of_positive_five hmu hwNext
  have hdetScaled :
      (finiteMomentGram 3 lam6 (fun i ↦ c * w6 i)).det ≠ 0 := by
    have hzero : (fun i ↦ c * w6 i) (Fin.last 5) = 0 := by
      change c * w6 (Fin.last 5) = 0
      rw [show w6 (Fin.last 5) = 0 by
        exact fiveNodeVirtualWeight_last wNext]
      ring
    have hface :
        sixNodeFaceRestriction (Fin.last 5) (fun i ↦ c * w6 i) =
          fun i ↦ c * wNext i := by
      funext i
      rw [sixNodeFaceRestriction_apply, Fin.succAbove_last]
      exact congrArg (fun t : ℝ ↦ c * t)
        (fiveNodeVirtualWeight_castSucc wNext i)
    rw [finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3
      hzero]
    rw [show sixNodeFaceSpectrum (Fin.last 5) lam6 = mu by
      exact sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum mu alpha,
      hface]
    exact finiteMomentGram_three_det_ne_zero_of_positive_five hmu hwScaled
  have henergy : threeStepWeightEnergy lam6 w6 ≠ 0 := by
    have hzero : w6 (Fin.last 5) = 0 :=
      fiveNodeVirtualWeight_last wNext
    rw [threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero hzero]
    rw [show sixNodeFaceSpectrum (Fin.last 5) lam6 = mu by
      exact sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum mu alpha]
    rw [show sixNodeFaceRestriction (Fin.last 5) w6 = wNext by
      exact sixNodeFaceRestriction_last_fiveNodeVirtualWeight wNext]
    exact (fiveNode_threeStepWeightEnergy_pos_of_positive hmu hwNext).ne'
  unfold fiveNodeVirtualFactorNormal
  rw [hscaleWeight]
  exact sixNodeExplicitFactorNormal_const_mul
    hlam6 hc.ne' hdet hdetScaled henergy

/-- The same positive scale leaves the endpoint-safe recovery pivot
unchanged. -/
theorem fiveNodeCompletion_currentRecoveryPivot_externalReturn_eq_next
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (n : ℕ) :
    fiveNodeCurrentRecoveryPivot
        (orderedCompletionSpectrum hlam data hcard)
        (fiveNodeExternalReturnedCoreRescaled
          (orderedCompletionSpectrum hlam data hcard) lam
          (orderedCompletionRetraction hlam data hcard n) data.energy
          (fiveNodeCompletionActualExternalMass data n)) =
      fiveNodeCurrentRecoveryPivot
        (orderedCompletionSpectrum hlam data hcard)
        (orderedCompletionRetraction hlam data hcard (n + 1)) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let wNext := orderedCompletionRetraction hlam data hcard (n + 1)
  obtain ⟨c, hc, hreturned⟩ :=
    fiveNodeCompletion_externalReturnedCoreRescaled_eq_pos_mul_next
      hlam hblock hnonzero data hcard n
  rw [show fiveNodeCompletionActualExternalMass data n =
      fiveNodeCompletionExternalMass data
        (spectralWeight (y (2 * n))) by rfl,
    hreturned]
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hwNext : ∀ i, 0 < wNext i := by
    intro i
    exact data.ordered_retraction_pos_of_spectralWeight_ne_zero
      hlam (fun k j ↦ by
        simpa [spectralWeight] using pow_ne_zero 2 (hnonzero k j))
      hcard (n + 1) i
  exact fiveNodeCurrentRecoveryPivot_const_mul hc.ne'
    (finiteMomentGram_three_det_ne_zero_of_positive_five hmu hwNext)
    (finiteMomentGram_three_det_ne_zero_of_positive_five hmu
      (fun i ↦ mul_pos hc (hwNext i)))

/-- Consequently the returned adapted coordinate is `q_{n+1}`. -/
theorem fiveNodeCompletion_virtualTransverseQ_externalReturn_eq_next
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha : ℝ}
    (halpha : ∀ i,
      alpha ≠ orderedCompletionSpectrum hlam data hcard i)
    (n : ℕ) :
    fiveNodeVirtualTransverseQ
        (orderedCompletionSpectrum hlam data hcard) alpha
        (fiveNodeExternalReturnedCoreRescaled
          (orderedCompletionSpectrum hlam data hcard) lam
          (orderedCompletionRetraction hlam data hcard n) data.energy
          (fiveNodeCompletionActualExternalMass data n)) =
      fiveNodeCompletionActualTransverseQ
        hlam data hcard alpha (n + 1) := by
  unfold fiveNodeCompletionActualTransverseQ
    fiveNodeVirtualTransverseQ fiveNodeVirtualTransverseE
    fiveNodeVirtualTransverseGap
  rw [fiveNodeCompletion_currentRecoveryPivot_externalReturn_eq_next
      hlam hblock hnonzero data hcard n,
    fiveNodeCompletion_virtualFactorNormal_externalReturn_eq_next
      hlam hblock hnonzero data hcard halpha n]

end

end ProofProject
