module

public import ProofProject.FiveNodeCompletionZeroExternalUnforced

@[expose] public section


/-!
# A normalized current-pivot normal has zero return jet

On a positive five-node fixed sheet the continued affine normal at the
current recovery pivot vanishes. Its two-block return increment has zero
first jet. Dividing the current and returned values by their respective
nonzero moving gaps preserves that cancellation. This is the reflected
one-face calculation needed by the lower-deleted branch of the exceptional-face coefficient.
-/

namespace ProofProject

noncomputable section

open Polynomial

set_option maxHeartbeats 5000000

/-- The current-pivot normal divided by the oriented gap from an auxiliary
root to the current recovery pivot. -/
def fiveNodeCurrentPivotNormalizedNormal
    (mu : Fin 5 → ℝ) (alpha : ℝ) (w : Fin 5 → ℝ) : ℝ :=
  fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha w /
    (alpha - fiveNodeCurrentRecoveryPivot mu w)

/-- The normalized current-pivot normal is smooth on the regular locus as
soon as its oriented pivot gap is nonzero. -/
theorem contDiffAt_fiveNodeCurrentPivotNormalizedNormal_of_regular
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (alpha : ℝ)
    (hdet : (finiteMomentGram 3 mu w).det ≠ 0)
    (henergy : threeStepWeightEnergy mu w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 mu (threeStepWeightMap mu w)).det ≠ 0)
    (hgap : alpha ≠ fiveNodeCurrentRecoveryPivot mu w) :
    ContDiffAt ℝ ⊤
      (fiveNodeCurrentPivotNormalizedNormal mu alpha) w := by
  unfold fiveNodeCurrentPivotNormalizedNormal
  have hnum :=
    contDiffAt_fiveNodeContinuedFactorNormalAtCurrentPivot_of_regular
      hmu alpha hdet henergy hdetNext
  have hden : ContDiffAt ℝ ⊤
      (fun x : Fin 5 → ℝ ↦ alpha - fiveNodeCurrentRecoveryPivot mu x) w :=
    contDiffAt_const.sub
      (contDiffAt_fiveNodeCurrentRecoveryPivot hmu hdet henergy)
  exact hnum.div hden (sub_ne_zero.mpr hgap)

private theorem fderiv_div_apply_of_value_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (v : E)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hfx : f x = 0) (hgx : g x ≠ 0) :
    (fderiv ℝ (fun y ↦ f y / g y) x) v =
      (fderiv ℝ f x) v / g x := by
  have hginv : DifferentiableAt ℝ (fun y ↦ (g y)⁻¹) x :=
    hg.inv hgx
  rw [show (fun y ↦ f y / g y) =
      (fun y ↦ f y * (g y)⁻¹) by rfl]
  rw [fderiv_fun_mul hf hginv]
  simp only [hfx, zero_smul, zero_add, ContinuousLinearMap.smul_apply,
    smul_eq_mul, div_eq_mul_inv]
  ring

/-- At a positive regular five-node state on the current-normal fixed
sheet, the normalized current-pivot normal has zero value and zero complete
first jet after subtracting its two-block return. -/
theorem fiveNodeCurrentPivotNormalizedNormal_returnIncrement_zeroJet
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (alpha : ℝ) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 5, w i = 1)
    (heval : ∀ i, threeStepWeightEval mu w (mu i) ≠ 0)
    (hnormal :
      fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha w = 0)
    (hgap : alpha ≠ fiveNodeCurrentRecoveryPivot mu w) :
    let q := fiveNodeCurrentPivotNormalizedNormal mu alpha
    q (threeStepWeightReturn mu w) - q w = 0 ∧
      fderiv ℝ (fun x ↦ q (threeStepWeightReturn mu x) - q x) w = 0 := by
  dsimp only
  let R : (Fin 5 → ℝ) → (Fin 5 → ℝ) :=
    threeStepWeightReturn mu
  let A : (Fin 5 → ℝ) → ℝ :=
    fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha
  let gap : (Fin 5 → ℝ) → ℝ := fun x ↦
    alpha - fiveNodeCurrentRecoveryPivot mu x
  let q : (Fin 5 → ℝ) → ℝ := fun x ↦ A x / gap x
  obtain ⟨beta, hfixed⟩ :=
    fiveNode_exists_fixedProduct_of_currentFactorNormal_eq_zero
      hmu alpha hw hsum heval hnormal
  have hH : 0 < threeStepWeightEnergy mu w :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  let v := threeStepWeightMap mu w
  have hv : ∀ i, 0 < v i := fun i ↦
    threeStepWeightMap_pos (hw i) (heval i) hH
  have hJ : 0 < threeStepWeightEnergy mu v :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hdet : (finiteMomentGram 3 mu w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hw
  have hdetv : (finiteMomentGram 3 mu v).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hv
  have hreturn : R w = w := by
    simpa [R, v] using
      fiveNode_threeStepWeightReturn_eq_of_regular_fixedSheet
        hH.ne' hJ.ne' hsum hfixed
  have hRdiff : DifferentiableAt ℝ R w :=
    (contDiffAt_threeStepWeightReturn mu hdet hH.ne' hdetv hJ.ne')
      |>.differentiableAt (by simp [R])
  have hAdiff : DifferentiableAt ℝ A w :=
    (contDiffAt_fiveNodeContinuedFactorNormalAtCurrentPivot_of_regular
      hmu alpha hdet hH.ne' hdetv).differentiableAt (by simp [A])
  have hgapdiff : DifferentiableAt ℝ gap w := by
    exact (contDiffAt_const.sub
      (contDiffAt_fiveNodeCurrentRecoveryPivot hmu hdet hH.ne'))
        |>.differentiableAt (by simp [gap])
  have hARdiff : DifferentiableAt ℝ (A ∘ R) w := by
    have hout : DifferentiableAt ℝ A (R w) := by
      rw [hreturn]
      exact hAdiff
    exact hout.comp w hRdiff
  have hgapRdiff : DifferentiableAt ℝ (gap ∘ R) w := by
    have hout : DifferentiableAt ℝ gap (R w) := by
      rw [hreturn]
      exact hgapdiff
    exact hout.comp w hRdiff
  have hgapNe : gap w ≠ 0 := sub_ne_zero.mpr hgap
  have hgapRNe : (gap ∘ R) w ≠ 0 := by
    rw [Function.comp_apply, hreturn]
    exact hgapNe
  have hAw : A w = 0 := by simpa [A] using hnormal
  have hARw : (A ∘ R) w = 0 := by
    rw [Function.comp_apply, hreturn]
    exact hAw
  have hqdiff : DifferentiableAt ℝ q w := by
    change DifferentiableAt ℝ (A * gap⁻¹) w
    exact hAdiff.mul (hgapdiff.inv hgapNe)
  have hqRdiff : DifferentiableAt ℝ (q ∘ R) w := by
    have hout : DifferentiableAt ℝ q (R w) := by
      rw [hreturn]
      exact hqdiff
    exact hout.comp w hRdiff
  have hAincrement : fderiv ℝ (fun x ↦ A (R x) - A x) w = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    exact
      fiveNodeContinuedFactorNormalAtCurrentPivot_returnIncrement_fderiv_apply_eq_zero
        hmu alpha beta hw hsum heval hfixed (z := z)
  constructor
  · change q (R w) - q w = 0
    rw [hreturn, sub_self]
  · change fderiv ℝ (fun x ↦ q (R x) - q x) w = 0
    apply ContinuousLinearMap.ext
    intro z
    change (fderiv ℝ (fun x ↦ (q ∘ R) x - q x) w) z = (0 : ℝ)
    rw [fderiv_fun_sub hqRdiff hqdiff, sub_apply]
    have hreturned := fderiv_div_apply_of_value_zero z
      hARdiff hgapRdiff hARw hgapRNe
    have hcurrent := fderiv_div_apply_of_value_zero z
      hAdiff hgapdiff hAw hgapNe
    have hreturned' : (fderiv ℝ (q ∘ R) w) z =
        (fderiv ℝ (A ∘ R) w) z / (gap ∘ R) w := by
      change (fderiv ℝ (fun y ↦ (A ∘ R) y / (gap ∘ R) y) w) z = _
      exact hreturned
    have hcurrent' : (fderiv ℝ q w) z =
        (fderiv ℝ A w) z / gap w := by
      change (fderiv ℝ (fun y ↦ A y / gap y) w) z = _
      exact hcurrent
    rw [hreturned', hcurrent']
    have hcomp := congrArg (fun L : (Fin 5 → ℝ) →L[ℝ] ℝ ↦ L z)
      hAincrement
    rw [ContinuousLinearMap.zero_apply] at hcomp
    have hderivEq : (fderiv ℝ (A ∘ R) w) z =
        (fderiv ℝ A w) z := by
      have hsub := hcomp
      change (fderiv ℝ (fun x ↦ (A ∘ R) x - A x) w) z = 0 at hsub
      rw [fderiv_fun_sub hARdiff hAdiff, sub_apply] at hsub
      linarith
    rw [hderivEq]
    have hgapEq : (gap ∘ R) w = gap w := by rw [Function.comp_apply, hreturn]
    rw [hgapEq]
    ring

end

end ProofProject
