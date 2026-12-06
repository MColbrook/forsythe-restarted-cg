module

public import ProofProject.TwoStepDoubleOrthogonality

@[expose] public section


/-!
# Uniform coefficient and evaluation bounds for restart-two orbits
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter Set

variable {ι : Type*} [Fintype ι]

theorem continuous_spectralMoment_spectralWeight (lam : ι → ℝ) (j : ℕ) :
    Continuous (fun z : ι → ℝ ↦ spectralMoment lam (spectralWeight z) j) := by
  unfold spectralMoment spectralWeight
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).pow 2).mul continuous_const

theorem continuous_twoMomentDet_spectralWeight (lam : ι → ℝ) :
    Continuous (fun z : ι → ℝ ↦ twoMomentDet lam (spectralWeight z)) := by
  unfold twoMomentDet
  exact ((continuous_spectralMoment_spectralWeight lam 0).mul
    (continuous_spectralMoment_spectralWeight lam 2)).sub
      ((continuous_spectralMoment_spectralWeight lam 1).pow 2)

theorem continuousAt_twoMonicEval_spectralWeight (lam : ι → ℝ)
    {z : ι → ℝ} (hdet : twoMomentDet lam (spectralWeight z) ≠ 0) (t : ℝ) :
    ContinuousAt (fun u : ι → ℝ ↦ twoMonicEval lam (spectralWeight u) t) z := by
  have hm (j : ℕ) : ContinuousAt
      (fun u : ι → ℝ ↦ spectralMoment lam (spectralWeight u) j) z :=
    (continuous_spectralMoment_spectralWeight lam j).continuousAt
  have hD : ContinuousAt
      (fun u : ι → ℝ ↦ twoMomentDet lam (spectralWeight u)) z :=
    (continuous_twoMomentDet_spectralWeight lam).continuousAt
  have ha : ContinuousAt
      (fun u : ι → ℝ ↦ twoMonicLinearCoeff lam (spectralWeight u)) z := by
    unfold twoMonicLinearCoeff
    exact (((hm 1).mul (hm 2)).sub ((hm 0).mul (hm 3))).div hD hdet
  have hb : ContinuousAt
      (fun u : ι → ℝ ↦ twoMonicConstantCoeff lam (spectralWeight u)) z := by
    unfold twoMonicConstantCoeff
    exact (((hm 1).mul (hm 3)).sub ((hm 2).pow 2)).div hD hdet
  unfold twoMonicEval
  exact (continuousAt_const.add (ha.mul continuousAt_const)).add hb

def twoStepRegularCompactSet (lam : ι → ℝ) (δ : ℝ) : Set (ι → ℝ) :=
  signedUnitCube ι ∩ {z | δ ≤ twoMomentDet lam (spectralWeight z)}

theorem isCompact_twoStepRegularCompactSet (lam : ι → ℝ) (δ : ℝ) :
    IsCompact (twoStepRegularCompactSet lam δ) := by
  apply isCompact_signedUnitCube.inter_right
  exact isClosed_Ici.preimage (continuous_twoMomentDet_spectralWeight lam)

def twoStepEvaluationBoundFunctional (lam z : ι → ℝ) : ℝ :=
  ∑ i, |twoMonicEval lam (spectralWeight z) (lam i)| * (|lam i| + 1)

theorem continuousOn_twoStepEvaluationBoundFunctional
    (lam : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (twoStepEvaluationBoundFunctional lam)
      (twoStepRegularCompactSet lam δ) := by
  intro z hz
  have hdet : twoMomentDet lam (spectralWeight z) ≠ 0 :=
    ne_of_gt (hδ.trans_le hz.2)
  apply ContinuousAt.continuousWithinAt
  unfold twoStepEvaluationBoundFunctional
  apply tendsto_finsetSum
  intro i _
  exact (continuousAt_twoMonicEval_spectralWeight lam hdet (lam i)).abs.mul
    continuousAt_const

theorem twoStepOrbit_eventually_evaluation_bound
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1))) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k in atTop,
      twoStepEvaluationBoundFunctional lam (y k) ≤ B := by
  obtain ⟨δ, hδ, hδlate⟩ := twoStepOrbit_eventually_det_ge hblock
  let K := twoStepRegularCompactSet lam δ
  have hK : IsCompact K := isCompact_twoStepRegularCompactSet lam δ
  have hcont : ContinuousOn (twoStepEvaluationBoundFunctional lam) K :=
    continuousOn_twoStepEvaluationBoundFunctional lam hδ
  obtain ⟨M, hM⟩ := hK.bddAbove_image hcont
  let B := max 1 M
  refine ⟨B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  filter_upwards [hδlate] with k hk
  apply (hM (mem_image_of_mem _ ?_)).trans (le_max_right _ _)
  refine ⟨sum_sq_one_mem_signedUnitCube (hblock k).1, hk⟩

theorem abs_twoMonicEval_le_evaluationBoundFunctional
    (lam z : ι → ℝ) (i : ι) :
    |twoMonicEval lam (spectralWeight z) (lam i)| ≤
      twoStepEvaluationBoundFunctional lam z := by
  calc
    |twoMonicEval lam (spectralWeight z) (lam i)| ≤
        |twoMonicEval lam (spectralWeight z) (lam i)| * (|lam i| + 1) := by
      nlinarith [abs_nonneg (twoMonicEval lam (spectralWeight z) (lam i)),
        abs_nonneg (lam i)]
    _ ≤ twoStepEvaluationBoundFunctional lam z := by
      unfold twoStepEvaluationBoundFunctional
      exact Finset.single_le_sum
        (f := fun j ↦ |twoMonicEval lam (spectralWeight z) (lam j)| * (|lam j| + 1))
        (fun j _ ↦ mul_nonneg (abs_nonneg _)
          (add_nonneg (abs_nonneg (lam j)) zero_le_one)) (Finset.mem_univ i)

theorem abs_twoMonicEval_mul_lam_le_evaluationBoundFunctional
    (lam z : ι → ℝ) (i : ι) :
    |twoMonicEval lam (spectralWeight z) (lam i) * lam i| ≤
      twoStepEvaluationBoundFunctional lam z := by
  rw [abs_mul]
  calc
    |twoMonicEval lam (spectralWeight z) (lam i)| * |lam i| ≤
        |twoMonicEval lam (spectralWeight z) (lam i)| * (|lam i| + 1) := by
      gcongr
      linarith
    _ ≤ twoStepEvaluationBoundFunctional lam z := by
      unfold twoStepEvaluationBoundFunctional
      exact Finset.single_le_sum
        (f := fun j ↦ |twoMonicEval lam (spectralWeight z) (lam j)| * (|lam j| + 1))
        (fun j _ ↦ mul_nonneg (abs_nonneg _)
          (add_nonneg (abs_nonneg (lam j)) zero_le_one)) (Finset.mem_univ i)

end

end ProofProject
