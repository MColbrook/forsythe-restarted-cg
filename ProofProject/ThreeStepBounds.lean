module

public import ProofProject.ThreeStepContinuity
public import ProofProject.TwoStepOmega

@[expose] public section


/-!
# Compact regular bounds for restart three

Once the cubic moment determinant has a positive late lower bound, one compact
set simultaneously controls every evaluation entering double orthogonality
and the inverse moment matrix entering the coefficient solve.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter Set

variable {ι : Type*} [Fintype ι]

def threeStepRegularCompactSet (lam : ι → ℝ) (δ : ℝ) : Set (ι → ℝ) :=
  signedUnitCube ι ∩
    {z | δ ≤ (finiteMomentGram 3 lam (spectralWeight z)).det}

theorem isCompact_threeStepRegularCompactSet (lam : ι → ℝ) (δ : ℝ) :
    IsCompact (threeStepRegularCompactSet lam δ) := by
  apply isCompact_signedUnitCube.inter_right
  exact isClosed_Ici.preimage
    (continuous_det_finiteMomentGram_spectralWeight 3 lam)

def threeStepEvaluationBoundFunctional (lam z : ι → ℝ) : ℝ :=
  ∑ i, ∑ j : Fin 3,
    |threeStepEval lam z (lam i) * lam i ^ (j : ℕ)|

theorem threeStepEvaluationBoundFunctional_nonneg (lam z : ι → ℝ) :
    0 ≤ threeStepEvaluationBoundFunctional lam z := by
  unfold threeStepEvaluationBoundFunctional
  positivity

theorem continuousOn_threeStepEvaluationBoundFunctional
    (lam : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (threeStepEvaluationBoundFunctional lam)
      (threeStepRegularCompactSet lam δ) := by
  intro z hz
  have hdet : (finiteMomentGram 3 lam (spectralWeight z)).det ≠ 0 :=
    ne_of_gt (hδ.trans_le hz.2)
  apply ContinuousAt.continuousWithinAt
  unfold threeStepEvaluationBoundFunctional ContinuousAt
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact ((continuousAt_threeStepEval lam hdet (lam i)).mul
    tendsto_const_nhds).abs

theorem abs_threeStepEval_mul_pow_le_evaluationBoundFunctional
    (lam z : ι → ℝ) (i : ι) (j : Fin 3) :
    |threeStepEval lam z (lam i) * lam i ^ (j : ℕ)| ≤
      threeStepEvaluationBoundFunctional lam z := by
  unfold threeStepEvaluationBoundFunctional
  calc
    |threeStepEval lam z (lam i) * lam i ^ (j : ℕ)| ≤
        ∑ j' : Fin 3,
          |threeStepEval lam z (lam i) * lam i ^ (j' : ℕ)| := by
      exact Finset.single_le_sum
        (f := fun j' : Fin 3 ↦
          |threeStepEval lam z (lam i) * lam i ^ (j' : ℕ)|)
        (fun j' _ ↦ abs_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j' : Fin 3,
          |threeStepEval lam z (lam i') * lam i' ^ (j' : ℕ)| := by
      exact Finset.single_le_sum
        (f := fun i' : ι ↦ ∑ j' : Fin 3,
          |threeStepEval lam z (lam i') * lam i' ^ (j' : ℕ)|)
        (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ abs_nonneg _)
        (Finset.mem_univ i)

theorem threeStepOrbit_eventually_evaluation_bound_of_det_ge
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hunit : ∀ k, ∑ i, y k i ^ 2 = 1)
    {δ : ℝ} (hδ : 0 < δ)
    (hδlate : ∀ᶠ k in atTop,
      δ ≤ (finiteMomentGram 3 lam (spectralWeight (y k))).det) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k in atTop,
      threeStepEvaluationBoundFunctional lam (y k) ≤ B := by
  let K := threeStepRegularCompactSet lam δ
  have hK : IsCompact K := isCompact_threeStepRegularCompactSet lam δ
  have hcont : ContinuousOn (threeStepEvaluationBoundFunctional lam) K :=
    continuousOn_threeStepEvaluationBoundFunctional lam hδ
  obtain ⟨M, hM⟩ := hK.bddAbove_image hcont
  let B := max 1 M
  refine ⟨B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  filter_upwards [hδlate] with k hk
  apply (hM (mem_image_of_mem _ ?_)).trans (le_max_right _ _)
  exact ⟨sum_sq_one_mem_signedUnitCube (hunit k), hk⟩

theorem threeStepOrbit_eventually_inverse_bound_of_det_ge
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hunit : ∀ k, ∑ i, y k i ^ 2 = 1)
    {δ : ℝ} (hδ : 0 < δ)
    (hδlate : ∀ᶠ k in atTop,
      δ ≤ (finiteMomentGram 3 lam (spectralWeight (y k))).det) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
      (finiteMomentGram 3 lam (spectralWeight (y k)))⁻¹ *
          finiteMomentGram 3 lam (spectralWeight (y k)) = 1 ∧
      matrixAbsSum
          (finiteMomentGram 3 lam (spectralWeight (y k)))⁻¹ ≤ C := by
  let K := threeStepRegularCompactSet lam δ
  have hK : IsCompact K := isCompact_threeStepRegularCompactSet lam δ
  have hdet (z : ι → ℝ) (hz : z ∈ K) :
      (finiteMomentGram 3 lam (spectralWeight z)).det ≠ 0 := by
    exact ne_of_gt (hδ.trans_le hz.2)
  have hcont : ContinuousOn
      (fun z : ι → ℝ ↦
        matrixAbsSum (finiteMomentGram 3 lam (spectralWeight z))⁻¹) K := by
    intro z hz
    exact ((continuous_matrixAbsSum (m := Fin 3) (n := Fin 3)).continuousAt.comp
      ((continuousAt_finiteMomentGram_inv lam (hdet z hz)).comp
        continuous_spectralWeight.continuousAt)).continuousWithinAt
  obtain ⟨M, hM⟩ := hK.bddAbove_image hcont
  let C := max 1 M
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  filter_upwards [hδlate] with k hk
  have hyK : y k ∈ K :=
    ⟨sum_sq_one_mem_signedUnitCube (hunit k), hk⟩
  constructor
  · exact Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr (hdet (y k) hyK))
  · exact (hM (mem_image_of_mem _ hyK)).trans (le_max_right _ _)

end

end ProofProject
