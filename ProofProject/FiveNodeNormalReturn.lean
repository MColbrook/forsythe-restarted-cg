module

public import ProofProject.FiveNodeReturnPivot

@[expose] public section


/-!
# Exact return of the five-node reciprocal normal

The proof is the elementary rational identity from the five-node parametrization, applied to the
explicit two-block weight profile. No endpoint expansion is used.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

def fiveNodeReturnTail
    (lam w wplus : Fin 5 → ℝ) : ℝ :=
  let theta := fiveNodePivot lam w
  let t := fiveNodePivot lam wplus - theta
  ∑ i : Fin 5, w i /
    ((lam i - theta) ^ 2 * (lam i - theta - t))

theorem fiveNode_normalReturn_of_weight_formula
    {lam w wplus : Fin 5 → ℝ}
    (hwplus : ∀ i, 0 < wplus i)
    (hgap : ∀ i, lam i - fiveNodePivot lam w ≠ 0)
    (hgapPlus : ∀ i, lam i - fiveNodePivot lam wplus ≠ 0)
    (hreturn : ∀ i, wplus i = w i *
      (1 - fiveNodePivotDisplacement lam w /
        (lam i - fiveNodePivot lam w)) ^ 2 /
      fiveNodeReturnNormalization lam w) :
    fiveNodeReturnNormalization lam w *
        fiveNodeMomentNormal lam wplus (fiveNodePivot lam wplus) =
      fiveNodeMomentNormal lam w (fiveNodePivot lam w) +
        ((fiveNodePivot lam wplus - fiveNodePivot lam w) -
          2 * fiveNodePivotDisplacement lam w) *
            fiveNodeMomentCurvature lam w (fiveNodePivot lam w) +
        ((fiveNodePivot lam wplus - fiveNodePivot lam w) -
          fiveNodePivotDisplacement lam w) ^ 2 *
            fiveNodeReturnTail lam w wplus := by
  let theta := fiveNodePivot lam w
  let thetaPlus := fiveNodePivot lam wplus
  let t := thetaPlus - theta
  let delta := fiveNodePivotDisplacement lam w
  let N := fiveNodeReturnNormalization lam w
  let A := fiveNodeMomentNormal lam w theta
  let B := fiveNodeMomentCurvature lam w theta
  let S := ∑ i : Fin 5, w i / ((lam i - theta) ^ 2 * (lam i - theta - t))
  have hN : N ≠ 0 := by
    intro hzero
    have h := hreturn 0
    change wplus 0 = w 0 * (1 - delta / (lam 0 - theta)) ^ 2 / N at h
    rw [hzero] at h
    norm_num at h
    exact (hwplus 0).ne' h
  have hgapPlus' (i : Fin 5) : lam i - thetaPlus ≠ 0 := by
    simpa [thetaPlus] using hgapPlus i
  have hreturn' (i : Fin 5) :
      wplus i = w i * (1 - delta / (lam i - theta)) ^ 2 / N := by
    simpa [theta, delta, N] using hreturn i
  change N * (∑ i : Fin 5, wplus i / (lam i - thetaPlus)) =
    A + (t - 2 * delta) * B + (t - delta) ^ 2 * S
  calc
    N * (∑ i : Fin 5, wplus i / (lam i - thetaPlus)) =
        ∑ i : Fin 5, w i * (lam i - theta - delta) ^ 2 /
          ((lam i - theta) ^ 2 * (lam i - theta - t)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hreturn' i]
      have hx : lam i - theta ≠ 0 := by
        simpa [theta] using hgap i
      have hxt : lam i - theta - t ≠ 0 := by
        have heq : lam i - theta - t = lam i - thetaPlus := by
          dsimp [t]
          ring
        rw [heq]
        exact hgapPlus' i
      have heq : lam i - thetaPlus = lam i - theta - t := by
        dsimp [t]
        ring
      rw [heq]
      field_simp [hN, hx, hxt]
    _ = ∑ i : Fin 5,
        (w i / (lam i - theta) +
          (t - 2 * delta) * (w i / (lam i - theta) ^ 2) +
          (t - delta) ^ 2 *
            (w i / ((lam i - theta) ^ 2 * (lam i - theta - t)))) := by
      apply Finset.sum_congr rfl
      intro i _
      have hxt : lam i - theta - t ≠ 0 := by
        have heq : lam i - theta - t = lam i - thetaPlus := by
          dsimp [t]
          ring
        rw [heq]
        exact hgapPlus' i
      have hx : lam i - theta ≠ 0 := by
        simpa [theta] using hgap i
      field_simp [hx, hxt]
      ring
    _ = A + (t - 2 * delta) * B + (t - delta) ^ 2 * S := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
      rfl

/-- Spectral-block specialization of the exact reciprocal-normal return. -/
theorem fiveNode_block_normalReturn
    {lam y z u v : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hyz : IsThreeStepSpectralBlock lam y z)
    (hzu : IsThreeStepSpectralBlock lam z u)
    (huv : IsThreeStepSpectralBlock lam u v)
    (hy : ∀ i, y i ≠ 0) (hz : ∀ i, z i ≠ 0)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) :
    fiveNodeReturnNormalization lam (spectralWeight y) *
        fiveNodeMomentNormal lam (spectralWeight u)
          (fiveNodePivot lam (spectralWeight u)) =
      fiveNodeMomentNormal lam (spectralWeight y)
          (fiveNodePivot lam (spectralWeight y)) +
        ((fiveNodePivot lam (spectralWeight u) -
              fiveNodePivot lam (spectralWeight y)) -
            2 * fiveNodePivotDisplacement lam (spectralWeight y)) *
          fiveNodeMomentCurvature lam (spectralWeight y)
            (fiveNodePivot lam (spectralWeight y)) +
        ((fiveNodePivot lam (spectralWeight u) -
              fiveNodePivot lam (spectralWeight y)) -
            fiveNodePivotDisplacement lam (spectralWeight y)) ^ 2 *
          fiveNodeReturnTail lam (spectralWeight y) (spectralWeight u) := by
  have hwplus (i : Fin 5) : 0 < spectralWeight u i := by
    exact sq_pos_of_ne_zero (hu i)
  have hgap (i : Fin 5) :
      lam i - fiveNodePivot lam (spectralWeight y) ≠ 0 := by
    have hpartner := fiveNode_block_partnerWeight hlam hyz hy i
    intro hzero
    rw [hzero] at hpartner
    norm_num at hpartner
    exact (sq_pos_of_ne_zero (hz i)).ne' hpartner
  have hgapPlus (i : Fin 5) :
      lam i - fiveNodePivot lam (spectralWeight u) ≠ 0 := by
    have hpartner := fiveNode_block_partnerWeight hlam huv hu i
    intro hzero
    rw [hzero] at hpartner
    norm_num at hpartner
    exact (sq_pos_of_ne_zero (hv i)).ne' hpartner
  apply fiveNode_normalReturn_of_weight_formula hwplus hgap hgapPlus
  intro i
  simpa using fiveNode_block_weightReturn hlam hyz hzu hy hz i

end

end ProofProject
