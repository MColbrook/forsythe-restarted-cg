module

public import ProofProject.FiveNodeDynamics
public import ProofProject.FiveNodeScalarBounds

@[expose] public section


/-!
# The returned five-node pivot

This is the exact dual-mean identity used to orient the pivot.  It is stated
first for an arbitrary positive weight return satisfying the explicit profile,
so the subsequent estimates do not depend on spectral-block internals.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

def fiveNodeDualWeight (lam w : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  fiveNodeNodalWeight lam i ^ 2 / w i

def fiveNodeReturnedPivotNumerator (lam w : Fin 5 → ℝ) : ℝ :=
  let theta := fiveNodePivot lam w
  let delta := fiveNodePivotDisplacement lam w
  ∑ i : Fin 5, fiveNodeDualWeight lam w i *
    (lam i - theta) ^ 3 / (lam i - theta - delta) ^ 2

def fiveNodeReturnedPivotDenominator (lam w : Fin 5 → ℝ) : ℝ :=
  let theta := fiveNodePivot lam w
  let delta := fiveNodePivotDisplacement lam w
  ∑ i : Fin 5, fiveNodeDualWeight lam w i *
    (lam i - theta) ^ 2 / (lam i - theta - delta) ^ 2

theorem fiveNode_returnedPivot_of_weight_formula
    {lam w wplus : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) (hwplus : ∀ i, 0 < wplus i)
    (hgap : ∀ i, lam i - fiveNodePivot lam w ≠ 0)
    (hB : fiveNodeMomentCurvature lam w (fiveNodePivot lam w) ≠ 0)
    (hreturn : ∀ i, wplus i = w i *
      (1 - fiveNodePivotDisplacement lam w /
        (lam i - fiveNodePivot lam w)) ^ 2 /
      fiveNodeReturnNormalization lam w) :
    fiveNodePivot lam wplus - fiveNodePivot lam w =
      fiveNodeReturnedPivotNumerator lam w /
        fiveNodeReturnedPivotDenominator lam w := by
  let theta := fiveNodePivot lam w
  let delta := fiveNodePivotDisplacement lam w
  let N := fiveNodeReturnNormalization lam w
  let b : Fin 5 → ℝ := fun i ↦ fiveNodeDualWeight lam w i
  let beta : Fin 5 → ℝ := fun i ↦ fiveNodeNodalWeight lam i ^ 2 / wplus i
  let Rnum := ∑ i : Fin 5, b i * (lam i - theta) ^ 3 /
    (lam i - theta - delta) ^ 2
  let Rden := ∑ i : Fin 5, b i * (lam i - theta) ^ 2 /
    (lam i - theta - delta) ^ 2
  have hc (i : Fin 5) : fiveNodeNodalWeight lam i ≠ 0 :=
    fiveNode_nodalWeight_ne_zero hlam i
  have hb (i : Fin 5) : 0 < b i := by
    dsimp [b, fiveNodeDualWeight]
    exact div_pos (sq_pos_of_ne_zero (hc i)) (hw i)
  have hN : N ≠ 0 := by
    intro hzero
    have h := hreturn 0
    change wplus 0 = w 0 *
      (1 - delta / (lam 0 - theta)) ^ 2 / N at h
    rw [hzero] at h
    norm_num at h
    exact (hwplus 0).ne' h
  have hxd (i : Fin 5) : lam i - theta - delta ≠ 0 := by
    have hx : lam i - theta ≠ 0 := by
      simpa [theta] using hgap i
    intro hzero
    have hratio : 1 - delta / (lam i - theta) = 0 := by
      have hdelta : delta = lam i - theta := by linarith
      rw [hdelta]
      simp [hx]
    have h := hreturn i
    change wplus i = w i *
      (1 - delta / (lam i - theta)) ^ 2 / N at h
    rw [hratio] at h
    norm_num at h
    exact (hwplus i).ne' h
  have hbeta (i : Fin 5) : beta i =
      N * b i * (lam i - theta) ^ 2 /
        (lam i - theta - delta) ^ 2 := by
    dsimp [beta]
    have h := hreturn i
    change wplus i = w i *
      (1 - delta / (lam i - theta)) ^ 2 / N at h
    have hratio : 1 - delta / (lam i - theta) =
        (lam i - theta - delta) / (lam i - theta) := by
      have hx : lam i - theta ≠ 0 := by
        simpa [theta] using hgap i
      field_simp [hx]
    rw [hratio] at h
    rw [h]
    dsimp [b, fiveNodeDualWeight]
    field_simp [hN, (hw i).ne', hc i, hgap i, hxd i]
  have hRden : 0 < Rden := by
    have hterm (i : Fin 5) :
        0 < b i * (lam i - theta) ^ 2 /
          (lam i - theta - delta) ^ 2 := by
      exact div_pos (mul_pos (hb i) (sq_pos_of_ne_zero (hgap i)))
        (sq_pos_of_ne_zero (hxd i))
    dsimp [Rden]
    exact (hterm 0).trans_le
      (Finset.single_le_sum (fun i _ ↦ (hterm i).le) (Finset.mem_univ 0))
  have hbetaDen : (∑ i : Fin 5, beta i) = N * Rden := by
    dsimp [Rden]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hbeta i]
    ring
  have hbetaNum : (∑ i : Fin 5, beta i * (lam i - theta)) = N * Rnum := by
    dsimp [Rnum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hbeta i]
    field_simp [hxd i]
  have hbetaDenNe : (∑ i : Fin 5, beta i) ≠ 0 := by
    rw [hbetaDen]
    exact mul_ne_zero hN hRden.ne'
  rw [fiveNodePivot_eq_weightedMean]
  change (∑ i : Fin 5, beta i * lam i) / (∑ i : Fin 5, beta i) - theta =
    Rnum / Rden
  have hshift :
      (∑ i : Fin 5, beta i * lam i) / (∑ i : Fin 5, beta i) - theta =
        (∑ i : Fin 5, beta i * (lam i - theta)) /
          (∑ i : Fin 5, beta i) := by
    field_simp [hbetaDenNe]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hshift, hbetaNum, hbetaDen]
  field_simp [hN, hRden.ne']

/-- Spectral-block specialization of the returned-pivot formula. -/
theorem fiveNode_block_returnedPivot
    {lam y z u : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hyz : IsThreeStepSpectralBlock lam y z)
    (hzu : IsThreeStepSpectralBlock lam z u)
    (hy : ∀ i, y i ≠ 0) (hz : ∀ i, z i ≠ 0)
    (hu : ∀ i, u i ≠ 0) :
    fiveNodePivot lam (spectralWeight u) -
        fiveNodePivot lam (spectralWeight y) =
      fiveNodeReturnedPivotNumerator lam (spectralWeight y) /
        fiveNodeReturnedPivotDenominator lam (spectralWeight y) := by
  let w := spectralWeight y
  have hw (i : Fin 5) : 0 < w i := by
    dsimp [w, spectralWeight]
    exact sq_pos_of_ne_zero (hy i)
  have hwplus (i : Fin 5) : 0 < spectralWeight u i := by
    dsimp [spectralWeight]
    exact sq_pos_of_ne_zero (hu i)
  have hgap (i : Fin 5) : lam i - fiveNodePivot lam w ≠ 0 := by
    have hpartner := fiveNode_block_partnerWeight hlam hyz hy i
    intro hzero
    change lam i - fiveNodePivot lam (spectralWeight y) = 0 at hzero
    rw [hzero] at hpartner
    norm_num at hpartner
    exact (sq_pos_of_ne_zero (hz i)).ne' hpartner
  have hB : fiveNodeMomentCurvature lam w (fiveNodePivot lam w) ≠ 0 := by
    have hterm (i : Fin 5) :
        0 < w i / (lam i - fiveNodePivot lam w) ^ 2 :=
      div_pos (hw i) (sq_pos_of_ne_zero (hgap i))
    apply ne_of_gt
    unfold fiveNodeMomentCurvature
    exact (hterm 0).trans_le
      (Finset.single_le_sum (fun i _ ↦ (hterm i).le) (Finset.mem_univ 0))
  apply fiveNode_returnedPivot_of_weight_formula hlam hw hwplus hgap hB
  intro i
  simpa [w] using fiveNode_block_weightReturn hlam hyz hzu hy hz i

end

end ProofProject
