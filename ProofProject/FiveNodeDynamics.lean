module

public import ProofProject.FiveNodeRecovery
public import ProofProject.ThreeStepWeightMap

@[expose] public section


/-!
# Exact five-node restart-three dynamics

The Lagrange recovery identity turns one cubic block into an explicit update
of the five squared weights.  This file derives the partner-pivot and exact
two-block formulas without endpoint charts.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

/-- The displacement of the reciprocal-weight pivot during the intervening
phase, written in terms of the first two reciprocal moments. -/
def fiveNodePivotDisplacement (lam w : Fin 5 → ℝ) : ℝ :=
  fiveNodeMomentNormal lam w (fiveNodePivot lam w) /
    fiveNodeMomentCurvature lam w (fiveNodePivot lam w)

/-- The normalization in the exact two-block weight return. -/
def fiveNodeReturnNormalization (lam w : Fin 5 → ℝ) : ℝ :=
  1 - fiveNodeMomentNormal lam w (fiveNodePivot lam w) ^ 2 /
    fiveNodeMomentCurvature lam w (fiveNodePivot lam w)

/-- Squaring the recovery identity gives the exact partner weight. -/
theorem fiveNode_block_partnerWeight
    {lam y z : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hyz : IsThreeStepSpectralBlock lam y z)
    (hy : ∀ i, y i ≠ 0) (i : Fin 5) :
    spectralWeight z i =
      threeStepEnergy lam y * fiveNodeNodalWeight lam i ^ 2 *
        (lam i - fiveNodePivot lam (spectralWeight y)) ^ 2 /
          spectralWeight y i := by
  let w := spectralWeight y
  let P : Fin 5 → ℝ := fun j ↦ threeStepEval lam y (lam j)
  let H := threeStepEnergy lam y
  have hw (j : Fin 5) : 0 < w j := by
    dsimp [w, spectralWeight]
    exact sq_pos_of_ne_zero (hy j)
  have hH : 0 < H := by
    exact isThreeStepSpectralBlock_energy_pos hyz
  have horth : ∀ j : Fin 3,
      ∑ k : Fin 5, w k * generalMonicEval 3
          (threeStepCoefficients lam y) (lam k) * lam k ^ (j : ℕ) = 0 := by
    intro j
    simpa [w, threeStepEval] using isThreeStepSpectralBlock_orthogonal hyz j
  have hrec := fiveNode_cubic_recovery_pivot hlam hw horth
    (by simpa [H, w, threeStepEnergy, cubicMonicEnergy,
      generalMonicEnergy] using hH)
  have hupdate := isThreeStepSpectralBlock_weight_update hyz i
  change spectralWeight z i = w i * P i ^ 2 / H at hupdate
  rw [hupdate]
  calc
    w i * P i ^ 2 / H = (w i * P i) ^ 2 / (H * w i) := by
      field_simp [hH.ne', (hw i).ne']
    _ = (H * fiveNodeNodalWeight lam i *
          (lam i - fiveNodePivot lam w)) ^ 2 / (H * w i) := by
      rw [show w i * P i = H * fiveNodeNodalWeight lam i *
          (lam i - fiveNodePivot lam w) by
        simpa [P, H, w, threeStepEval, threeStepEnergy,
          cubicMonicEnergy, generalMonicEnergy] using hrec i]
    _ = H * fiveNodeNodalWeight lam i ^ 2 *
          (lam i - fiveNodePivot lam w) ^ 2 / w i := by
      field_simp [hH.ne', (hw i).ne']

/-- On a positive five-node block, the partner pivot is `theta + A / B`. -/
theorem fiveNode_block_partnerPivot
    {lam y z : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hyz : IsThreeStepSpectralBlock lam y z)
    (hy : ∀ i, y i ≠ 0) (hz : ∀ i, z i ≠ 0) :
    fiveNodePivot lam (spectralWeight z) =
      fiveNodePivot lam (spectralWeight y) +
        fiveNodePivotDisplacement lam (spectralWeight y) := by
  let w := spectralWeight y
  let v := spectralWeight z
  let theta := fiveNodePivot lam w
  let A := fiveNodeMomentNormal lam w theta
  let B := fiveNodeMomentCurvature lam w theta
  let H := threeStepEnergy lam y
  have hw (i : Fin 5) : 0 < w i := by
    dsimp [w, spectralWeight]
    exact sq_pos_of_ne_zero (hy i)
  have hv (i : Fin 5) : 0 < v i := by
    dsimp [v, spectralWeight]
    exact sq_pos_of_ne_zero (hz i)
  have hH : 0 < H := by
    exact isThreeStepSpectralBlock_energy_pos hyz
  have hc (i : Fin 5) : fiveNodeNodalWeight lam i ≠ 0 :=
    fiveNode_nodalWeight_ne_zero hlam i
  have hvformula (i : Fin 5) :
      v i = H * fiveNodeNodalWeight lam i ^ 2 * (lam i - theta) ^ 2 / w i := by
    simpa [v, w, H, theta] using fiveNode_block_partnerWeight hlam hyz hy i
  have hx (i : Fin 5) : lam i - theta ≠ 0 := by
    intro hzero
    have hi := hvformula i
    rw [hzero] at hi
    norm_num at hi
    exact (hv i).ne' hi
  have hB : 0 < B := by
    have hterm (i : Fin 5) : 0 < w i / (lam i - theta) ^ 2 :=
      div_pos (hw i) (sq_pos_of_ne_zero (hx i))
    dsimp [B, fiveNodeMomentCurvature]
    exact (hterm 0).trans_le
      (Finset.single_le_sum (fun i _ ↦ (hterm i).le) (Finset.mem_univ 0))
  let beta : Fin 5 → ℝ := fun i ↦ fiveNodeNodalWeight lam i ^ 2 / v i
  have hbeta (i : Fin 5) :
      beta i = w i / (H * (lam i - theta) ^ 2) := by
    dsimp [beta]
    rw [hvformula i]
    field_simp [hH.ne', (hw i).ne', hc i, hx i]
  have hden : (∑ i : Fin 5, beta i) = B / H := by
    dsimp [B, fiveNodeMomentCurvature]
    calc
      (∑ i : Fin 5, beta i) =
          ∑ i : Fin 5, w i / (H * (lam i - theta) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        exact hbeta i
      _ = (∑ i : Fin 5, w i / (lam i - theta) ^ 2) / H := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        field_simp [hH.ne']
  have hnum : (∑ i : Fin 5, beta i * lam i) =
      (theta * B + A) / H := by
    calc
      (∑ i : Fin 5, beta i * lam i) =
          ∑ i : Fin 5,
            (w i / (H * (lam i - theta) ^ 2)) * lam i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hbeta i]
      _ = (theta * B + A) / H := by
        dsimp [A, B, fiveNodeMomentNormal, fiveNodeMomentCurvature]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        field_simp [hH.ne', hx i]
        ring
  rw [fiveNodePivot_eq_weightedMean]
  change (∑ i : Fin 5, beta i * lam i) / (∑ i : Fin 5, beta i) =
    theta + A / B
  rw [hnum, hden]
  field_simp [hH.ne', hB.ne']

/-- Expanding the squared return profile gives its normalization exactly. -/
theorem fiveNode_returnProfile_sum
    {lam w : Fin 5 → ℝ}
    (hsum : ∑ i : Fin 5, w i = 1) :
    (∑ i : Fin 5, w i *
      (1 - fiveNodePivotDisplacement lam w /
        (lam i - fiveNodePivot lam w)) ^ 2) =
      fiveNodeReturnNormalization lam w := by
  let theta := fiveNodePivot lam w
  let A := fiveNodeMomentNormal lam w theta
  let B := fiveNodeMomentCurvature lam w theta
  let delta := A / B
  have hdelta : fiveNodePivotDisplacement lam w = delta := by
    rfl
  have hnormal : ∑ i : Fin 5, w i / (lam i - theta) = A := rfl
  have hcurve : ∑ i : Fin 5, w i / (lam i - theta) ^ 2 = B := rfl
  rw [hdelta]
  change (∑ i : Fin 5, w i * (1 - delta / (lam i - theta)) ^ 2) =
    1 - A ^ 2 / B
  calc
    (∑ i : Fin 5, w i * (1 - delta / (lam i - theta)) ^ 2) =
        (∑ i : Fin 5, w i) -
          2 * delta * (∑ i : Fin 5, w i / (lam i - theta)) +
          delta ^ 2 * (∑ i : Fin 5, w i / (lam i - theta) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [sub_sq, div_pow]
      ring
    _ = 1 - A ^ 2 / B := by
      rw [hsum, hnormal, hcurve]
      dsimp [delta]
      by_cases hBzero : B = 0
      · simp [hBzero]
      · field_simp [hBzero]
        ring

/-- Exact two-block return of the five positive squared weights. -/
theorem fiveNode_block_weightReturn
    {lam y z u : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hyz : IsThreeStepSpectralBlock lam y z)
    (hzu : IsThreeStepSpectralBlock lam z u)
    (hy : ∀ i, y i ≠ 0) (hz : ∀ i, z i ≠ 0) (i : Fin 5) :
    spectralWeight u i = spectralWeight y i *
      (1 - fiveNodePivotDisplacement lam (spectralWeight y) /
        (lam i - fiveNodePivot lam (spectralWeight y))) ^ 2 /
      fiveNodeReturnNormalization lam (spectralWeight y) := by
  let w := spectralWeight y
  let v := spectralWeight z
  let theta := fiveNodePivot lam w
  let A := fiveNodeMomentNormal lam w theta
  let B := fiveNodeMomentCurvature lam w theta
  let delta := A / B
  let H := threeStepEnergy lam y
  let J := threeStepEnergy lam z
  have hw (j : Fin 5) : 0 < w j := by
    dsimp [w, spectralWeight]
    exact sq_pos_of_ne_zero (hy j)
  have hv (j : Fin 5) : 0 < v j := by
    dsimp [v, spectralWeight]
    exact sq_pos_of_ne_zero (hz j)
  have hH : 0 < H := isThreeStepSpectralBlock_energy_pos hyz
  have hJ : 0 < J := isThreeStepSpectralBlock_energy_pos hzu
  have hc (j : Fin 5) : fiveNodeNodalWeight lam j ≠ 0 :=
    fiveNode_nodalWeight_ne_zero hlam j
  have hvformula (j : Fin 5) :
      v j = H * fiveNodeNodalWeight lam j ^ 2 * (lam j - theta) ^ 2 / w j := by
    simpa [v, w, H, theta] using fiveNode_block_partnerWeight hlam hyz hy j
  have hx (j : Fin 5) : lam j - theta ≠ 0 := by
    intro hzero
    have hj := hvformula j
    rw [hzero] at hj
    norm_num at hj
    exact (hv j).ne' hj
  have hBpos : 0 < B := by
    have hterm (j : Fin 5) : 0 < w j / (lam j - theta) ^ 2 :=
      div_pos (hw j) (sq_pos_of_ne_zero (hx j))
    dsimp [B, fiveNodeMomentCurvature]
    exact (hterm 0).trans_le
      (Finset.single_le_sum (fun j _ ↦ (hterm j).le) (Finset.mem_univ 0))
  have hpivot : fiveNodePivot lam v = theta + delta := by
    simpa [v, w, theta, delta, A, B, fiveNodePivotDisplacement] using
      fiveNode_block_partnerPivot hlam hyz hy hz
  have huformula (j : Fin 5) : spectralWeight u j =
      J * fiveNodeNodalWeight lam j ^ 2 *
        (lam j - fiveNodePivot lam v) ^ 2 / v j := by
    simpa [v, J] using fiveNode_block_partnerWeight hlam hzu hz j
  have hraw (j : Fin 5) : spectralWeight u j =
      (J / H) * w j * (1 - delta / (lam j - theta)) ^ 2 := by
    rw [huformula j, hpivot, hvformula j]
    field_simp [hH.ne', (hw j).ne', hc j, hx j]
    ring
  have hsumw : ∑ j : Fin 5, w j = 1 := by
    simpa [w, spectralWeight] using isThreeStepSpectralBlock_source_unit hyz
  have hprofile :
      (∑ j : Fin 5, w j * (1 - delta / (lam j - theta)) ^ 2) =
        fiveNodeReturnNormalization lam w := by
    simpa [delta, A, B, theta, fiveNodePivotDisplacement] using
      fiveNode_returnProfile_sum hsumw
  have hsumu : ∑ j : Fin 5, spectralWeight u j = 1 := by
    simpa [spectralWeight] using isThreeStepSpectralBlock_unit hzu
  have hscale : (J / H) * fiveNodeReturnNormalization lam w = 1 := by
    rw [← hprofile, Finset.mul_sum]
    calc
      (∑ j : Fin 5, (J / H) *
          (w j * (1 - delta / (lam j - theta)) ^ 2)) =
          ∑ j : Fin 5, spectralWeight u j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hraw j]
        ring
      _ = 1 := hsumu
  have hN : fiveNodeReturnNormalization lam w ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hscale
    norm_num at hscale
  have hfactor : J / H = 1 / fiveNodeReturnNormalization lam w := by
    exact (eq_div_iff hN).2 hscale
  rw [hraw i, hfactor]
  change (1 / fiveNodeReturnNormalization lam w) * w i *
      (1 - delta / (lam i - theta)) ^ 2 =
    w i * (1 - delta / (lam i - theta)) ^ 2 /
      fiveNodeReturnNormalization lam w
  ring

end

end ProofProject
