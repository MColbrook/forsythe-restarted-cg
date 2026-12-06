module

public import ProofProject.TwoStepDynamics

@[expose] public section


/-!
# Positivity of the two-step moment determinants

The formulas here are the finite weighted-variance reductions used before any
asymptotic argument.  They work with repeated spectral values: strictness is
equivalent to having two distinct values with positive weight, rather than to
having distinct coordinate indices.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

theorem weighted_centered_sq_sum (a x : ι → ℝ) (c : ℝ) :
    ∑ i, a i * (x i - c) ^ 2 =
      (∑ i, a i * x i ^ 2) - 2 * c * (∑ i, a i * x i) +
        c ^ 2 * (∑ i, a i) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem twoMomentDet_eq_centered_sum {lam w : ι → ℝ}
    (hsum : ∑ i, w i = 1) :
    twoMomentDet lam w =
      ∑ i, w i * (lam i - spectralMoment lam w 1) ^ 2 := by
  rw [twoMomentDet, spectralMoment_zero, hsum, one_mul]
  symm
  rw [weighted_centered_sq_sum]
  unfold spectralMoment
  simp only [pow_one]
  rw [hsum]
  ring

theorem twoMomentDet_nonneg {lam w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    0 ≤ twoMomentDet lam w := by
  rw [twoMomentDet_eq_centered_sum hsum]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)

theorem twoMomentDet_eq_zero_iff {lam w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    twoMomentDet lam w = 0 ↔
      ∀ i, w i = 0 ∨ lam i = spectralMoment lam w 1 := by
  rw [twoMomentDet_eq_centered_sum hsum]
  constructor
  · intro h i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_nonneg (hw j) (sq_nonneg _))).mp h i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi with hwi | hs
    · exact Or.inl hwi
    · exact Or.inr (sub_eq_zero.mp (sq_eq_zero_iff.mp hs))
  · intro h
    apply Finset.sum_eq_zero
    intro i _
    rcases h i with hwi | hlam
    · rw [hwi, zero_mul]
    · rw [hlam, sub_self, zero_pow (by norm_num), mul_zero]

theorem spectralMoment_one_pos {lam w : ι → ℝ}
    (hlam : ∀ i, 0 < lam i) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) :
    0 < spectralMoment lam w 1 := by
  unfold spectralMoment
  simp only [pow_one]
  by_contra h
  have hle : ∑ i, w i * lam i ≤ 0 := le_of_not_gt h
  have hz : ∑ i, w i * lam i = 0 :=
    le_antisymm hle (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hlam i).le)
  have hterm : ∀ i, w i * lam i = 0 := by
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_nonneg (hw j) (hlam j).le)).mp hz i (Finset.mem_univ i)
  have hwall : ∀ i, w i = 0 := by
    intro i
    exact (mul_eq_zero.mp (hterm i)).resolve_right (hlam i).ne'
  simpa [hwall] using hsum

theorem shiftedMomentDet_eq_centered_sum {lam w : ι → ℝ}
    (hm1 : spectralMoment lam w 1 ≠ 0) :
    spectralMoment lam w 1 * spectralMoment lam w 3 -
        spectralMoment lam w 2 ^ 2 =
      spectralMoment lam w 1 *
        ∑ i, w i * lam i *
          (lam i - spectralMoment lam w 2 / spectralMoment lam w 1) ^ 2 := by
  rw [show (∑ i, w i * lam i *
        (lam i - spectralMoment lam w 2 / spectralMoment lam w 1) ^ 2) =
      ∑ i, (w i * lam i) *
        (lam i - spectralMoment lam w 2 / spectralMoment lam w 1) ^ 2 by
      apply Finset.sum_congr rfl
      intro i _
      ring]
  rw [weighted_centered_sq_sum]
  have h0 : (∑ i, w i * lam i) = spectralMoment lam w 1 := by
    simp [spectralMoment]
  have h1 : (∑ i, w i * lam i * lam i) = spectralMoment lam w 2 := by
    unfold spectralMoment
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h2 : (∑ i, w i * lam i * lam i ^ 2) = spectralMoment lam w 3 := by
    unfold spectralMoment
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h0, h1, h2]
  field_simp [hm1]
  ring

theorem shiftedMomentDet_pos {lam w : ι → ℝ}
    (hlam : ∀ i, 0 < lam i) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (hdet : 0 < twoMomentDet lam w) :
    0 < spectralMoment lam w 1 * spectralMoment lam w 3 -
      spectralMoment lam w 2 ^ 2 := by
  have hm1 : 0 < spectralMoment lam w 1 :=
    spectralMoment_one_pos hlam hw hsum
  rw [shiftedMomentDet_eq_centered_sum hm1.ne']
  apply mul_pos hm1
  apply Finset.sum_pos'
  · intro i _
    exact mul_nonneg (mul_nonneg (hw i) (hlam i).le) (sq_nonneg _)
  · by_contra hall
    push Not at hall
    have hzero : ∀ i, w i = 0 ∨
        lam i = spectralMoment lam w 2 / spectralMoment lam w 1 := by
      intro i
      have hi_le := hall i (Finset.mem_univ i)
      have hi_nonneg : 0 ≤ w i * lam i *
          (lam i - spectralMoment lam w 2 / spectralMoment lam w 1) ^ 2 :=
        mul_nonneg (mul_nonneg (hw i) (hlam i).le) (sq_nonneg _)
      have hi : w i * lam i *
          (lam i - spectralMoment lam w 2 / spectralMoment lam w 1) ^ 2 = 0 :=
        le_antisymm hi_le hi_nonneg
      rcases mul_eq_zero.mp hi with hwl | hs
      · rcases mul_eq_zero.mp hwl with hwi | hli
        · exact Or.inl hwi
        · exact False.elim ((hlam i).ne' hli)
      · exact Or.inr (sub_eq_zero.mp (sq_eq_zero_iff.mp hs))
    have hdet0 : twoMomentDet lam w = 0 := by
      apply (twoMomentDet_eq_zero_iff hw hsum).2
      intro i
      rcases hzero i with hwi | hi
      · exact Or.inl hwi
      · right
        have hm : spectralMoment lam w 1 =
            spectralMoment lam w 2 / spectralMoment lam w 1 := by
          calc
            spectralMoment lam w 1 = ∑ j, w j * lam j := by
              simp [spectralMoment]
            _ =
                ∑ j, w j *
                  (spectralMoment lam w 2 / spectralMoment lam w 1) := by
              apply Finset.sum_congr rfl
              intro j _
              rcases hzero j with hwj | hj
              · rw [hwj, zero_mul, zero_mul]
              · rw [hj]
            _ = (spectralMoment lam w 2 / spectralMoment lam w 1) *
                  ∑ j, w j := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              ring
            _ = spectralMoment lam w 2 / spectralMoment lam w 1 := by rw [hsum, mul_one]
        exact hi.trans hm.symm
    exact (ne_of_gt hdet) hdet0

end

end ProofProject
