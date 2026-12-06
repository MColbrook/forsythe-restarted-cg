module

public import ProofProject.CanonicalTranslation

@[expose] public section


/-!
# Positive translation of canonical squared-weight dynamics

The quartic construction is carried out on centred nodes.  This module proves
the two facts needed for the final positive-spectrum shift: a canonical monic
orthogonal polynomial cannot vanish strictly to the left of a positive
finite support, and translating every node preserves the normalized
squared-weight update.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

/-- With `r + 4` distinct nodes and positive weights, the degree-`r` moment
Gram matrix is nonsingular. -/
theorem finiteMomentGram_det_ne_zero_fin_add_four
    {r : ℕ} {lam w : Fin (r + 4) → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i) :
    (finiteMomentGram r lam w).det ≠ 0 := by
  let node : Fin r → Fin (r + 4) := Fin.castAdd 4
  apply finiteMomentGram_det_ne_zero_of_positive_subsystem lam w node
  · exact hlam.comp (Fin.castAdd_injective r 4)
  · exact fun i ↦ (hw i).le
  · exact fun j ↦ hw (node j)

/-- If every translated node `lam i + L` is positive, the canonical monic
orthogonal polynomial for the centred nodes is nonzero at `-L`. -/
theorem canonicalMonicPolynomial_eval_neg_shift_ne_zero
    {r : ℕ} (hr : 0 < r) {lam w : Fin (r + 4) → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    {L : ℝ} (hshift : ∀ i, 0 < lam i + L) :
    (canonicalMonicPolynomial r lam w).eval (-L) ≠ 0 := by
  let p := canonicalMonicPolynomial r lam w
  have hp : IsMonicOfDegree p r := by
    exact generalMonicPolynomial_isMonicOfDegree hr
      (generalMonicCoefficients r lam w)
  have hdet : (finiteMomentGram r lam w).det ≠ 0 :=
    finiteMomentGram_det_ne_zero_fin_add_four hlam hw
  intro hpRoot
  have hdvd : X - C (-L) ∣ p :=
    dvd_iff_isRoot.mpr (show p.IsRoot (-L) from hpRoot)
  obtain ⟨q, hpq⟩ := hdvd
  rw [hpq] at hp
  have hfactor : IsMonicOfDegree (X - C (-L) : Polynomial ℝ) 1 :=
    isMonicOfDegree_X_sub_one (-L)
  have hrSplit : 1 + (r - 1) = r := by omega
  have hpSplit : IsMonicOfDegree
      ((X - C (-L)) * q : Polynomial ℝ) (1 + (r - 1)) := by
    simpa only [hrSplit] using hp
  have hqMonic : IsMonicOfDegree q (r - 1) :=
    hfactor.of_mul_left hpSplit
  have hqDegree : q.natDegree < r := by
    rw [hqMonic.natDegree_eq]
    omega
  let node : Fin r → Fin (r + 4) := Fin.castAdd 4
  have hnodeInjective : Function.Injective (lam ∘ node) :=
    hlam.comp (Fin.castAdd_injective r 4)
  have hexists : ∃ j : Fin r, q.eval (lam (node j)) ≠ 0 := by
    by_contra! hnone
    have hqZero : q = 0 :=
      Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
        q hnodeInjective hnone (by simpa using hqDegree)
    exact hqMonic.ne_zero hqZero
  obtain ⟨j, hj⟩ := hexists
  have horth := canonicalMonicPolynomial_orthogonal_polynomial
    (r := r) (lam := lam) (w := w) hdet hqDegree
  change (∑ i, w i * p.eval (lam i) * q.eval (lam i)) = 0 at horth
  rw [hpq] at horth
  simp only [eval_mul, eval_sub, eval_X, eval_C] at horth
  have hsum :
      (∑ i, w i * (lam i + L) * q.eval (lam i) ^ 2) = 0 := by
    calc
      (∑ i, w i * (lam i + L) * q.eval (lam i) ^ 2) =
          ∑ i, w i * ((lam i - -L) * q.eval (lam i)) *
            q.eval (lam i) := by
        apply Finset.sum_congr rfl
        intro i _hi
        ring
      _ = 0 := horth
  have hsumPos :
      0 < ∑ i, w i * (lam i + L) * q.eval (lam i) ^ 2 := by
    apply Finset.sum_pos'
    · intro i _hi
      exact mul_nonneg (mul_nonneg (hw i).le (hshift i).le) (sq_nonneg _)
    · exact ⟨node j, Finset.mem_univ _,
        mul_pos (mul_pos (hw (node j)) (hshift (node j)))
          (sq_pos_of_ne_zero hj)⟩
  exact (ne_of_gt hsumPos) hsum

/-- Evaluation at the new origin after translating the support. -/
theorem canonicalMonicPolynomial_shift_eval_zero
    {ι : Type*} [Fintype ι]
    {r : ℕ} (hr : 0 < r) {lam w : ι → ℝ} (L : ℝ)
    (hdet : (finiteMomentGram r lam w).det ≠ 0)
    (hdetShift :
      (finiteMomentGram r (fun i ↦ lam i + L) w).det ≠ 0) :
    (canonicalMonicPolynomial r (fun i ↦ lam i + L) w).eval 0 =
      (canonicalMonicPolynomial r lam w).eval (-L) := by
  rw [canonicalMonicPolynomial_shift_eq_translate hr L hdet hdetShift]
  simp [translatePolynomial, eval_comp]

/-- At translated support nodes, normalized canonical residual values differ
from the centred values by one common nonzero scalar. -/
theorem canonicalResidualPolynomial_eval_add_shift
    {ι : Type*} [Fintype ι]
    {r : ℕ} (hr : 0 < r) {lam w : ι → ℝ} (L : ℝ)
    (hdet : (finiteMomentGram r lam w).det ≠ 0)
    (hdetShift :
      (finiteMomentGram r (fun i ↦ lam i + L) w).det ≠ 0)
    (hzero : (canonicalMonicPolynomial r lam w).eval 0 ≠ 0)
    (hneg : (canonicalMonicPolynomial r lam w).eval (-L) ≠ 0)
    (i : ι) :
    (canonicalResidualPolynomial r (fun j ↦ lam j + L) w).eval
        (lam i + L) =
      ((canonicalMonicPolynomial r lam w).eval 0 /
          (canonicalMonicPolynomial r lam w).eval (-L)) *
        (canonicalResidualPolynomial r lam w).eval (lam i) := by
  unfold canonicalResidualPolynomial
  simp only [eval_mul, eval_C]
  rw [canonicalMonicPolynomial_eval_add_shift hr L hdet hdetShift i]
  rw [canonicalMonicPolynomial_shift_eval_zero hr L hdet hdetShift]
  field_simp [hzero, hneg]

/-- The translated canonical monic polynomial is nonzero at the new origin
whenever the translated finite support is positive. -/
theorem canonicalMonicPolynomial_shift_eval_zero_ne
    {r : ℕ} (hr : 0 < r) {lam w : Fin (r + 4) → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    {L : ℝ} (hshift : ∀ i, 0 < lam i + L) :
    (canonicalMonicPolynomial r (fun i ↦ lam i + L) w).eval 0 ≠ 0 := by
  have hlamShift : Function.Injective (fun i ↦ lam i + L) := by
    intro i j hij
    exact hlam (add_right_cancel hij)
  have hdet : (finiteMomentGram r lam w).det ≠ 0 :=
    finiteMomentGram_det_ne_zero_fin_add_four hlam hw
  have hdetShift :
      (finiteMomentGram r (fun i ↦ lam i + L) w).det ≠ 0 :=
    finiteMomentGram_det_ne_zero_fin_add_four hlamShift hw
  rw [canonicalMonicPolynomial_shift_eval_zero hr L hdet hdetShift]
  exact canonicalMonicPolynomial_eval_neg_shift_ne_zero hr hlam hw hshift

/-- A nonzero canonical residual factor at a centred node remains nonzero
after translating the whole support. -/
theorem canonicalResidualPolynomial_eval_add_shift_ne_zero
    {r : ℕ} (hr : 0 < r) {lam w : Fin (r + 4) → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    {L : ℝ} (hshift : ∀ i, 0 < lam i + L)
    (hzero : (canonicalMonicPolynomial r lam w).eval 0 ≠ 0)
    (hfactor : ∀ i,
      (canonicalResidualPolynomial r lam w).eval (lam i) ≠ 0)
    (i : Fin (r + 4)) :
    (canonicalResidualPolynomial r (fun j ↦ lam j + L) w).eval
        (lam i + L) ≠ 0 := by
  have hlamShift : Function.Injective (fun i ↦ lam i + L) := by
    intro a b hab
    exact hlam (add_right_cancel hab)
  have hdet : (finiteMomentGram r lam w).det ≠ 0 :=
    finiteMomentGram_det_ne_zero_fin_add_four hlam hw
  have hdetShift :
      (finiteMomentGram r (fun i ↦ lam i + L) w).det ≠ 0 :=
    finiteMomentGram_det_ne_zero_fin_add_four hlamShift hw
  have hneg : (canonicalMonicPolynomial r lam w).eval (-L) ≠ 0 :=
    canonicalMonicPolynomial_eval_neg_shift_ne_zero hr hlam hw hshift
  rw [canonicalResidualPolynomial_eval_add_shift
    hr L hdet hdetShift hzero hneg i]
  exact mul_ne_zero (div_ne_zero hzero hneg) (hfactor i)

/-- The canonical normalized squared-weight update is exactly invariant under
translation of every support node. -/
theorem generalSquaredWeightMap_add_shift
    {r : ℕ} (hr : 0 < r) {lam w : Fin (r + 4) → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    {L : ℝ} (hshift : ∀ i, 0 < lam i + L)
    (hzero : (canonicalMonicPolynomial r lam w).eval 0 ≠ 0)
    (hfactor : ∀ i,
      (canonicalResidualPolynomial r lam w).eval (lam i) ≠ 0) :
    generalSquaredWeightMap r (fun i ↦ lam i + L) w =
      generalSquaredWeightMap r lam w := by
  have hlamShift : Function.Injective (fun i ↦ lam i + L) := by
    intro i j hij
    exact hlam (add_right_cancel hij)
  have hdet : (finiteMomentGram r lam w).det ≠ 0 :=
    finiteMomentGram_det_ne_zero_fin_add_four hlam hw
  have hdetShift :
      (finiteMomentGram r (fun i ↦ lam i + L) w).det ≠ 0 :=
    finiteMomentGram_det_ne_zero_fin_add_four hlamShift hw
  have hneg : (canonicalMonicPolynomial r lam w).eval (-L) ≠ 0 :=
    canonicalMonicPolynomial_eval_neg_shift_ne_zero hr hlam hw hshift
  let c : ℝ :=
    (canonicalMonicPolynomial r lam w).eval 0 /
      (canonicalMonicPolynomial r lam w).eval (-L)
  have hc : c ≠ 0 := div_ne_zero hzero hneg
  have hres (i : Fin (r + 4)) :
      (canonicalResidualPolynomial r (fun j ↦ lam j + L) w).eval
          (lam i + L) =
        c * (canonicalResidualPolynomial r lam w).eval (lam i) := by
    simpa only [c] using canonicalResidualPolynomial_eval_add_shift
      hr L hdet hdetShift hzero hneg i
  have henergy : canonicalResidualEnergy r lam w ≠ 0 :=
    (canonicalResidualEnergy_pos hw hfactor).ne'
  have henergyScale :
      canonicalResidualEnergy r (fun i ↦ lam i + L) w =
        c ^ 2 * canonicalResidualEnergy r lam w := by
    unfold canonicalResidualEnergy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    rw [hres i]
    ring
  funext i
  unfold generalSquaredWeightMap
  rw [hres i, henergyScale]
  field_simp [hc, henergy]
  <;> ring

end

end ProofProject
