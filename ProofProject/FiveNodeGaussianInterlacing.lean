module

public import ProofProject.FiveNodeRootGaps

@[expose] public section


/-!
# Elementary Gaussian-residue interlacing for the five-node fixed pair

This file proves the missing strict second-kind interlacing by the elementary
cardinal-polynomial argument.  It uses no Jacobi-matrix library.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators
open Set Polynomial

variable {ι : Type*} [Fintype ι]

/-- The quadratic cardinal polynomial belonging to root `r` of a monic cubic
whose other two roots are `u,v`. -/
def cubicRootCardinal (r u v : ℝ) : ℝ[X] :=
  C (((r - u) * (r - v))⁻¹) * (X - C u) * (X - C v)

@[simp]
theorem cubicRootCardinal_eval (r u v t : ℝ) :
    (cubicRootCardinal r u v).eval t =
      ((r - u) * (r - v))⁻¹ * (t - u) * (t - v) := by
  simp [cubicRootCardinal]

theorem cubicRootCardinal_eval_self
    {r u v : ℝ} (hru : r ≠ u) (hrv : r ≠ v) :
    (cubicRootCardinal r u v).eval r = 1 := by
  rw [cubicRootCardinal_eval]
  field_simp [sub_ne_zero.mpr hru, sub_ne_zero.mpr hrv]

/-- The exact identity behind `integral (ell^2-ell)=0`. -/
theorem cubicRootCardinal_sq_sub_self
    {r u v : ℝ} (hru : r ≠ u) (hrv : r ≠ v) :
    cubicRootCardinal r u v ^ 2 - cubicRootCardinal r u v =
      ((X - C r) * (X - C u) * (X - C v)) *
        (C (((r - u) * (r - v))⁻¹ ^ 2) *
          (X + C (r - u - v))) := by
  apply Polynomial.funext
  intro t
  simp [cubicRootCardinal]
  field_simp [sub_ne_zero.mpr hru, sub_ne_zero.mpr hrv]
  ring

theorem derivative_eval_root_of_three_factors
    {P : ℝ[X]} {r u v : ℝ}
    (hP : P = (X - C r) * (X - C u) * (X - C v)) :
    P.derivative.eval r = (r - u) * (r - v) := by
  rw [hP]
  simp [Polynomial.derivative_mul]

/--
Gaussian-cardinal positivity for a finite positive measure.  Only
orthogonality against affine polynomials is needed.
-/
theorem cubicRootCardinal_weightedSum_pos
    {lam w : ι → ℝ} {P : ℝ[X]} {r u v : ℝ}
    (hw : ∀ i, 0 < w i)
    (hru : r ≠ u) (hrv : r ≠ v)
    (hP : P = (X - C r) * (X - C u) * (X - C v))
    (horthAffine : ∀ A B : ℝ,
      ∑ i, w i * P.eval (lam i) * (A * lam i + B) = 0)
    (i0 : ι) (hi0 : (cubicRootCardinal r u v).eval (lam i0) ≠ 0) :
    0 < ∑ i, w i * (cubicRootCardinal r u v).eval (lam i) := by
  let ell := cubicRootCardinal r u v
  let d : ℝ := (r - u) * (r - v)
  let A : ℝ := d⁻¹ ^ 2
  let B : ℝ := d⁻¹ ^ 2 * (r - u - v)
  have hpoly := cubicRootCardinal_sq_sub_self hru hrv
  have hdiff :
      (∑ i, w i * (ell.eval (lam i) ^ 2 - ell.eval (lam i))) = 0 := by
    calc
      (∑ i, w i * (ell.eval (lam i) ^ 2 - ell.eval (lam i))) =
          ∑ i, w i * P.eval (lam i) * (A * lam i + B) := by
        apply Finset.sum_congr rfl
        intro i hi
        have heval := congrArg (fun R : ℝ[X] ↦ R.eval (lam i)) hpoly
        simp only [eval_sub, eval_pow, eval_mul, eval_add, eval_X, eval_C] at heval
        dsimp [ell, d, A, B]
        rw [hP]
        simp only [eval_mul, eval_sub, eval_X, eval_C]
        rw [heval]
        ring
      _ = 0 := horthAffine A B
  have heq :
      (∑ i, w i * ell.eval (lam i)) =
        ∑ i, w i * ell.eval (lam i) ^ 2 := by
    have hexpand :
        (∑ i, w i * (ell.eval (lam i) ^ 2 - ell.eval (lam i))) =
          (∑ i, w i * ell.eval (lam i) ^ 2) -
            ∑ i, w i * ell.eval (lam i) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [hexpand] at hdiff
    linarith
  have hterm (i : ι) : 0 ≤ w i * ell.eval (lam i) ^ 2 :=
    mul_nonneg (hw i).le (sq_nonneg _)
  have hterm0 : 0 < w i0 * ell.eval (lam i0) ^ 2 :=
    mul_pos (hw i0) (sq_pos_of_ne_zero hi0)
  have hsquare : 0 < ∑ i, w i * ell.eval (lam i) ^ 2 :=
    hterm0.trans_le
      (Finset.single_le_sum (fun i _ ↦ hterm i) (Finset.mem_univ i0))
  rw [heq]
  exact hsquare

/-- The completed recovery formula makes the retained cubic orthogonal to
every affine polynomial.  This is the only orthogonality input needed by the
Gaussian-cardinal argument. -/
theorem fiveNode_affine_orthogonal_of_completed_recovery
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {theta H alpha : ℝ} {P Q : ℝ[X]}
    (hfactor : P * Q - C H =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hrec : ∀ i : Fin 5,
      w i = fiveNodeNodalWeight lam i * (lam i - theta) * Q.eval (lam i)) :
    ∀ A B : ℝ,
      ∑ i, w i * P.eval (lam i) * (A * lam i + B) = 0 := by
  intro A B
  have hprod := fiveNode_product_at_nodes_of_completedFactor hfactor
  have h0 : ∑ i : Fin 5, fiveNodeNodalWeight lam i = 0 := by
    simpa [fiveNodeNodalWeight] using
      (lagrange_five_moment_zero hlam (j := 0) (by omega))
  have h1 : ∑ i : Fin 5, fiveNodeNodalWeight lam i * lam i = 0 := by
    simpa [fiveNodeNodalWeight, mul_comm] using
      (lagrange_five_moment_zero hlam (j := 1) (by omega))
  have h2 : ∑ i : Fin 5, fiveNodeNodalWeight lam i * lam i ^ 2 = 0 := by
    simpa [fiveNodeNodalWeight, mul_comm] using
      (lagrange_five_moment_zero hlam (j := 2) (by omega))
  calc
    (∑ i, w i * P.eval (lam i) * (A * lam i + B)) =
        ∑ i, ((H * A) * (fiveNodeNodalWeight lam i * lam i ^ 2) +
          (H * (B - A * theta)) *
            (fiveNodeNodalWeight lam i * lam i) -
          (H * theta * B) * fiveNodeNodalWeight lam i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hrec i]
      have hp := hprod i
      ring_nf at hp ⊢
      rw [hp]
      ring
    _ = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        h0, h1, h2]
      ring

end

end ProofProject
