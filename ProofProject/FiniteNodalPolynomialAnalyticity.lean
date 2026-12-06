module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section


/-!
# Analytic coefficients of a finite nodal polynomial

The coefficient of a finite product of moving linear factors is a finite
sum of products of the moving roots.  This small lemma lets the parametric
restart-four phase chart use that fact without expanding six factors by hand.
-/

namespace ProofProject

noncomputable section

open Polynomial

theorem analyticAt_coeff_finset_prod_X_sub_C
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {f : E → ι → ℝ} {x : E}
    (hf : ∀ i, AnalyticAt ℝ (fun y ↦ f y i) x)
    (s : Finset ι) (n : ℕ) :
    AnalyticAt ℝ
      (fun y ↦ (∏ i ∈ s, (X - C (f y i) : ℝ[X])).coeff n) x := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
      simp only [Finset.prod_empty]
      exact analyticAt_const
  | @insert a s ha ih =>
      rw [show (fun y ↦
          (∏ i ∈ insert a s, (X - C (f y i) : ℝ[X])).coeff n) =
        fun y ↦ ∑ jk ∈ Finset.antidiagonal n,
          (X - C (f y a) : ℝ[X]).coeff jk.1 *
            (∏ i ∈ s, (X - C (f y i) : ℝ[X])).coeff jk.2 by
        funext y
        rw [Finset.prod_insert ha, coeff_mul]]
      apply Finset.analyticAt_fun_sum
      intro jk _hjk
      have hlinear : AnalyticAt ℝ
          (fun y ↦ (X - C (f y a) : ℝ[X]).coeff jk.1) x := by
        by_cases hzero : jk.1 = 0
        · have hneg : AnalyticAt ℝ (fun y ↦ -(f y a)) x := (hf a).neg
          convert hneg using 1
          funext y
          simp [hzero]
        · by_cases hone : jk.1 = 1
          · convert (analyticAt_const :
              AnalyticAt ℝ (fun _ : E ↦ (1 : ℝ)) x) using 1
            funext y
            simp [hzero, hone]
          · convert (analyticAt_const :
              AnalyticAt ℝ (fun _ : E ↦ (0 : ℝ)) x) using 1
            funext y
            simp [coeff_X, coeff_C, hzero, hone, Ne.symm hone]
      exact hlinear.mul (ih jk.2)

theorem analyticAt_coeff_prod_X_sub_C
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] {f : E → ι → ℝ} {x : E}
    (hf : ∀ i, AnalyticAt ℝ (fun y ↦ f y i) x)
    (n : ℕ) :
    AnalyticAt ℝ
      (fun y ↦ (∏ i, (X - C (f y i) : ℝ[X])).coeff n) x := by
  exact analyticAt_coeff_finset_prod_X_sub_C hf Finset.univ n

end

end ProofProject
