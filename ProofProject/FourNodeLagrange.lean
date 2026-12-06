module

public import ProofProject.TwoStepThreeConvergence
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section


/-!
# Lagrange identities on four distinct nodes
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem lagrange_four_coeff_three
    {lam : ι → ℝ} {S : Finset ι} (hlam : Set.InjOn lam S)
    (hS : S.card = 4) {f : Polynomial ℝ}
    (hfdeg : f.degree < (4 : WithBot ℕ)) :
    ∑ i ∈ S, f.eval (lam i) * Lagrange.nodalWeight S lam i = f.coeff 3 := by
  have hfdegS : f.degree < (S.card : WithBot ℕ) := by simpa [hS] using hfdeg
  have hinterp := Lagrange.eq_interpolate (s := S) (v := lam) hlam hfdegS
  have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff 3) hinterp
  rw [Lagrange.interpolate_apply] at hcoeff
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul] at hcoeff
  rw [hcoeff]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  symm
  have hdeg : (Lagrange.basis S lam i).natDegree = 3 := by
    simpa [hS] using Lagrange.natDegree_basis hlam hi
  calc
    (Lagrange.basis S lam i).coeff 3 =
        (Lagrange.basis S lam i).leadingCoeff := by
      rw [Polynomial.leadingCoeff, hdeg]
    _ = (∏ j ∈ S.erase i, (lam i - lam j))⁻¹ :=
      Lagrange.leadingCoeff_basis hlam hi
    _ = Lagrange.nodalWeight S lam i := by
      simp [Lagrange.nodalWeight, Finset.prod_inv_distrib]

theorem lagrange_four_power_moments
    {lam : ι → ℝ} {S : Finset ι} (hlam : Set.InjOn lam S)
    (hS : S.card = 4) (j : Fin 4) :
    ∑ i ∈ S, lam i ^ (j : ℕ) * Lagrange.nodalWeight S lam i =
      if (j : ℕ) = 3 then 1 else 0 := by
  have hdeg : ((Polynomial.X : Polynomial ℝ) ^ (j : ℕ)).degree <
      (4 : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow]
    exact_mod_cast j.isLt
  have h := lagrange_four_coeff_three hlam hS hdeg
  simpa [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_X_pow, eq_comm] using h

theorem lagrange_four_moment_zero
    {lam : ι → ℝ} {S : Finset ι} (hlam : Set.InjOn lam S)
    (hS : S.card = 4) {j : ℕ} (hj : j < 3) :
    ∑ i ∈ S, lam i ^ j * Lagrange.nodalWeight S lam i = 0 := by
  let jf : Fin 4 := ⟨j, hj.trans (by omega)⟩
  have h := lagrange_four_power_moments hlam hS jf
  simpa [jf, ne_of_lt hj] using h

theorem lagrange_four_moment_three
    {lam : ι → ℝ} {S : Finset ι} (hlam : Set.InjOn lam S)
    (hS : S.card = 4) :
    ∑ i ∈ S, lam i ^ 3 * Lagrange.nodalWeight S lam i = 1 := by
  simpa using lagrange_four_power_moments hlam hS (3 : Fin 4)

theorem lagrange_four_moment_four
    {lam : ι → ℝ} {S : Finset ι} (hlam : Set.InjOn lam S)
    (hS : S.card = 4) :
    ∑ i ∈ S, lam i ^ 4 * Lagrange.nodalWeight S lam i =
      ∑ i ∈ S, lam i := by
  let R := Lagrange.nodal S lam
  let f : Polynomial ℝ := Polynomial.X ^ 4 - R
  have hRmonic : Polynomial.IsMonicOfDegree R 4 := by
    refine ⟨?_, Lagrange.nodal_monic⟩
    simpa [R, hS] using (Lagrange.natDegree_nodal (s := S) (v := lam))
  have hfNat : f.natDegree < 4 := by
    exact (Polynomial.isMonicOfDegree_X_pow ℝ 4).natDegree_sub_lt (by omega) hRmonic
  have hfdeg : f.degree < (4 : WithBot ℕ) := by
    by_cases hf : f = 0
    · rw [hf, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe 4
    · exact (Polynomial.natDegree_lt_iff_degree_lt hf).mp hfNat
  have hcoeff := lagrange_four_coeff_three hlam hS hfdeg
  have hRcoeff : R.coeff 3 = -(∑ i ∈ S, lam i) := by
    simpa [R, Lagrange.nodal, hS] using
      (Polynomial.prod_X_sub_C_coeff_card_pred S lam (by omega : 0 < S.card))
  have hfeval (i : ι) (hi : i ∈ S) : f.eval (lam i) = lam i ^ 4 := by
    simp [f, R, Lagrange.eval_nodal_at_node hi]
  calc
    ∑ i ∈ S, lam i ^ 4 * Lagrange.nodalWeight S lam i =
        ∑ i ∈ S, f.eval (lam i) * Lagrange.nodalWeight S lam i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hfeval i hi]
    _ = f.coeff 3 := hcoeff
    _ = ∑ i ∈ S, lam i := by
      simp [f, R, hRcoeff, Polynomial.coeff_X_pow]

end

end ProofProject
