module

public import RestartedCG.QuarticExampleRootPolynomialDerivativeStatement

@[expose] public section


open scoped BigOperators Classical

namespace ForsytheCG

open Polynomial ProofProject

private theorem derivativeLinearProductBound {ι : Type} [DecidableEq ι]
    (roots : ι → ℝ) (x : ℝ) (bound : ∀ i, |x - roots i| ≤ 10) (k : ℕ)
    (s : Finset ι) (hs : s.card ≤ 8) :
    |((Polynomial.derivative^[k]) (∏ i ∈ s, (X - C (roots i)))).eval x| ≤
      (10 : ℝ) ^ s.card * 8 ^ k := by
  induction k generalizing s with
  | zero =>
    simp only [Function.iterate_zero_apply, eval_prod, eval_sub, eval_X, eval_C, Finset.abs_prod,
      pow_zero, mul_one]
    simpa using Finset.prod_le_prod₀ (s := s) (f := fun i ↦ |x - roots i|)
      (g := fun _ ↦ (10 : ℝ)) (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ bound i)
  | succ k ih =>
    rw [Function.iterate_succ_apply, derivative_prod_finset]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, mul_one]
    rw [iterate_derivative_sum]
    simp only [eval_finsetSum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i ∈ s, (10 : ℝ) ^ s.card * 8 ^ k := by
        apply Finset.sum_le_sum
        intro i _
        have hcard := Finset.card_le_card (Finset.erase_subset i s)
        exact (ih (s.erase i) (hcard.trans hs)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hcard) (by positivity))
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, pow_succ]
        have hsc : (s.card : ℝ) ≤ 8 := by exact_mod_cast hs
        calc
          _ ≤ (8 : ℝ) * ((10 : ℝ) ^ s.card * 8 ^ k) :=
            mul_le_mul_of_nonneg_right hsc (by positivity)
          _ = _ := by ring

theorem prescribedRootPolynomialDerivativeBounds : PrescribedRootPolynomialDerivativeBounds := by
  intro q hq x hx
  let roots : Fin 7 → ℝ := ![restartFourPRoot 0, restartFourPRoot 1, restartFourPRoot 2,
    restartFourPRoot 3, restartFourQFixedRoot 0, restartFourQFixedRoot 1, restartFourQFixedRoot 2]
  have hproduct : restartFourR = ∏ i : Fin 7, (X - C (roots i)) := by
    simp [restartFourR, restartFourP, restartFourQbar, roots, Fin.prod_univ_succ]
    ring
  have hp (i : Fin 4) : (-5 : ℝ) ≤ restartFourPRoot i ∧ restartFourPRoot i ≤ 5 := by
    fin_cases i <;> norm_num [restartFourPRoot]
  have hqf (i : Fin 3) : (-5 : ℝ) ≤ restartFourQFixedRoot i ∧ restartFourQFixedRoot i ≤ 5 := by
    fin_cases i <;> norm_num [restartFourQFixedRoot]
  have hroots (i : Fin 7) : (-5 : ℝ) ≤ roots i ∧ roots i ≤ 5 := by
    fin_cases i
    · exact hp 0
    · exact hp 1
    · exact hp 2
    · exact hp 3
    · exact hqf 0
    · exact hqf 1
    · exact hqf 2
  have hbound (i : Fin 7) : |x - roots i| ≤ 10 := by
    rw [abs_le]
    constructor <;> linarith only [hx.1, hx.2, (hroots i).1, (hroots i).2]
  have hB (k : ℕ) (hk : k ≤ 5) : |rootQDerivativeCoefficient k x| ≤ supplementDyadic 39 := by
    rw [rootQDerivativeCoefficient, hproduct]
    have h := derivativeLinearProductBound roots x hbound k Finset.univ (by simp)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    apply h.trans
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) hk)
      (by positivity)).trans
    norm_num [supplementDyadic]
  refine ⟨hB, ?_⟩
  intro k hk
  have hqgap : |x - q| ≤ 10 := by
    rw [abs_le]
    constructor <;> linarith only [hx.1, hx.2, hq.1, hq.2]
  unfold rootXDerivativeCoefficient
  apply (abs_add_le _ _).trans_lt
  simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k + 1))]
  calc
    _ ≤ supplementDyadic 39 * 10 + 5 * supplementDyadic 39 := by
      apply add_le_add
      · exact mul_le_mul (hB (k + 1) (by omega)) hqgap (abs_nonneg _)
          (zpow_pos (by norm_num) _).le
      · exact mul_le_mul (by exact_mod_cast (show k + 1 ≤ 5 by omega)) (hB k (by omega))
          (abs_nonneg _) (by norm_num)
    _ < _ := by norm_num [supplementDyadic]

end ForsytheCG