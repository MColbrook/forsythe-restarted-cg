module

public import RestartedCG.QuarticExampleCubicEvaluationDerivativeStatement

@[expose] public section


open Polynomial

namespace ForsytheCG

private theorem cubic_eval_eq_sum (p : ℝ[X]) (hp : p.natDegree ≤ 3) (x : ℝ) :
    p.eval x = ∑ j : Fin 4, p.coeff (j : ℕ) * x ^ (j : ℕ) := by
  rw [p.eval_eq_sum_range' (Nat.lt_succ_of_le hp) x]
  exact (Fin.sum_univ_eq_sum_range (fun j ↦ p.coeff j * x ^ j) 4).symm

private theorem cubic_sum_bound (u : Fin 4 → ℝ) (x M : ℝ) (hx : |x| ≤ 5) (hM : 0 ≤ M)
    (hu : ∀ j, |u j| ≤ M) : |∑ j : Fin 4, u j * x ^ (j : ℕ)| ≤ 512 * M := by
  calc
    _ ≤ ∑ j : Fin 4, |u j * x ^ (j : ℕ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 4, M * 125 := Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul, abs_pow]
      have hj : (j : ℕ) ≤ 3 := by omega
      have hPow : |x| ^ (j : ℕ) ≤ (125 : ℝ) := by
        calc
          _ ≤ (5 : ℝ) ^ (j : ℕ) := pow_le_pow_left₀ (abs_nonneg _) hx _
          _ ≤ (5 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) hj
          _ = _ := by norm_num
      exact mul_le_mul (hu j) hPow (by positivity) hM
    _ ≤ _ := by norm_num [Fin.sum_univ_succ]; linarith only [hM]

theorem prescribedCubicEvaluationDerivative : PrescribedCubicEvaluationDerivative := by
  intro p a x B D hp hx hB hD hCoeff hDiff
  choose v hV hBound using hDiff
  refine ⟨?_, ∑ j : Fin 4, v j * x ^ (j : ℕ), ?_, cubic_sum_bound v x D hx hD hBound⟩
  · rw [cubic_eval_eq_sum (p a) (hp a) x]
    exact cubic_sum_bound (fun j ↦ (p a).coeff (j : ℕ)) x B hx hB hCoeff
  · have hEq : (fun b ↦ (p b).eval x) =
        (fun b ↦ ∑ j : Fin 4, (p b).coeff (j : ℕ) * x ^ (j : ℕ)) :=
      funext fun b ↦ cubic_eval_eq_sum (p b) (hp b) x
    rw [hEq]
    exact HasDerivAt.fun_sum fun j _ ↦ (hV j).mul_const _

end ForsytheCG

#print axioms ForsytheCG.prescribedCubicEvaluationDerivative
