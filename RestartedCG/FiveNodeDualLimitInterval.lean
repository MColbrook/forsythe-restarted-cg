module

public import RestartedCG.FiveNodeDualLimitIntervalStatement

@[expose] public section


open Polynomial Filter Set

namespace RestartedCG

theorem fiveNodeDualLimitIntervalOnFiniteSets : FiveNodeDualLimitIntervalOnFiniteSets := by
  classical
  intro ι _ J A x l u v P R h β D hx hl hu hh hR hv hRec hSl hSu hβ hA
  have hD (i : ι) (hi : i ∈ J) : D.derivative.eval (x i) ≠ 0 := by
    change (Lagrange.nodal J x).derivative.eval (x i) ≠ 0
    rw [Lagrange.eval_nodal_derivative_eval_node_eq hi]
    exact Lagrange.eval_nodal_not_at_node fun k hk hki ↦
      ((Finset.mem_erase.mp hk).1).symm (hx hi (Finset.mem_of_mem_erase hk) hki)
  have hVal (i : ι) (hi : i ∈ J) :
      R.eval (x i) = v i * (P.eval (x i) * D.derivative.eval (x i)) / h := by
    have he := (eq_div_iff (hD i hi)).mp (hRec i hi)
    apply (eq_div_iff hh.ne').mpr
    calc
      _ = h * R.eval (x i) := mul_comm _ _
      _ = _ := by rw [← he]; ring
  let θ := -R.coeff 0
  have hp : R = X - C θ := by
    rw [hR.2.eq_X_add_C hR.1]
    simp [θ]
  have hLeft : R.eval (x l) ≤ 0 := by
    rw [hVal l hl]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (hv l) hSl) hh.le
  have hRight : 0 ≤ R.eval (x u) := by
    rw [hVal u hu]
    exact div_nonneg (mul_nonneg (hv u) hSu) hh.le
  rw [hp, eval_sub, eval_X, eval_C] at hLeft hRight
  have hθ : θ ∈ Icc (x l) (x u) := ⟨sub_nonpos.mp hLeft, sub_nonneg.mp hRight⟩
  refine ⟨θ, hθ, hp, ?_⟩
  intro z hz
  change (Lagrange.nodal A x * R).eval z = 0 at hz
  rw [eval_mul, hp, eval_sub, eval_X, eval_C, mul_eq_zero] at hz
  rcases hz with hz | hz
  · rw [Lagrange.eval_nodal, Finset.prod_eq_zero_iff] at hz
    obtain ⟨i, hi, hz⟩ := hz
    rw [sub_eq_zero.mp hz]
    exact hA i hi
  · rw [sub_eq_zero.mp hz]
    exact hθ.2.trans hβ

theorem fiveNodeDualLimitInterval : FiveNodeDualLimitInterval := by
  intro ι _ _ J A
  exact fiveNodeDualLimitIntervalOnFiniteSets J A

end RestartedCG
