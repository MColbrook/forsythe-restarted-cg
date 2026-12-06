module

public import RestartedCG.GenericExternalFactorProjectionStatement

@[expose] public section


namespace RestartedCG

open Polynomial

theorem genericExternalFactorProjection : GenericExternalFactorProjection := by
  intro s ξ S V a c Cg dC dU A Δ dd hξ hΔ hc hxa hS hNodal
  have hBase : (X - C a) * dd = Δ - C (Δ.eval a) := by
    apply eq_sub_iff_add_eq.mpr
    have h := modByMonic_add_div Δ (X - C a)
    rw [modByMonic_X_sub_C_eq_C_eval] at h
    exact (add_comm _ _).trans h
  have hEval (i : Fin (s+2)) : (ξ i - a) * dd.eval (ξ i) = -Δ.eval a := by
    have hh := congrArg (fun p : ℝ[X] ↦ p.eval (ξ i)) hBase
    have hz : Δ.eval (ξ i) = 0 := Lagrange.eval_nodal_at_node (Finset.mem_univ i)
    simpa only [eval_mul, eval_sub, eval_C, eval_X, hz, zero_sub] using hh
  have hInject : Function.Injective (fun i : Fin (s + 2) ↦ dd.eval (ξ i)) := by
    intro i j h
    have hi := hEval i
    have hj := hEval j
    have hne : dd.eval (ξ j) ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hj
      exact hΔ (by linarith only [hj])
    change dd.eval (ξ i) = dd.eval (ξ j) at h
    rw [h] at hi
    have hSub : ξ i - a = ξ j - a := mul_right_cancel₀ hne (hi.trans hj.symm)
    exact hξ (by linarith only [hSub])
  let i : Fin (s + 2) := ⟨0, by omega⟩
  let j : Fin (s + 2) := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have hh := congrArg Fin.val h
    norm_num [i,j] at hh
  have hUniq (k : Fin (s + 2)) : dC + dU * dd.eval (ξ k) = Cg + A a * dd.eval (ξ k) := by
    have h := hNodal k
    have hz : Δ.eval (ξ k) = 0 := Lagrange.eval_nodal_at_node (Finset.mem_univ k)
    simpa only [hS, eval_mul, eval_add, eval_C, hz, zero_mul, add_zero] using h
  have hDiff : (dU - A a) * (dd.eval (ξ i) - dd.eval (ξ j)) = 0 := by
    linear_combination hUniq i - hUniq j
  have hU : dU = A a :=
    sub_eq_zero.mp ((mul_eq_zero.mp hDiff).resolve_right (sub_ne_zero.mpr (hInject.ne hij)))
  have hC : dC = Cg := by
    have h := hUniq i
    rw [hU] at h
    exact add_right_cancel h
  refine ⟨hC, hU, ?_⟩
  intro h hh hExt
  have hEvalS := congrArg (fun p : ℝ[X] ↦ p.eval h) hS
  simp only [eval_add, eval_mul, eval_C] at hEvalS
  have hCombo : Δ.eval h * V.eval h + 2 * dC + dd.eval h * dU = S.eval h + dC := by
    linear_combination -hEvalS
  calc
    _ = (-2/c) * (S.eval h + dC) := by rw [← hCombo]; ring
    _ = _ := by rw [hExt, hC]; ring

end RestartedCG
