module

public import RestartedCG.GenericCoreQuadraticMomentStatement
public import ProofProject.TwoRestartNonlinearFactorChart

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject

theorem genericCoreQuadraticMoment : GenericCoreQuadraticMoment := by
  intro s ξ w wPlus wNext D DPlus v a U ν CPlus Δ e hξ hv hν hC hFirst hPlus hNext hOrth he
  have hTop (i : Fin (s + 2)) : (ξ i - a) * (corePolynomialDividedDifference Δ a).eval (ξ i) =
      -Δ.eval a := by
    have hDiv : (X - C a) * corePolynomialDividedDifference Δ a = Δ - C (Δ.eval a) := by
      apply eq_sub_iff_add_eq.mpr
      have h := modByMonic_add_div Δ (X - C a)
      rw [modByMonic_X_sub_C_eq_C_eval] at h
      exact (add_comm _ _).trans h
    have hh := congrArg (Polynomial.eval (ξ i)) hDiv
    have hZero : Δ.eval (ξ i) = 0 := Lagrange.eval_nodal_at_node (Finset.mem_univ i)
    simpa only [eval_mul, eval_sub, eval_X, eval_C, hZero, zero_sub] using hh
  have hLagrange : ∑ i, v.eval (ξ i) / Δ.derivative.eval (ξ i) = 0 := by
    have hv' : v.natDegree < s + 2 := by omega
    have hh := twoRestart_sum_eval_div_nodal_derivative_eq_topCoeff ξ hξ (by omega) hv'
    exact hh.trans (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
  have hLinear : ∑ i, w i * D.eval (ξ i) * e i * v.eval (ξ i) = 0 := by
    calc
      _ = (-ν * U * Δ.eval a) * ∑ i, v.eval (ξ i) / Δ.derivative.eval (ξ i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hFirst, he]
        have hh := hTop i
        calc
          _ = ν * U * ((ξ i - a) * (corePolynomialDividedDifference Δ a).eval (ξ i)) *
              (v.eval (ξ i) / Δ.derivative.eval (ξ i)) := by ring
          _ = _ := by rw [hh]; ring
      _ = 0 := by rw [hLagrange, mul_zero]
  have hAlg (i : Fin (s+2)) :
      wNext i * D.eval (ξ i) * v.eval (ξ i) =
        wPlus i * DPlus.eval (ξ i) * v.eval (ξ i) +
        (w i * D.eval (ξ i) * e i * v.eval (ξ i)) / ν +
        (w i * D.eval (ξ i) * e i ^ 2 * v.eval (ξ i)) / (ν * CPlus) := by
    rw [hNext, hPlus]
    dsimp only [e]
    field_simp [hν, hC]
    ring
  simp only [hAlg, Finset.sum_add_distrib, ← Finset.sum_div, hLinear, hOrth, zero_div, zero_add]

end RestartedCG
