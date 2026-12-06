module

public import RestartedCG.QuarticExampleIncomingNormDifferentialStatement
public import ProofProject.GeneralDoubleOrthogonality

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open ProofProject Polynomial

theorem prescribedIncomingNormDifferential : PrescribedIncomingNormDifferential := by
  intro d q a p pnext u c h₀ h₁ ξ Δ w hξ hΔ hPQ hpdeg hFactor
  let Q := restartFourQ q
  let P := restartFourP
  let L := restartFourLPolynomial d q a
  let D (i : Fin 6) := Δ.derivative.eval (ξ i)
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  have hP (i : Fin 6) : P.eval (ξ i) ≠ 0 := by
    intro hz
    have hpq := hPQ i
    change P.eval (ξ i) * Q.eval (ξ i) = restartFourC at hpq
    rw [hz, zero_mul] at hpq
    exact hC hpq.symm
  have hQ (i : Fin 6) : Q.eval (ξ i) ≠ 0 := by
    intro hz
    have hpq := hPQ i
    change P.eval (ξ i) * Q.eval (ξ i) = restartFourC at hpq
    rw [hz, mul_zero] at hpq
    exact hC hpq.symm
  have hΔnd : (Lagrange.nodal Finset.univ ξ) = Δ := by
    unfold Δ restartFourDelta Lagrange.nodal
    rfl
  have hRaw (i : Fin 6) : w i = (ξ i - a) * Q.eval (ξ i) / D i := rfl
  have hDiv (R : ℝ[X]) (hR : R.natDegree < 5) : ∑ i, R.eval (ξ i) / D i = 0 := by
    have h := sum_eval_div_nodal_derivative_eq_zero ξ hξ hR
    rw [hΔnd] at h
    exact h
  have hsQ : ∑ i, w i * (pnext.eval (ξ i) / Q.eval (ξ i)) = 0 := by
    let R := (X - C a) * pnext
    have hdeg : R.natDegree < 5 := by
      have hS : (X - C a : ℝ[X]).natDegree = 1 := natDegree_X_sub_C _
      have h : R.natDegree ≤ (X - C a : ℝ[X]).natDegree + pnext.natDegree :=
        natDegree_mul_le
      rw [hS] at h
      exact h.trans_lt (by omega)
    rw [← hDiv R hdeg]
    apply Finset.sum_congr rfl
    intro i _
    rw [hRaw]
    simp only [R, eval_mul, eval_sub, eval_X, eval_C]
    field_simp [hQ i]
    <;> ring
  have hsL : ∑ i, w i * L.eval (ξ i) = 0 := by
    have hld (i : Fin 6) : (ξ i - a) * L.eval (ξ i) = -Δ.eval a := by
      have h := congrArg (fun R : ℝ[X] ↦ R.eval (ξ i)) (restartFourLPolynomial_identity d q a)
      simpa only [L, Δ, eval_mul, eval_sub, eval_X, eval_C, hΔ i, zero_sub] using h
    have hdeg : Q.natDegree < 5 := by
      rw [(restartFourQ_isMonicOfDegree q).natDegree_eq]
      decide
    calc
      _ = ∑ i, (-Δ.eval a) * (Q.eval (ξ i) / D i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hRaw, ← hld]
        ring
      _ = 0 := by rw [← Finset.mul_sum, hDiv Q hdeg, mul_zero]
  have hEntry (i : Fin 6) :
      p.eval (ξ i) / P.eval (ξ i) + pnext.eval (ξ i) / Q.eval (ξ i) =
        c / restartFourC + (u / restartFourC) * L.eval (ξ i) := by
    have he := congrArg (fun R : ℝ[X] ↦ R.eval (ξ i)) hFactor
    simp only [eval_mul, eval_add, eval_C, eval_X, hΔ i, zero_mul, add_zero] at he
    calc
      _ = (p.eval (ξ i) * Q.eval (ξ i) + P.eval (ξ i) * pnext.eval (ξ i)) /
          (P.eval (ξ i) * Q.eval (ξ i)) := by
        field_simp [hP i, hQ i]
        <;> ring
      _ = _ := by
        rw [show P.eval (ξ i) * Q.eval (ξ i) = _ from hPQ i]
        change (p.eval (ξ i) * (restartFourQ q).eval (ξ i) + restartFourP.eval (ξ i) * pnext.eval (ξ i)) / _ = _
        rw [he]
        field_simp [hC]
        <;> ring
  have hmass : ∑ i, w i = 1 := restartFourWeightP_sum_eq_one hξ
  have hsum : (∑ i, w i * (p.eval (ξ i) / P.eval (ξ i))) +
      (∑ i, w i * (pnext.eval (ξ i) / Q.eval (ξ i))) =
        (c / restartFourC) * (∑ i, w i) + (u / restartFourC) * (∑ i, w i * L.eval (ξ i)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = w i * (p.eval (ξ i) / P.eval (ξ i) + pnext.eval (ξ i) / Q.eval (ξ i)) := by ring
      _ = _ := by rw [hEntry]; ring
  rwa [hsQ, hmass, hsL, add_zero, mul_one, mul_zero, add_zero] at hsum

end ForsytheCG
