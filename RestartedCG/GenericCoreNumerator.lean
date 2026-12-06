module

public import RestartedCG.GenericCoreNumeratorStatement
public import ProofProject.TwoRestartNonlinearFactorChart

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject

theorem genericCoreNumerator_identity : genericCoreNumeratorStatement := by
  intro s ξ w D
  dsimp only
  intro hs hξ hD hν horth
  let Δ := Lagrange.nodal Finset.univ ξ
  let ν := ∑ i, w i * (D.eval (ξ i)) ^ 2
  let N := genericCoreNumerator s ξ w D
  let a := -N.coeff 0 / ν
  have hN (i : Fin (s + 2)) : N.eval (ξ i) = w i * D.eval (ξ i) * Δ.derivative.eval (ξ i) :=
    Lagrange.eval_interpolate_at_node (fun i ↦ w i * D.eval (ξ i) * Δ.derivative.eval (ξ i))
      hξ.injOn (Finset.mem_univ i)
  have hΔ' (i : Fin (s + 2)) : Δ.derivative.eval (ξ i) ≠ 0 := by
    have h := Lagrange.nodalWeight_ne_zero (s := Finset.univ) (v := ξ) hξ.injOn (Finset.mem_univ i)
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ i)] at h
    intro hz
    change (Lagrange.nodal Finset.univ ξ).derivative.eval (ξ i) = 0 at hz
    exact h (by rw [hz, inv_zero])
  have hdegree : N.natDegree < s + 2 := by
    by_cases h : N = 0
    · simp [h]
    · apply (natDegree_lt_iff_degree_lt h).mpr
      have h := Lagrange.degree_interpolate_lt (r := fun i ↦ w i * D.eval (ξ i) * Δ.derivative.eval (ξ i))
        (s := Finset.univ) hξ.injOn
      simpa only [N, genericCoreNumerator, Δ, Finset.card_univ, Fintype.card_fin] using h
  have hmoment (k : ℕ) :
      (∑ i, N.eval (ξ i) * ξ i ^ k / Δ.derivative.eval (ξ i)) =
        ∑ i, w i * D.eval (ξ i) * ξ i ^ k := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hN]
    field_simp [hΔ' i]
  have hn1 : N.natDegree ≤ 1 := by
    apply twoRestart_natDegree_le_one_of_nodal_moments ξ hξ hdegree
    intro j
    have hp : (X ^ (j : ℕ) : ℝ[X]).natDegree < s := by simpa only [natDegree_X_pow] using j.isLt
    rw [hmoment]
    simpa only [eval_pow, eval_X] using horth _ hp
  have hp : (X ^ s - D).natDegree < s := by
    rw [← neg_sub, natDegree_neg]
    exact hD.natDegree_sub_X_pow hs.ne'
  have hms : (∑ i, w i * D.eval (ξ i) * ξ i ^ s) = ν := by
    have h := horth _ hp
    simp only [eval_sub, eval_pow, eval_X, mul_sub, Finset.sum_sub_distrib] at h
    calc
      _ = ∑ i, w i * D.eval (ξ i) * D.eval (ξ i) := sub_eq_zero.mp h
      _ = ν := by simp only [ν, pow_two, mul_assoc]
  have hcoef : N.coeff 1 = ν := by
    have hd : (N * X ^ s).natDegree < s + 2 := by
      apply lt_of_le_of_lt natDegree_mul_le
      rw [natDegree_X_pow]
      omega
    have h := twoRestart_sum_eval_div_nodal_derivative_eq_topCoeff ξ hξ (by omega) hd
    simp only [eval_mul, eval_pow, eval_X] at h
    change (∑ i, N.eval (ξ i) * ξ i ^ s / Δ.derivative.eval (ξ i)) = _ at h
    rw [hmoment, hms] at h
    rw [show s + 2 - 1 = 1 + s by omega, coeff_mul_X_pow] at h
    exact h.symm
  have hform : N = C ν * (X - C a) := by
    have hc : -ν * a = N.coeff 0 := by
      have hν' : ν ≠ 0 := hν.ne'
      calc
        -ν * a = N.coeff 0 * (ν * ν⁻¹) := by simp only [a, div_eq_mul_inv]; ring
        _ = _ := by rw [mul_inv_cancel₀ hν', mul_one]
    calc
      N = C (N.coeff 1) * X + C (N.coeff 0) := eq_X_add_C_of_natDegree_le_one hn1
      _ = _ := by rw [hcoef, ← hc, map_mul, map_neg]; ring
  refine ⟨hform, ?_⟩
  intro i
  apply (eq_div_iff (hΔ' i)).mpr
  rw [← hN i, hform, eval_mul, eval_C, eval_sub, eval_X, eval_C]

end RestartedCG

#print axioms RestartedCG.genericCoreNumerator_identity
