module

public import RestartedCG.GenericCoreRecoveryStatement
public import ProofProject.TwoRestartNonlinearFactorChart

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject
open scoped BigOperators

/-- The linear nodal numerator determines orthogonality and normalization
for any monic polynomial of the stated degree. -/
private theorem barycentric_moments {s : ℕ} (ξ w : Fin (s + 2) → ℝ)
    (hξ : Function.Injective ξ) (D : ℝ[X]) (hD : IsMonicOfDegree D s) (a ν : ℝ)
    (h : ∀ i, w i * D.eval (ξ i) = ν * (ξ i - a) /
      (Lagrange.nodal Finset.univ ξ).derivative.eval (ξ i)) :
    (∀ p : ℝ[X], p.natDegree < s → ∑ i, w i * D.eval (ξ i) * p.eval (ξ i) = 0) ∧
      (∑ i, w i * (D.eval (ξ i)) ^ 2) = ν := by
  let Δ := Lagrange.nodal Finset.univ ξ
  have hsum (p : ℝ[X]) (hp : p.natDegree ≤ s) :
      (∑ i, w i * D.eval (ξ i) * p.eval (ξ i)) = ν * ((X - C a) * p).coeff (s + 1) := by
    have hd := natDegree_mul_le (p := X - C a) (q := p)
    rw [natDegree_X_sub_C] at hd
    have hC := twoRestart_sum_eval_div_nodal_derivative_eq_topCoeff ξ hξ
      (by omega : 0 < s + 2) (R := (X - C a) * p) (by omega)
    have hC' : (∑ i, ((X - C a) * p).eval (ξ i) / Δ.derivative.eval (ξ i)) =
        ((X - C a) * p).coeff (s + 1) := hC
    rw [← hC', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [h i, eval_mul, eval_sub, eval_C, eval_X]
    ring
  constructor
  · intro p hp
    have hd := natDegree_mul_le (p := X - C a) (q := p)
    rw [natDegree_X_sub_C] at hd
    rw [hsum p hp.le, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  · have hprod : IsMonicOfDegree ((X - C a) * D) (s + 1) := by
      simpa only [Nat.add_comm 1 s] using (isMonicOfDegree_X_sub_one a).mul hD
    calc
      _ = ∑ i, w i * D.eval (ξ i) * D.eval (ξ i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ν := by
        have htop : ((X - C a) * D).coeff (s + 1) = 1 := by
          rw [← hprod.natDegree_eq]
          exact hprod.leadingCoeff_eq
        rw [hsum D hD.natDegree_eq.le, htop, mul_one]

theorem genericCoreRecovery : genericCoreRecoveryStatement := by
  intro s ξ D DPlus H a U CPlus
  dsimp only
  intro hξ hD hDPlus hC hDne hv hprod
  let Δ := Lagrange.nodal Finset.univ ξ
  let v := fun i ↦ (ξ i - a) / (D.eval (ξ i) * Δ.derivative.eval (ξ i))
  let ν := (∑ i, v i)⁻¹
  let w := fun i ↦ ν * v i
  let wPlus := fun i ↦ w i * (D.eval (ξ i)) ^ 2 / ν
  let aPlus := a + U * Δ.eval a / CPlus
  have hsum : 0 < ∑ i, v i := Finset.sum_pos (fun i _ ↦ hv i) Finset.univ_nonempty
  have hν : 0 < ν := inv_pos.mpr hsum
  have hw : (∑ i, w i) = 1 := by
    dsimp only [w, ν]
    rw [← Finset.mul_sum, inv_mul_cancel₀ hsum.ne']
  have hwpos (i : Fin (s + 2)) : 0 < w i := mul_pos hν (hv i)
  have hΔ' (i : Fin (s + 2)) : Δ.derivative.eval (ξ i) ≠ 0 := by
    have h := Lagrange.nodalWeight_ne_zero (s := Finset.univ) (v := ξ) hξ.injOn (Finset.mem_univ i)
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ i)] at h
    intro hh
    change (Lagrange.nodal Finset.univ ξ).derivative.eval (ξ i) = 0 at hh
    exact h (by rw [hh, inv_zero])
  have hb (i : Fin (s + 2)) : w i * D.eval (ξ i) = ν * (ξ i - a) / Δ.derivative.eval (ξ i) := by
    dsimp only [w, v]
    field_simp [hΔ' i, hDne i]
  obtain ⟨horth, henergy⟩ := barycentric_moments ξ w hξ D hD a ν hb
  have hwPlus : (∑ i, wPlus i) = 1 := by
    dsimp only [wPlus]
    rw [← Finset.sum_div, henergy, div_self hν.ne']
  have hwPluspos (i : Fin (s + 2)) : 0 < wPlus i :=
    div_pos (mul_pos (hwpos i) (sq_pos_of_ne_zero (hDne i))) hν
  have hbPlus (i : Fin (s + 2)) : wPlus i * DPlus.eval (ξ i) = CPlus * (ξ i - aPlus) / Δ.derivative.eval (ξ i) := by
    have hz : Δ.eval (ξ i) = 0 := Lagrange.eval_nodal_at_node (Finset.mem_univ i)
    have hdd := modByMonic_add_div Δ (X - C a)
    rw [modByMonic_X_sub_C_eq_C_eval] at hdd
    have he := congrArg (fun T : ℝ[X] ↦ T.eval (ξ i)) hdd
    simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, hz] at he
    have he' : (ξ i - a) * (corePolynomialDividedDifference Δ a).eval (ξ i) = -Δ.eval a :=
      by simpa only [corePolynomialDividedDifference] using eq_neg_of_add_eq_zero_right he
    have hP := congrArg (fun T : ℝ[X] ↦ T.eval (ξ i)) hprod
    simp only [eval_mul, eval_add, eval_C] at hP
    change D.eval (ξ i) * DPlus.eval (ξ i) =
      CPlus + Δ.eval (ξ i) * H.eval (ξ i) + U * (corePolynomialDividedDifference Δ a).eval (ξ i) at hP
    rw [hz, zero_mul, add_zero] at hP
    calc
      _ = (w i * D.eval (ξ i)) * (D.eval (ξ i) * DPlus.eval (ξ i) / ν) := by dsimp only [wPlus]; ring
      _ = ((ξ i - a) * (D.eval (ξ i) * DPlus.eval (ξ i))) / Δ.derivative.eval (ξ i) := by
        rw [hb i]
        field_simp [hν.ne', hΔ' i]
      _ = _ := by
        apply congrArg (fun v : ℝ ↦ v / Δ.derivative.eval (ξ i))
        rw [hP, mul_add, mul_left_comm (ξ i - a) U, he']
        dsimp only [aPlus]
        field_simp [hC.ne']
        ring
  obtain ⟨horthPlus, henergyPlus⟩ := barycentric_moments ξ wPlus hξ DPlus hDPlus aPlus CPlus hbPlus
  exact ⟨hν, hw, hwpos, hb, horth, henergy, hwPlus, hwPluspos, hbPlus, horthPlus, henergyPlus⟩

end RestartedCG

#print axioms RestartedCG.genericCoreRecovery
