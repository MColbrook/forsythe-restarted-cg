module
public import Krylov.HermitianResidual
public import RestartedCG.DualTransport

/-! # Reciprocal nodes and the dual orthogonal polynomials

The reversal uses Mathlib's coefficient reflection. Finite-set orthogonal
duality and the scalar two-cycle weight calculation are reused from
`RestartedCG.DualTransport`.
-/
@[expose] public section
noncomputable section
open Polynomial
open scoped BigOperators

namespace ForsytheKrylov.Hermitian
variable {ι : Type*} [Fintype ι]

theorem reflected_eval {s : ℕ} {p : ℝ[X]} (hd : p.natDegree ≤ s) {x : ℝ} (hx : x ≠ 0) :
    (reflect s p).eval x⁻¹*x^s = p.eval x := by
  let _ := invertibleOfNonzero hx
  simpa only [invOf_eq_inv, eval₂_id] using eval₂_reflect_mul_pow (RingHom.id ℝ) x s p hd

theorem reflected_monic {s : ℕ} {p : ℝ[X]} (hp : admissible s p) :
    (reflect s p).Monic ∧ (reflect s p).natDegree = s := by
  have hd : (reflect s p).natDegree ≤ s := natDegree_reflect_le.trans (max_le le_rfl hp.2)
  have hc : (reflect s p).coeff s = 1 := by simp [revAt_le,coeff_zero_eq_eval_zero,hp.1]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one s hd hc,
    natDegree_eq_of_le_of_coeff_ne_zero hd (by rw [hc]; exact one_ne_zero)⟩

theorem reciprocal_energy {s : ℕ} {x w : ι → ℝ} {p : ℝ[X]}
    (hx0 : ∀ i, x i ≠ 0) (hp : admissible s p) :
    energy x w p = ∑ i, (x i^(2*s)*w i) * (reflect s p).eval (x i)⁻¹ ^ 2 := by
  apply Finset.sum_congr rfl
  intro i _
  rw [← reflected_eval hp.2 (hx0 i),pow_mul]
  ring

theorem reciprocal_orthogonality {s : ℕ} {x w : ι → ℝ} {p : ℝ[X]}
    (hx0 : ∀ i, x i ≠ 0) (hp : minimizes s x w p) (F : ℝ[X]) (hF : F.degree < s) :
    ∑ i, x i^(2*s)*w i*(reflect s p).eval (x i)⁻¹*F.eval (x i)⁻¹ = 0 := by
  by_cases hz : F = 0
  · simp [hz]
  have hd : F.natDegree < s := (natDegree_lt_iff_degree_lt hz).mpr hF
  have hzero : (reflect s F).eval 0 = 0 := by
    rw [←coeff_zero_eq_eval_zero,coeff_reflect,revAt_zero,coeff_eq_zero_of_natDegree_lt hd]
  have ho := orthogonality hp hzero (natDegree_reflect_le.trans (max_le le_rfl hd.le))
  convert ho using 1
  apply Finset.sum_congr rfl
  intro i _
  have he := reflected_eval hd.le (inv_ne_zero (hx0 i))
  rw [inv_inv] at he
  rw [← reflected_eval hp.1.2 (hx0 i), ← he]
  rw [show x i^(2*s) = (x i^s)^2 by rw [←pow_mul]; congr 1; omega, inv_pow]
  field_simp

/-- At successive steps on a fixed strictly positive support, reciprocal
duality gives the transport of each dual value and the corresponding
two-step change in the positive dual weights. -/
theorem reciprocal_dual_orbit {s : ℕ} {x : ι → ℝ} {w : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0) (hs : s < Fintype.card ι)
    (hw : ∀ k i, 0 < w k i) (hm : ∀ k, minimizes s x (w k) (p k))
    (hh : ∀ k, 0 < energy x (w k) (p k))
    (hu : ∀ k i, w (k+1) i = w k i*(p k).eval (x i)^2/energy x (w k) (p k)) :
    let z := fun i ↦ (x i)⁻¹
    let D := Lagrange.nodal Finset.univ z
    let d := Fintype.card ι-s-1
    let v := fun k i ↦ x i^(2*s)*w k i
    let ν := fun k i ↦ ((D.derivative.eval (z i))^2*v k i)⁻¹
    let H := fun k ↦ energy x (w k) (p k)
    ∃ K : ℕ → ℝ[X], (∀ k, (K k).Monic ∧ (K k).natDegree = d) ∧
      (∀ k i, v k i*(reflect s (p k)).eval (z i) = H k*(K k).eval (z i)/D.derivative.eval (z i)) ∧
      (∀ k (F : ℝ[X]), F.degree < d → ∑ i, ν k i*(K k).eval (z i)*F.eval (z i) = 0) ∧
      (∀ k i, H (k+1)*(K (k+1)).eval (z i) =
        (p k).eval (x i)*(p (k+1)).eval (x i)*(K k).eval (z i)) ∧
      ∀ k i, ν (k+2) i =
        (H k/H (k+1))*ν k i*((K k).eval (z i)/(K (k+1)).eval (z i))^2 := by
  classical
  intro z D d v ν H
  have hzin : Function.Injective z := inv_injective.comp hx
  have hv k i : 0 < v k i := by
    change 0 < x i^(2*s)*w k i
    rw [show 2*s = s*2 by omega,pow_mul]
    exact mul_pos (sq_pos_of_ne_zero (pow_ne_zero _ (hx0 i))) (hw k i)
  have dual (k : ℕ) := RestartedCG.finiteOrthogonalDuality (Finset.univ : Finset ι) z (v k) s
    (reflect s (p k)) (H k) hzin.injOn (by simpa using hs) (fun i _ ↦ hv k i)
    (reflected_monic (hm k).1).1 (reflected_monic (hm k).1).2 (hh k)
    (reciprocal_energy hx0 (hm k).1) (fun F hF ↦ reciprocal_orthogonality hx0 (hm k) F hF)
  choose K hmon hdeg hrel horth using dual
  have hrel' (k i) := hrel k i (Finset.mem_univ i)
  have hD (i) : D.derivative.eval (z i) ≠ 0 := by
    have ht := Lagrange.nodalWeight_ne_zero hzin.injOn (Finset.mem_univ i)
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ i)] at ht
    exact fun zz ↦ ht (by change (D.derivative.eval (z i))⁻¹ = 0; rw [zz, inv_zero])
  have rel (k i) : w k i * (p k).eval (x i) =
      H k*((K k).eval (z i)/(x i)^s)/D.derivative.eval (z i) := by
    have hr := hrel' k i
    have he := reflected_eval (hm k).1.2 (hx0 i)
    change (reflect s (p k)).eval (z i)*x i^s = _ at he
    change x i^(2*s)*w k i*(reflect s (p k)).eval (z i) =
      H k*(K k).eval (z i)/D.derivative.eval (z i) at hr
    rw [show 2*s = s*2 by omega,pow_mul] at hr
    rw [← he]
    field_simp [hD i, hx0 i] at hr ⊢
    linear_combination hr
  have transport (k i) := RestartedCG.dualWeightTransport (D.derivative.eval (z i))
    (w k i) (w (k+1) i) (w (k+2) i) ((p k).eval (x i)) ((p (k+1)).eval (x i))
    ((K k).eval (z i)/x i^s) ((K (k+1)).eval (z i)/x i^s) (H k) (H (k+1))
    (hD i) (hw k i) (hw (k+2) i) (hh k) (hh (k+1)) (hu k i) (hu (k+1) i)
    (rel k i) (rel (k+1) i)
  refine ⟨K,fun k ↦ ⟨hmon k,by simpa [d] using hdeg k⟩,hrel',?_,?_,?_⟩
  · intro k F hF; apply horth k F; simpa [d] using hF
  · intro k i
    have h := (transport k i).1
    field_simp [hx0 i] at h
    linarith only [h]
  · intro k i
    have ht := (transport k i).2
    rw [div_div_div_cancel_right₀ (pow_ne_zero s (hx0 i))] at ht
    change (D.derivative.eval (z i)^2*(x i^(2*s)*w (k+2) i))⁻¹ =
      (H k/H (k+1))*(D.derivative.eval (z i)^2*(x i^(2*s)*w k i))⁻¹*
      ((K k).eval (z i)/(K (k+1)).eval (z i))^2
    rw [show D.derivative.eval (z i)^2*(x i^(2*s)*w (k+2) i) =
      (D.derivative.eval (z i)^2*w (k+2) i)*x i^(2*s) by ring,
      show D.derivative.eval (z i)^2*(x i^(2*s)*w k i) =
      (D.derivative.eval (z i)^2*w k i)*x i^(2*s) by ring]
    simp only [mul_inv_rev] at ht ⊢
    rw [ht]; ring

end ForsytheKrylov.Hermitian
