module

public import ProofProject.GeneralMonic
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section


/-!
# Elementary recovery on six nodes

This module treats the finite-dimensional Lagrange algebra for a cubic on six
distinct nodes. A vector whose first three moments vanish is a nodal-weight
vector multiplied by a quadratic. Applied to `w_i P(lambda_i)`, the leading
coefficient of that quadratic is the cubic energy.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

/-- Lagrange's nodal weight on a set of six labelled nodes. -/
def sixNodeNodalWeight (lam : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  Lagrange.nodalWeight Finset.univ lam i

/-- Leading-coefficient extraction by interpolation on six nodes. -/
theorem lagrange_six_coeff_five
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {f : Polynomial ℝ} (hfdeg : f.degree < (6 : WithBot ℕ)) :
    ∑ i : Fin 6, f.eval (lam i) * sixNodeNodalWeight lam i =
      f.coeff 5 := by
  have hinterp := Lagrange.eq_interpolate
    (s := (Finset.univ : Finset (Fin 6))) (v := lam)
    hlam.injOn (by simpa using hfdeg)
  have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff 5) hinterp
  rw [Lagrange.interpolate_apply] at hcoeff
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul] at hcoeff
  rw [hcoeff]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  symm
  have hdeg : (Lagrange.basis Finset.univ lam i).natDegree = 5 := by
    simpa using Lagrange.natDegree_basis hlam.injOn hi
  calc
    (Lagrange.basis Finset.univ lam i).coeff 5 =
        (Lagrange.basis Finset.univ lam i).leadingCoeff := by
      rw [Polynomial.leadingCoeff, hdeg]
    _ = (∏ j ∈ (Finset.univ : Finset (Fin 6)).erase i,
          (lam i - lam j))⁻¹ :=
      Lagrange.leadingCoeff_basis hlam.injOn hi
    _ = sixNodeNodalWeight lam i := by
      simp [sixNodeNodalWeight, Lagrange.nodalWeight,
        Finset.prod_inv_distrib]

/-- The first six power moments of the six-node nodal weights. -/
theorem lagrange_six_power_moments
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam) (j : Fin 6) :
    ∑ i : Fin 6, lam i ^ (j : ℕ) * sixNodeNodalWeight lam i =
      if (j : ℕ) = 5 then 1 else 0 := by
  have hdeg : ((Polynomial.X : Polynomial ℝ) ^ (j : ℕ)).degree <
      (6 : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow]
    exact_mod_cast j.isLt
  have h := lagrange_six_coeff_five hlam hdeg
  simpa [Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.coeff_X_pow, eq_comm] using h

theorem lagrange_six_moment_zero
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {j : ℕ} (hj : j < 5) :
    ∑ i : Fin 6, sixNodeNodalWeight lam i * lam i ^ j = 0 := by
  have h := lagrange_six_power_moments hlam
    (⟨j, hj.trans (by omega)⟩ : Fin 6)
  simpa [mul_comm, ne_of_lt hj] using h

theorem lagrange_six_moment_five
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam) :
    ∑ i : Fin 6, sixNodeNodalWeight lam i * lam i ^ 5 = 1 := by
  simpa [mul_comm] using lagrange_six_power_moments hlam (5 : Fin 6)

theorem sixNode_nodalWeight_ne_zero
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam) (i : Fin 6) :
    sixNodeNodalWeight lam i ≠ 0 := by
  exact Lagrange.nodalWeight_ne_zero hlam.injOn (Finset.mem_univ i)

/-- A vector on six distinct nodes which annihilates degrees zero, one, and
two is the nodal-weight vector multiplied by a quadratic.  Its quadratic
leading coefficient is exactly the third moment of the vector. -/
theorem six_point_annihilator_quadratic
    {lam v : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (hmom : ∀ j : Fin 3,
      ∑ i : Fin 6, v i * lam i ^ (j : ℕ) = 0) :
    ∃ b c : ℝ, ∀ i : Fin 6,
      v i = sixNodeNodalWeight lam i *
        ((∑ j : Fin 6, v j * lam j ^ 3) * lam i ^ 2 + b * lam i + c) := by
  let nw : Fin 6 → ℝ := sixNodeNodalWeight lam
  let a : ℝ := ∑ i : Fin 6, v i * lam i ^ 3
  let L₆ : ℝ := ∑ i : Fin 6, nw i * lam i ^ 6
  let L₇ : ℝ := ∑ i : Fin 6, nw i * lam i ^ 7
  let b : ℝ := (∑ i : Fin 6, v i * lam i ^ 4) - a * L₆
  let c : ℝ := (∑ i : Fin 6, v i * lam i ^ 5) - a * L₇ - b * L₆
  let d : Fin 6 → ℝ := fun i ↦
    v i - nw i * (a * lam i ^ 2 + b * lam i + c)
  have hLzero (q : ℕ) (hq : q < 5) :
      ∑ i : Fin 6, nw i * lam i ^ q = 0 := by
    simpa [nw] using lagrange_six_moment_zero hlam hq
  have hLfive : ∑ i : Fin 6, nw i * lam i ^ 5 = 1 := by
    simpa [nw] using lagrange_six_moment_five hlam
  have hform (q : ℕ) :
      (∑ i : Fin 6, d i * lam i ^ q) =
        (∑ i : Fin 6, v i * lam i ^ q) -
          a * (∑ i : Fin 6, nw i * lam i ^ (q + 2)) -
          b * (∑ i : Fin 6, nw i * lam i ^ (q + 1)) -
          c * (∑ i : Fin 6, nw i * lam i ^ q) := by
    dsimp [d]
    calc
      (∑ i : Fin 6,
          (v i - nw i * (a * lam i ^ 2 + b * lam i + c)) * lam i ^ q) =
          ∑ i : Fin 6,
            (v i * lam i ^ q - a * (nw i * lam i ^ (q + 2)) -
              b * (nw i * lam i ^ (q + 1)) -
              c * (nw i * lam i ^ q)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = (∑ i : Fin 6, v i * lam i ^ q) -
          a * (∑ i : Fin 6, nw i * lam i ^ (q + 2)) -
          b * (∑ i : Fin 6, nw i * lam i ^ (q + 1)) -
          c * (∑ i : Fin 6, nw i * lam i ^ q) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum]
  have hdMom : ∀ q : Fin 6,
      ∑ i : Fin 6, d i * lam i ^ (q : ℕ) = 0 := by
    intro q
    fin_cases q
    · have hv : (∑ i : Fin 6, v i * lam i ^ 0) = 0 := by
        simpa using hmom 0
      rw [hform 0, hv, hLzero 2 (by omega), hLzero 1 (by omega),
        hLzero 0 (by omega)]
      ring
    · have hv : (∑ i : Fin 6, v i * lam i ^ 1) = 0 := by
        simpa using hmom 1
      rw [hform 1, hv, hLzero 3 (by omega), hLzero 2 (by omega),
        hLzero 1 (by omega)]
      ring
    · have hv : (∑ i : Fin 6, v i * lam i ^ 2) = 0 := by
        simpa using hmom 2
      rw [hform 2, hv, hLzero 4 (by omega), hLzero 3 (by omega),
        hLzero 2 (by omega)]
      ring
    · rw [hform 3, show (∑ i : Fin 6, v i * lam i ^ 3) = a by rfl,
        hLfive, hLzero 4 (by omega), hLzero 3 (by omega)]
      ring
    · rw [hform 4, hLfive, hLzero 4 (by omega)]
      dsimp [b, L₆]
      ring
    · rw [hform 5, hLfive]
      dsimp [c, b, L₇, L₆]
      ring
  have hd : d = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hlam
    exact hdMom
  refine ⟨b, c, ?_⟩
  intro i
  have hdi := congrFun hd i
  change v i - nw i * (a * lam i ^ 2 + b * lam i + c) = 0 at hdi
  rw [sub_eq_zero] at hdi
  simpa [a, nw] using hdi

/-- Six-node cubic recovery.  The annihilator quadratic is normalized to be
monic, and its scale is the cubic energy. -/
theorem sixNode_cubic_recovery_exists
    {lam w : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {a : Fin 3 → ℝ}
    (horth : ∀ j : Fin 3,
      ∑ i : Fin 6, w i * generalMonicEval 3 a (lam i) *
        lam i ^ (j : ℕ) = 0)
    (hH : generalMonicEnergy 3 lam w a ≠ 0) :
    ∃ k : Fin 2 → ℝ, ∀ i : Fin 6,
      w i * generalMonicEval 3 a (lam i) =
        generalMonicEnergy 3 lam w a * sixNodeNodalWeight lam i *
          generalMonicEval 2 k (lam i) := by
  let v : Fin 6 → ℝ := fun i ↦ w i * generalMonicEval 3 a (lam i)
  have hvmom : ∀ j : Fin 3,
      ∑ i : Fin 6, v i * lam i ^ (j : ℕ) = 0 := by
    intro j
    simpa [v] using horth j
  obtain ⟨b, c, hrecover⟩ := six_point_annihilator_quadratic hlam hvmom
  have hlower :
      ∑ i : Fin 6, v i * lowerPolynomialEval a (lam i) = 0 := by
    simpa [v] using generalMonic_orthogonal_lowerPolynomial horth a
  have hlead : (∑ i : Fin 6, v i * lam i ^ 3) =
      generalMonicEnergy 3 lam w a := by
    unfold generalMonicEnergy
    calc
      (∑ i : Fin 6, v i * lam i ^ 3) =
          (∑ i : Fin 6, v i * generalMonicEval 3 a (lam i)) -
            ∑ i : Fin 6, v i * lowerPolynomialEval a (lam i) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        unfold generalMonicEval
        ring
      _ = ∑ i : Fin 6, w i * generalMonicEval 3 a (lam i) ^ 2 := by
        rw [hlower, sub_zero]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [v]
        ring
  let H : ℝ := generalMonicEnergy 3 lam w a
  have hH0 : H ≠ 0 := by simpa [H] using hH
  let k : Fin 2 → ℝ := ![c / H, b / H]
  refine ⟨k, ?_⟩
  intro i
  change v i = H *
    sixNodeNodalWeight lam i * generalMonicEval 2 k (lam i)
  rw [hrecover i, hlead]
  have hk_eval : generalMonicEval 2 k (lam i) =
      lam i ^ 2 + c / H + (b / H) * lam i := by
    simp [k, generalMonicEval, lowerPolynomialEval, Fin.sum_univ_two]
    ring
  rw [hk_eval]
  have hb : H * (b / H) = b := by
    exact mul_div_cancel₀ b hH0
  have hc : H * (c / H) = c := by
    exact mul_div_cancel₀ c hH0
  calc
    sixNodeNodalWeight lam i *
        (H * lam i ^ 2 + b * lam i + c) =
        sixNodeNodalWeight lam i *
          (H * lam i ^ 2 + (H * (b / H)) * lam i + H * (c / H)) := by
      rw [hb, hc]
    _ = H * sixNodeNodalWeight lam i *
        (lam i ^ 2 + c / H + b / H * lam i) := by ring

/-- Solved weight form of the six-node recovery identity. -/
theorem sixNode_cubic_recovery_weight
    {lam w : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {a : Fin 3 → ℝ}
    (horth : ∀ j : Fin 3,
      ∑ i : Fin 6, w i * generalMonicEval 3 a (lam i) *
        lam i ^ (j : ℕ) = 0)
    (hH : generalMonicEnergy 3 lam w a ≠ 0)
    (heval : ∀ i, generalMonicEval 3 a (lam i) ≠ 0) :
    ∃ k : Fin 2 → ℝ, ∀ i : Fin 6,
      w i =
        generalMonicEnergy 3 lam w a * sixNodeNodalWeight lam i *
          generalMonicEval 2 k (lam i) /
            generalMonicEval 3 a (lam i) := by
  obtain ⟨k, hk⟩ := sixNode_cubic_recovery_exists hlam horth hH
  refine ⟨k, ?_⟩
  intro i
  apply (eq_div_iff (heval i)).2
  exact hk i

end

end ProofProject
