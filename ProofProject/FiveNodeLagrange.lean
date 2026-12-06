module

public import ProofProject.ThreeStepDynamics
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section


/-!
# Lagrange algebra on five nodes

These are the fixed-face identities needed for the shortened restart-three
five-node argument.  They are stated on `Fin 5`, after spectral compression
and ordering of the limiting completion face.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

/-- The leading-coefficient form of Lagrange interpolation on five nodes. -/
theorem lagrange_five_coeff_four
    {lam : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {f : Polynomial ℝ} (hfdeg : f.degree < (5 : WithBot ℕ)) :
    ∑ i : Fin 5, f.eval (lam i) *
      Lagrange.nodalWeight Finset.univ lam i = f.coeff 4 := by
  have hinterp := Lagrange.eq_interpolate
    (s := (Finset.univ : Finset (Fin 5))) (v := lam)
    hlam.injOn (by simpa using hfdeg)
  have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff 4) hinterp
  rw [Lagrange.interpolate_apply] at hcoeff
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul] at hcoeff
  rw [hcoeff]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  symm
  have hdeg : (Lagrange.basis Finset.univ lam i).natDegree = 4 := by
    simpa using Lagrange.natDegree_basis hlam.injOn hi
  calc
    (Lagrange.basis Finset.univ lam i).coeff 4 =
        (Lagrange.basis Finset.univ lam i).leadingCoeff := by
      rw [Polynomial.leadingCoeff, hdeg]
    _ = (∏ j ∈ (Finset.univ : Finset (Fin 5)).erase i,
          (lam i - lam j))⁻¹ :=
      Lagrange.leadingCoeff_basis hlam.injOn hi
    _ = Lagrange.nodalWeight Finset.univ lam i := by
      simp [Lagrange.nodalWeight, Finset.prod_inv_distrib]

theorem lagrange_five_power_moments
    {lam : Fin 5 → ℝ} (hlam : Function.Injective lam) (j : Fin 5) :
    ∑ i : Fin 5, lam i ^ (j : ℕ) *
        Lagrange.nodalWeight Finset.univ lam i =
      if (j : ℕ) = 4 then 1 else 0 := by
  have hdeg : ((Polynomial.X : Polynomial ℝ) ^ (j : ℕ)).degree <
      (5 : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow]
    exact_mod_cast j.isLt
  have h := lagrange_five_coeff_four hlam hdeg
  simpa [Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.coeff_X_pow, eq_comm] using h

theorem lagrange_five_moment_zero
    {lam : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {j : ℕ} (hj : j < 4) :
    ∑ i : Fin 5, lam i ^ j *
      Lagrange.nodalWeight Finset.univ lam i = 0 := by
  let jf : Fin 5 := ⟨j, hj.trans (by omega)⟩
  have h := lagrange_five_power_moments hlam jf
  simpa [jf, ne_of_lt hj] using h

theorem lagrange_five_moment_four
    {lam : Fin 5 → ℝ} (hlam : Function.Injective lam) :
    ∑ i : Fin 5, lam i ^ 4 *
      Lagrange.nodalWeight Finset.univ lam i = 1 := by
  simpa using lagrange_five_power_moments hlam (4 : Fin 5)

/-- A vector on five distinct nodes annihilating all quadratics is a nodal
weight times an affine function.  The slope is exposed as its third moment,
which is exactly the cubic energy in the application. -/
theorem five_point_annihilator_affine
    {lam v : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hmom : ∀ j : Fin 3,
      ∑ i : Fin 5, v i * lam i ^ (j : ℕ) = 0) :
    ∃ b : ℝ, ∀ i : Fin 5,
      v i = Lagrange.nodalWeight Finset.univ lam i *
        ((∑ j : Fin 5, v j * lam j ^ 3) * lam i + b) := by
  let c : Fin 5 → ℝ := fun i ↦ Lagrange.nodalWeight Finset.univ lam i
  let a : ℝ := ∑ i : Fin 5, v i * lam i ^ 3
  let L₅ : ℝ := ∑ i : Fin 5, c i * lam i ^ 5
  let b : ℝ := (∑ i : Fin 5, v i * lam i ^ 4) - a * L₅
  let d : Fin 5 → ℝ := fun i ↦ v i - c i * (a * lam i + b)
  have hLzero (q : ℕ) (hq : q < 4) :
      ∑ i : Fin 5, c i * lam i ^ q = 0 := by
    simpa [c, mul_comm] using lagrange_five_moment_zero hlam hq
  have hLfour : ∑ i : Fin 5, c i * lam i ^ 4 = 1 := by
    simpa [c, mul_comm] using lagrange_five_moment_four hlam
  have hform (q : ℕ) :
      (∑ i : Fin 5, d i * lam i ^ q) =
        (∑ i : Fin 5, v i * lam i ^ q) -
          a * (∑ i : Fin 5, c i * lam i ^ (q + 1)) -
          b * (∑ i : Fin 5, c i * lam i ^ q) := by
    dsimp [d]
    calc
      (∑ i : Fin 5, (v i - c i * (a * lam i + b)) * lam i ^ q) =
          ∑ i : Fin 5,
            (v i * lam i ^ q - a * (c i * lam i ^ (q + 1)) -
              b * (c i * lam i ^ q)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = (∑ i : Fin 5, v i * lam i ^ q) -
          a * (∑ i : Fin 5, c i * lam i ^ (q + 1)) -
          b * (∑ i : Fin 5, c i * lam i ^ q) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          Finset.mul_sum, Finset.mul_sum]
  have hdMom : ∀ q : Fin 5,
      ∑ i : Fin 5, d i * lam i ^ (q : ℕ) = 0 := by
    intro q
    fin_cases q
    · have hv : (∑ i : Fin 5, v i * lam i ^ 0) = 0 := by
        simpa using hmom 0
      rw [hform 0, hv, hLzero 1 (by omega), hLzero 0 (by omega)]
      ring
    · have hv : (∑ i : Fin 5, v i * lam i ^ 1) = 0 := by
        simpa using hmom 1
      rw [hform 1, hv, hLzero 2 (by omega), hLzero 1 (by omega)]
      ring
    · have hv : (∑ i : Fin 5, v i * lam i ^ 2) = 0 := by
        simpa using hmom 2
      rw [hform 2, hv, hLzero 3 (by omega), hLzero 2 (by omega)]
      ring
    · rw [hform 3, show (∑ i : Fin 5, v i * lam i ^ 3) = a by rfl,
        hLfour, hLzero 3 (by omega)]
      ring
    · rw [hform 4, hLfour]
      dsimp [b, L₅]
      ring
  have hd : d = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hlam
    exact hdMom
  refine ⟨b, ?_⟩
  intro i
  have hdi := congrFun hd i
  change v i - c i * (a * lam i + b) = 0 at hdi
  rw [sub_eq_zero] at hdi
  simpa [a, c] using hdi

end

end ProofProject
