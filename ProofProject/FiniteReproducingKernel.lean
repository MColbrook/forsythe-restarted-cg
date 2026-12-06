module

public import ProofProject.FiveNodeExternalMomentNormalJet

@[expose] public section


/-!
# Finite reproducing kernels from the moment Gram solve

The external calculation only uses degree-two reproducing kernels. This
file defines them with the same inverse moment Gram matrix already used for
the canonical monic cubic. It then turns a three-moment characterization of
a cubic coefficient variation into an exact polynomial identity. Thus the
normalization-free Uvarov moment equations can be substituted into the
factor identity without an informal uniqueness step.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Coefficients of the degree-`< r` reproducing kernel at `h`. -/
def finiteReproducingKernelCoefficients
    (r : ℕ) (lam w : ι → ℝ) (h : ℝ) : Fin r → ℝ :=
  (finiteMomentGram r lam w)⁻¹.mulVec (fun j ↦ h ^ (j : ℕ))

/-- The inverse Gram definition satisfies its reproducing moment equations. -/
theorem finiteReproducingKernelCoefficients_moment
    (r : ℕ) (lam w : ι → ℝ) (h : ℝ)
    (hdet : (finiteMomentGram r lam w).det ≠ 0) (j : Fin r) :
    ∑ i, w i *
        lowerPolynomialEval
          (finiteReproducingKernelCoefficients r lam w h) (lam i) *
        lam i ^ (j : ℕ) = h ^ (j : ℕ) := by
  let G := finiteMomentGram r lam w
  let e : Fin r → ℝ := fun j ↦ h ^ (j : ℕ)
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.mpr hdet
  have hright : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hunit
  have hsolve : G.mulVec (G⁻¹.mulVec e) = e := by
    calc
      G.mulVec (G⁻¹.mulVec e) = (G * G⁻¹).mulVec e :=
        Matrix.mulVec_mulVec e G G⁻¹
      _ = e := by rw [hright, Matrix.one_mulVec]
  rw [← finiteMomentGram_mulVec r lam w]
  exact congrFun hsolve j

/-- Polynomial form of the cubic reproducing kernel. -/
def threeStepReproducingKernelPolynomial
    (lam w : ι → ℝ) (h : ℝ) : ℝ[X] :=
  let k := finiteReproducingKernelCoefficients 3 lam w h
  C (k 2) * X ^ 2 + C (k 1) * X + C (k 0)

@[simp]
theorem threeStepReproducingKernelPolynomial_eval
    (lam w : ι → ℝ) (h t : ℝ) :
    (threeStepReproducingKernelPolynomial lam w h).eval t =
      lowerPolynomialEval
        (finiteReproducingKernelCoefficients 3 lam w h) t := by
  simp [threeStepReproducingKernelPolynomial, lowerPolynomialEval,
    Fin.sum_univ_three]
  ring

theorem threeStepReproducingKernelPolynomial_natDegree_le_two
    (lam w : ι → ℝ) (h : ℝ) :
    (threeStepReproducingKernelPolynomial lam w h).natDegree ≤ 2 := by
  exact Polynomial.natDegree_quadratic_le

/-- Reproducing property in polynomial notation. -/
theorem threeStepReproducingKernelPolynomial_moment
    (lam w : ι → ℝ) (h : ℝ)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0) (j : Fin 3) :
    ∑ i, w i * (threeStepReproducingKernelPolynomial lam w h).eval (lam i) *
        lam i ^ (j : ℕ) = h ^ (j : ℕ) := by
  simpa using finiteReproducingKernelCoefficients_moment
    3 lam w h hdet j

/-- Nonsingularity makes the three moment equations determine a displayed
quadratic cubic-coefficient variation. -/
theorem threeStepWeightPolynomialVariation_eq_smul_reproducingKernel
    (lam w z : ι → ℝ) (h scalar : ℝ)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hmoment : ∀ j : Fin 3,
      ∑ i, w i *
          (threeStepWeightPolynomialVariation lam w z).eval (lam i) *
          lam i ^ (j : ℕ) = scalar * h ^ (j : ℕ)) :
    threeStepWeightPolynomialVariation lam w z =
      C scalar * threeStepReproducingKernelPolynomial lam w h := by
  let R := threeStepWeightPolynomialVariation lam w z
  let a : Fin 3 → ℝ := fun j ↦ R.coeff (j : ℕ)
  let k := finiteReproducingKernelCoefficients 3 lam w h
  let G := finiteMomentGram 3 lam w
  have hReval (t : ℝ) : lowerPolynomialEval a t = R.eval t := by
    simp [a, R, threeStepWeightPolynomialVariation, lowerPolynomialEval,
      Fin.sum_univ_three, Polynomial.coeff_X]
    ring
  have hGa : G.mulVec a = fun j : Fin 3 ↦ scalar * h ^ (j : ℕ) := by
    funext j
    rw [show G.mulVec a j =
        ∑ i, w i * lowerPolynomialEval a (lam i) * lam i ^ (j : ℕ) by
      exact finiteMomentGram_mulVec 3 lam w a j]
    simpa only [hReval] using hmoment j
  have hGk : G.mulVec k = fun j : Fin 3 ↦ h ^ (j : ℕ) := by
    funext j
    rw [show G.mulVec k j =
        ∑ i, w i * lowerPolynomialEval k (lam i) * lam i ^ (j : ℕ) by
      exact finiteMomentGram_mulVec 3 lam w k j]
    exact finiteReproducingKernelCoefficients_moment 3 lam w h hdet j
  have hGscaled : G.mulVec (fun j ↦ scalar * k j) =
      fun j : Fin 3 ↦ scalar * h ^ (j : ℕ) := by
    funext j
    change (∑ m, G j m * (scalar * k m)) = scalar * h ^ (j : ℕ)
    calc
      (∑ m, G j m * (scalar * k m)) =
          scalar * ∑ m, G j m * k m := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        ring
      _ = scalar * h ^ (j : ℕ) := by
        rw [show (∑ m, G j m * k m) = h ^ (j : ℕ) by
          exact congrFun hGk j]
  have hak : a = fun j ↦ scalar * k j :=
    Matrix.mulVec_injective_of_det_ne_zero hdet (hGa.trans hGscaled.symm)
  have h0 := congrFun hak (0 : Fin 3)
  have h1 := congrFun hak (1 : Fin 3)
  have h2 := congrFun hak (2 : Fin 3)
  simp only [a, R, k, threeStepWeightPolynomialVariation,
    threeStepReproducingKernelPolynomial] at h0 h1 h2 ⊢
  simp at h0 h1 h2
  rw [h0, h1, h2]
  simp
  ring

end

end ProofProject
