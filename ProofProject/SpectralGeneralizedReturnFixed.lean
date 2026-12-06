module

public import ProofProject.SpectralHopfBaseFactorization
public import ProofProject.RestartFourFullReturnFixedSpace
public import ProofProject.LinearFlowExponential

@[expose] public section


/-!
# Generalized real modes of a full-period return

The only repeated factor characteristic polynomial is the
real factor at `1`. This module isolates a small algebraic observation:
an operator commuting with the state linearization cannot fix a nonzero
generalized eigenvector when its multiplier on eigenvectors is not
one. Thus no explicit Jordan-form or matrix-exponential calculation is
needed.
-/

namespace ProofProject

noncomputable section

open Polynomial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

/-- An endomorphism commuting with `A` commutes with every polynomial in
`A`. -/
theorem commute_aeval_of_commute
    (R A : Module.End ℝ E) (hRA : Commute R A) (P : ℝ[X]) :
    Commute R (aeval A P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
      rw [map_add]
      exact hP.add_right hQ
  | monomial n a =>
      rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
      exact (hRA.pow_right n).smul_right a

/-- Polynomial kernels are invariant under every commuting endomorphism. -/
theorem aeval_apply_eq_zero_preserved_of_commute
    (R A : Module.End ℝ E) (hRA : Commute R A)
    (P : ℝ[X]) (x : E) (hx : aeval A P x = 0) :
    aeval A P (R x) = 0 := by
  have hcomm := commute_aeval_of_commute R A hRA P
  have happ := congrArg (fun L : Module.End ℝ E ↦ L x) hcomm.eq
  change R (aeval A P x) = aeval A P (R x) at happ
  rw [hx, map_zero] at happ
  exact happ.symm

/-- A fixed generalized eigenvector is zero whenever the eigenvectors carry a multiplier different from one. -/
theorem eq_zero_of_commuting_fixed_generalized_eigenvector
    (R A : Module.End ℝ E) (hRA : Commute R A)
    (c rho : ℝ) (hrho : rho ≠ 1)
    (haction : ∀ y : E, A y = c • y → R y = rho • y)
    (m : ℕ) (x : E)
    (hgeneralized : ((A - c • (1 : Module.End ℝ E)) ^ m) x = 0)
    (hfixed : R x = x) :
    x = 0 := by
  induction m generalizing x with
  | zero =>
      simpa using hgeneralized
  | succ m ih =>
      let N : Module.End ℝ E := A - c • (1 : Module.End ℝ E)
      have hRN : Commute R N :=
        hRA.sub_right ((Commute.one_right R).smul_right c)
      have hgeneralizedN : (N ^ m) (N x) = 0 := by
        simpa only [N, pow_succ, Module.End.mul_apply] using hgeneralized
      have hfixedN : R (N x) = N x := by
        have happ := congrArg (fun L : Module.End ℝ E ↦ L x) hRN.eq
        change R (N x) = N (R x) at happ
        simpa only [hfixed] using happ
      have hNx : N x = 0 := ih (N x) hgeneralizedN hfixedN
      have hAx : A x = c • x := by
        have hzero : A x - c • x = 0 := by
          simpa [N] using hNx
        exact sub_eq_zero.mp hzero
      have hmultiplier := haction x hAx
      have hscaled : (rho - 1) • x = 0 := by
        calc
          (rho - 1) • x = rho • x - x := by module
          _ = R x - x := by rw [hmultiplier]
          _ = 0 := sub_eq_zero.mpr hfixed
      exact (smul_eq_zero.mp hscaled).resolve_left (sub_ne_zero.mpr hrho)

/-- The nonlinear Picard return commutes with its state linearization. -/
theorem fullStepReturnLinearization_commute_stateDerivative
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (T : ℝ) :
    Commute
      (fullStepReturnLinearization G hG hzero T)
      (fderiv ℝ (fun x : E ↦ G (0, x)) 0) := by
  rw [fullStepReturnLinearization_eq_linearFlowExponential]
  unfold linearFlowExponential
  exact ((Commute.refl
    (fderiv ℝ (fun x : E ↦ G (0, x)) 0)).smul_left T).exp_left

/-- No generalized real eigendirection with nonunit exponential multiplier
can lie in the fixed space of the full-period return. -/
theorem eq_zero_of_fullStepReturn_fixed_of_linearFactor_pow
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (T c : ℝ)
    (A : Module.End ℝ E)
    (hA : fderiv ℝ (fun x : E ↦ G (0, x)) 0 =
      (Module.End.toContinuousLinearMap E) A)
    (m : ℕ) (x : E)
    (hgeneralized : aeval A ((X - C c) ^ m) x = 0)
    (hfixed : fullStepReturnLinearization G hG hzero T x = x)
    (hmultiplier : Real.exp (T * c) ≠ 1) :
    x = 0 := by
  let Rclm : E →L[ℝ] E := fullStepReturnLinearization G hG hzero T
  let R : Module.End ℝ E := Rclm.toLinearMap
  have hcommCLM : Commute Rclm
      (fderiv ℝ (fun x : E ↦ G (0, x)) 0) :=
    fullStepReturnLinearization_commute_stateDerivative G hG hzero T
  have hcomm : Commute R A := by
    have hcomm' : Commute Rclm ((Module.End.toContinuousLinearMap E) A) := by
      simpa only [hA] using hcommCLM
    apply LinearMap.ext
    intro y
    have happ := congrArg (fun L : E →L[ℝ] E ↦ L y) hcomm'.eq
    exact happ
  have hpower : ((A - c • (1 : Module.End ℝ E)) ^ m) x = 0 := by
    simpa only [map_pow, map_sub, Polynomial.aeval_X,
      Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] using hgeneralized
  have haction : ∀ y : E, A y = c • y →
      R y = Real.exp (T * c) • y := by
    intro y hy
    change fullStepReturnLinearization G hG hzero T y = _
    apply fullStepReturnLinearization_eigenvector G hG hzero T c y
    rw [hA]
    exact hy
  exact eq_zero_of_commuting_fixed_generalized_eigenvector
    R A hcomm c (Real.exp (T * c)) hmultiplier haction m x hpower hfixed

end

end ProofProject
