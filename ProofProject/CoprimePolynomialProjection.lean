module

public import ProofProject.CoprimeAevalDecomposition
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section


/-!
# Polynomial projections from coprime annihilating factors

For coprime polynomials `P,Q`, a Bezout identity gives canonical (up to the
chosen coefficients) polynomial operators projecting an endomorphism killed
by `P*Q` onto the two polynomial kernels.  The construction remains useful
without selecting eigenbases and automatically yields continuous linear maps
in finite dimension.
-/

namespace ProofProject

noncomputable section

open Polynomial

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- First coefficient in a chosen Bezout identity `U*P + V*Q = 1`. -/
def coprimeBezoutFirst {P Q : Polynomial ℝ} (h : IsCoprime P Q) :
    Polynomial ℝ :=
  Classical.choose h

/-- Second coefficient in a chosen Bezout identity `U*P + V*Q = 1`. -/
def coprimeBezoutSecond {P Q : Polynomial ℝ} (h : IsCoprime P Q) :
    Polynomial ℝ :=
  Classical.choose (Classical.choose_spec h)

theorem coprimeBezout_identity {P Q : Polynomial ℝ}
    (h : IsCoprime P Q) :
    coprimeBezoutFirst h * P + coprimeBezoutSecond h * Q = 1 :=
  Classical.choose_spec (Classical.choose_spec h)

/-- Polynomial selecting the `P`-kernel component. -/
def coprimeKernelProjectionPolynomial {P Q : Polynomial ℝ}
    (h : IsCoprime P Q) : Polynomial ℝ :=
  coprimeBezoutSecond h * Q

/-- Polynomial selecting the complementary `Q`-kernel component. -/
def coprimeComplementProjectionPolynomial {P Q : Polynomial ℝ}
    (h : IsCoprime P Q) : Polynomial ℝ :=
  coprimeBezoutFirst h * P

theorem coprimeProjectionPolynomials_add {P Q : Polynomial ℝ}
    (h : IsCoprime P Q) :
    coprimeKernelProjectionPolynomial h +
        coprimeComplementProjectionPolynomial h = 1 := by
  rw [add_comm]
  exact coprimeBezout_identity h

/-- The endomorphism selecting the `P`-primary component. -/
def coprimeKernelProjectionEnd
    (A : Module.End ℝ E) {P Q : Polynomial ℝ} (h : IsCoprime P Q) :
    Module.End ℝ E :=
  aeval A (coprimeKernelProjectionPolynomial h)

/-- The endomorphism selecting the complementary `Q`-primary component. -/
def coprimeComplementProjectionEnd
    (A : Module.End ℝ E) {P Q : Polynomial ℝ} (h : IsCoprime P Q) :
    Module.End ℝ E :=
  aeval A (coprimeComplementProjectionPolynomial h)

theorem coprimeProjectionEnds_add
    (A : Module.End ℝ E) {P Q : Polynomial ℝ} (h : IsCoprime P Q) :
    coprimeKernelProjectionEnd A h +
        coprimeComplementProjectionEnd A h = 1 := by
  unfold coprimeKernelProjectionEnd coprimeComplementProjectionEnd
  rw [← map_add, coprimeProjectionPolynomials_add]
  exact map_one _

theorem coprimeKernelProjectionEnd_mem_kernel
    (A : Module.End ℝ E) {P Q : Polynomial ℝ} (h : IsCoprime P Q)
    {x : E} (hkill : aeval A (P * Q) x = 0) :
    aeval A P (coprimeKernelProjectionEnd A h x) = 0 := by
  unfold coprimeKernelProjectionEnd coprimeKernelProjectionPolynomial
  calc
    aeval A P (aeval A (coprimeBezoutSecond h * Q) x) =
        aeval A (P * (coprimeBezoutSecond h * Q)) x := by simp
    _ = aeval A (coprimeBezoutSecond h * (P * Q)) x := by ring
    _ = 0 := by
      rw [map_mul]
      change aeval A (coprimeBezoutSecond h) (aeval A (P * Q) x) = 0
      rw [hkill, map_zero]

theorem coprimeComplementProjectionEnd_mem_kernel
    (A : Module.End ℝ E) {P Q : Polynomial ℝ} (h : IsCoprime P Q)
    {x : E} (hkill : aeval A (P * Q) x = 0) :
    aeval A Q (coprimeComplementProjectionEnd A h x) = 0 := by
  unfold coprimeComplementProjectionEnd coprimeComplementProjectionPolynomial
  calc
    aeval A Q (aeval A (coprimeBezoutFirst h * P) x) =
        aeval A (Q * (coprimeBezoutFirst h * P)) x := by simp
    _ = aeval A (coprimeBezoutFirst h * (P * Q)) x := by ring
    _ = 0 := by
      rw [map_mul]
      change aeval A (coprimeBezoutFirst h) (aeval A (P * Q) x) = 0
      rw [hkill, map_zero]

theorem coprimeKernelProjectionEnd_apply_of_mem_kernel
    (A : Module.End ℝ E) {P Q : Polynomial ℝ} (h : IsCoprime P Q)
    {x : E} (hx : aeval A P x = 0) :
    coprimeKernelProjectionEnd A h x = x := by
  have happ := DFunLike.congr_fun (coprimeProjectionEnds_add A h) x
  have hcomp : coprimeComplementProjectionEnd A h x = 0 := by
    unfold coprimeComplementProjectionEnd coprimeComplementProjectionPolynomial
    rw [map_mul]
    change aeval A (coprimeBezoutFirst h) (aeval A P x) = 0
    rw [hx, map_zero]
  simpa [hcomp] using happ

theorem coprimeKernelProjectionEnd_apply_eq_zero_of_complement_kills
    (A : Module.End ℝ E) {P Q : Polynomial ℝ} (h : IsCoprime P Q)
    {x : E} (hx : aeval A Q x = 0) :
    coprimeKernelProjectionEnd A h x = 0 := by
  unfold coprimeKernelProjectionEnd coprimeKernelProjectionPolynomial
  rw [map_mul]
  change aeval A (coprimeBezoutSecond h) (aeval A Q x) = 0
  rw [hx, map_zero]

theorem coprimeKernelProjectionEnd_commute
    (A : Module.End ℝ E) {P Q : Polynomial ℝ} (h : IsCoprime P Q) :
    Commute A (coprimeKernelProjectionEnd A h) := by
  show A * coprimeKernelProjectionEnd A h =
    coprimeKernelProjectionEnd A h * A
  unfold coprimeKernelProjectionEnd
  calc
    A * aeval A (coprimeKernelProjectionPolynomial h) =
        aeval A X * aeval A (coprimeKernelProjectionPolynomial h) := by simp
    _ = aeval A (X * coprimeKernelProjectionPolynomial h) := by
      rw [map_mul]
    _ = aeval A (coprimeKernelProjectionPolynomial h * X) := by
      rw [mul_comm]
    _ = aeval A (coprimeKernelProjectionPolynomial h) * aeval A X := by
      rw [map_mul]
    _ = aeval A (coprimeKernelProjectionPolynomial h) * A := by simp

section Continuous

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- Continuous-linear form of the polynomial primary projection. -/
def coprimeKernelProjectionCLM
    (A : Module.End ℝ F) {P Q : Polynomial ℝ} (h : IsCoprime P Q) :
    F →L[ℝ] F :=
  LinearMap.toContinuousLinearMap (coprimeKernelProjectionEnd A h)

/-- Continuous-linear form of the complementary primary projection. -/
def coprimeComplementProjectionCLM
    (A : Module.End ℝ F) {P Q : Polynomial ℝ} (h : IsCoprime P Q) :
    F →L[ℝ] F :=
  LinearMap.toContinuousLinearMap (coprimeComplementProjectionEnd A h)

theorem coprimeProjectionCLMs_add
    (A : Module.End ℝ F) {P Q : Polynomial ℝ} (h : IsCoprime P Q) :
    coprimeKernelProjectionCLM A h +
        coprimeComplementProjectionCLM A h = 1 := by
  ext x
  exact DFunLike.congr_fun (coprimeProjectionEnds_add A h) x

end Continuous

end

end ProofProject
