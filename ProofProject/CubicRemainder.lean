module

public import ProofProject.QuadraticRemainder
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section


/-!
# Cubic remainders for `C^3` maps

This file lifts the local quadratic-remainder estimate by one derivative.  We
apply `ContDiffAt.quadratic_remainder_isBigO` to the first derivative, use
symmetry of the Hessian to differentiate its diagonal quadratic form, and then
apply the segment mean-value inequality once more.
-/

namespace ProofProject

open Asymptotics Filter Set
open scoped Topology

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → F} {a : E}

private theorem hasFDerivAt_half_symmetric_diagonal
    (B : E →L[ℝ] E →L[ℝ] F) (hB : ∀ u v, B u v = B v u) (a y : E) :
    HasFDerivAt (fun z : E ↦ (2 : ℝ)⁻¹ • B (z - a) (z - a)) (B (y - a)) y := by
  have hshift : HasFDerivAt (fun z : E ↦ z - a) (ContinuousLinearMap.id ℝ E) y := by
    fun_prop
  have hc : HasFDerivAt (fun z : E ↦ B (z - a)) B y := by
    have hcomp := B.hasFDerivAt.comp y hshift
    rw [ContinuousLinearMap.comp_id] at hcomp
    change HasFDerivAt (B ∘ fun z : E ↦ z - a) B y
    exact hcomp
  have hdiag := (hc.clm_apply hshift).const_smul (2 : ℝ)⁻¹
  convert hdiag using 1
  ext v
  change B (y - a) v = (2 : ℝ)⁻¹ • (B (y - a) v + B v (y - a))
  rw [hB v (y - a)]
  module

/-- Hessian form of the second-order Taylor estimate: the remainder after the
constant, linear, and half-diagonal quadratic terms is `O(‖y-a‖³)`.

The theorem holds for arbitrary real normed spaces; finite dimensionality and
completeness are not needed. -/
theorem ContDiffAt.cubic_remainder_fderiv_isBigO
    (hf : ContDiffAt ℝ 3 f a) :
    (fun y ↦ f y - f a - fderiv ℝ f a (y - a) -
      (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ f) a (y - a) (y - a)) =O[𝓝 a]
      (fun y ↦ ‖y - a‖ ^ 3) := by
  let D : E →L[ℝ] F := fderiv ℝ f a
  let B : E →L[ℝ] E →L[ℝ] F := fderiv ℝ (fderiv ℝ f) a
  let q : E → F := fun y ↦ f y - f a - D (y - a) -
    (2 : ℝ)⁻¹ • B (y - a) (y - a)
  let q' : E → E →L[ℝ] F := fun y ↦ fderiv ℝ f y - D - B (y - a)
  have hBsymm : ∀ u v, B u v = B v u := by
    intro u v
    exact (hf.isSymmSndFDerivAt (by norm_num)) u v
  have hdfC2 : ContDiffAt ℝ 2 (fderiv ℝ f) a :=
    hf.fderiv_right (m := 2) (by norm_num)
  have hq'BigO : q' =O[𝓝 a] (fun y ↦ ‖y - a‖ ^ 2) := by
    simpa only [q', D, B] using
      (ContDiffAt.quadratic_remainder_isBigO hdfC2)
  obtain ⟨C, hC, hq'Bound⟩ := isBigO_iff'.mp hq'BigO
  have hdiff : ∀ᶠ y in 𝓝 a, DifferentiableAt ℝ f y :=
    (hf.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hlocal : ∀ᶠ y in 𝓝 a,
      HasFDerivAt q (q' y) y ∧ ‖q' y‖ ≤ C * ‖y - a‖ ^ 2 := by
    filter_upwards [hdiff, hq'Bound] with y hy hqy
    have hshift : HasFDerivAt (fun z : E ↦ z - a) (ContinuousLinearMap.id ℝ E) y := by
      fun_prop
    have hlinear : HasFDerivAt (fun z : E ↦ D (z - a)) D y := by
      have hcomp := D.hasFDerivAt.comp y hshift
      rw [ContinuousLinearMap.comp_id] at hcomp
      change HasFDerivAt (D ∘ fun z : E ↦ z - a) D y
      exact hcomp
    have hquadratic : HasFDerivAt
        (fun z : E ↦ (2 : ℝ)⁻¹ • B (z - a) (z - a)) (B (y - a)) y :=
      hasFDerivAt_half_symmetric_diagonal B hBsymm a y
    have hq : HasFDerivAt q (q' y) y := by
      have hraw := (hy.hasFDerivAt.sub_const (f a)).sub hlinear |>.sub hquadratic
      change HasFDerivAt
        (((fun z : E ↦ f z - f a) - fun z ↦ D (z - a)) -
          fun z ↦ (2 : ℝ)⁻¹ • B (z - a) (z - a))
        (fderiv ℝ f y - D - B (y - a)) y
      exact hraw
    exact ⟨hq, by simpa only [Real.norm_eq_abs, abs_pow, abs_norm] using hqy⟩
  have hsegment : ∀ᶠ y in 𝓝 a, ∀ z ∈ segment ℝ a y,
      HasFDerivAt q (q' z) z ∧ ‖q' z‖ ≤ C * ‖z - a‖ ^ 2 := by
    have hlocalWithin : ∀ᶠ y in 𝓝[univ] a,
        HasFDerivAt q (q' y) y ∧ ‖q' y‖ ≤ C * ‖y - a‖ ^ 2 := by
      simpa only [nhdsWithin_univ] using hlocal
    simpa only [nhdsWithin_univ] using
      (convex_univ.eventually_nhdsWithin_segment (mem_univ a) hlocalWithin)
  apply IsBigO.of_bound C
  filter_upwards [hsegment] with y hy
  have hbound : ∀ z ∈ segment ℝ a y, ‖q' z‖ ≤ C * ‖y - a‖ ^ 2 := by
    intro z hz
    exact (hy z hz).2.trans <| mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_of_mem_segment hz) 2) hC.le
  have hmvt := (convex_segment a y).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (s := segment ℝ a y) (f := q) (f' := q') (x := a) (y := y)
    (C := C * ‖y - a‖ ^ 2)
    (fun z hz ↦ (hy z hz).1.hasFDerivWithinAt) hbound
    (left_mem_segment ℝ a y) (right_mem_segment ℝ a y)
  have hqa : q a = 0 := by simp [q]
  rw [hqa, sub_zero] at hmvt
  change ‖q y‖ ≤ C * ‖(‖y - a‖ ^ 3 : ℝ)‖
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  simpa only [pow_succ, mul_assoc] using hmvt

/-- Canonical iterated-Fréchet-derivative form of the cubic remainder estimate. -/
theorem ContDiffAt.cubic_remainder_isBigO
    (hf : ContDiffAt ℝ 3 f a) :
    (fun y ↦ f y - f a - fderiv ℝ f a (y - a) -
      (2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2 f a (fun _ ↦ y - a)) =O[𝓝 a]
      (fun y ↦ ‖y - a‖ ^ 3) := by
  simpa only [iteratedFDeriv_two_apply] using
    (ContDiffAt.cubic_remainder_fderiv_isBigO hf)

/-- Explicit local form of `ContDiffAt.cubic_remainder_isBigO`. -/
theorem ContDiffAt.exists_cubic_remainder_bound
    (hf : ContDiffAt ℝ 3 f a) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ y,
      ‖y - a‖ < r →
        ‖f y - f a - fderiv ℝ f a (y - a) -
          (2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2 f a (fun _ ↦ y - a)‖ ≤
            C * ‖y - a‖ ^ 3 := by
  obtain ⟨C, hC, hbound⟩ := isBigO_iff'.mp
    (ContDiffAt.cubic_remainder_isBigO hf)
  have hbound' : ∀ᶠ y in 𝓝 a,
      ‖f y - f a - fderiv ℝ f a (y - a) -
        (2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2 f a (fun _ ↦ y - a)‖ ≤
          C * ‖y - a‖ ^ 3 := by
    filter_upwards [hbound] with y hy
    simpa only [Real.norm_eq_abs, abs_pow, abs_norm] using hy
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hbound'
  refine ⟨C, r, hC, hr, fun y hy ↦ hball y ?_⟩
  exact Metric.mem_ball.mpr (by simpa only [dist_eq_norm] using hy)

end ProofProject
