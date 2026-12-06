module

public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section


/-!
# Quadratic remainders for `C^2` maps

This module gives the local Taylor estimate needed by the restart-three
argument. The proof uses only first-order mean value bounds: `C^2` regularity
makes the first derivative locally Lipschitz at the base point, and the segment
mean value inequality supplies the extra factor of the displacement.
-/

namespace ProofProject

open Asymptotics Filter Set
open scoped Topology

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → F} {a : E}

/-- The first-order Taylor remainder of a `C^2` map is locally `O(‖y-a‖²)`.

This formulation is convenient for subsequent asymptotic arguments.  See
`ContDiffAt.exists_quadratic_remainder_bound` for an explicit ball and
constant. -/
theorem ContDiffAt.quadratic_remainder_isBigO
    (hf : ContDiffAt ℝ 2 f a) :
    (fun y ↦ f y - f a - fderiv ℝ f a (y - a)) =O[𝓝 a]
      (fun y ↦ ‖y - a‖ ^ 2) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) a :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  obtain ⟨C, hC, hderivBound⟩ := isBigO_iff'.mp hdf.isBigO_sub
  have hdiff : ∀ᶠ y in 𝓝 a, DifferentiableAt ℝ f y :=
    (hf.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hlocal : ∀ᶠ y in 𝓝 a,
      DifferentiableAt ℝ f y ∧
        ‖fderiv ℝ f y - fderiv ℝ f a‖ ≤ C * ‖y - a‖ := by
    filter_upwards [hdiff, hderivBound] with y hy hdy
    exact ⟨hy, by simpa using hdy⟩
  have hsegment : ∀ᶠ y in 𝓝 a, ∀ z ∈ segment ℝ a y,
      DifferentiableAt ℝ f z ∧
        ‖fderiv ℝ f z - fderiv ℝ f a‖ ≤ C * ‖z - a‖ := by
    have hlocalWithin : ∀ᶠ y in 𝓝[univ] a,
        DifferentiableAt ℝ f y ∧
          ‖fderiv ℝ f y - fderiv ℝ f a‖ ≤ C * ‖y - a‖ := by
      simpa only [nhdsWithin_univ] using hlocal
    simpa only [nhdsWithin_univ] using
      (convex_univ.eventually_nhdsWithin_segment (mem_univ a) hlocalWithin)
  apply IsBigO.of_bound C
  filter_upwards [hsegment] with y hy
  have hbound : ∀ z ∈ segment ℝ a y,
      ‖fderiv ℝ f z - fderiv ℝ f a‖ ≤ C * ‖y - a‖ := by
    intro z hz
    exact (hy z hz).2.trans <|
      mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) hC.le
  have hmvt := (convex_segment a y).norm_image_sub_le_of_norm_fderiv_le'
    (s := segment ℝ a y) (f := f) (x := a) (y := y)
    (C := C * ‖y - a‖) (φ := fderiv ℝ f a)
    (fun z hz ↦ (hy z hz).1) hbound
    (left_mem_segment ℝ a y) (right_mem_segment ℝ a y)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖y - a‖)]
  simpa only [pow_two, mul_assoc] using hmvt

/-- Explicit local form of `ContDiffAt.quadratic_remainder_isBigO`.

Both the constant and radius are strictly positive, and the bound holds on the
open norm ball centered at the base point. -/
theorem ContDiffAt.exists_quadratic_remainder_bound
    (hf : ContDiffAt ℝ 2 f a) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ y,
      ‖y - a‖ < r →
        ‖f y - f a - fderiv ℝ f a (y - a)‖ ≤ C * ‖y - a‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := isBigO_iff'.mp
    (ContDiffAt.quadratic_remainder_isBigO hf)
  have hbound' : ∀ᶠ y in 𝓝 a,
      ‖f y - f a - fderiv ℝ f a (y - a)‖ ≤ C * ‖y - a‖ ^ 2 := by
    filter_upwards [hbound] with y hy
    simpa only [Real.norm_eq_abs, abs_pow, abs_norm] using hy
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hbound'
  refine ⟨C, r, hC, hr, fun y hy ↦ hball y ?_⟩
  exact Metric.mem_ball.mpr (by simpa only [dist_eq_norm] using hy)

end ProofProject
