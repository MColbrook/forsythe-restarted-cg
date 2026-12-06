module

public import ProofProject.QuadraticRemainder
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section


/-!
# Quadratic bounds from a signed-coordinate symmetry

Near a boundary face, every retained quantity is an even function of the
omitted signed amplitude. Consequently its first derivative in that
amplitude vanishes, so `C²` regularity gives a uniform local `O(x²)` bound.
This module gives that reduction without asking Lean to construct an
analytic quotient by `x²`.
-/

namespace ProofProject

open Filter

variable {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A differentiable map which is locally even at zero has zero derivative
there.  Local evenness is enough; no global symmetry is required. -/
theorem HasDerivAt.eq_zero_of_eventually_even_at_zero
    {f : ℝ → F} {f' : F}
    (hf : HasDerivAt f f' 0)
    (heven : (fun x : ℝ ↦ f (-x)) =ᶠ[nhds 0] f) :
    f' = 0 := by
  have hneg : HasDerivAt (fun x : ℝ ↦ f (-x)) (-f') 0 := by
    simpa [Function.comp_def] using
      HasDerivAt.scomp_of_eq (x := (0 : ℝ)) (y := (0 : ℝ)) hf
        (hasDerivAt_neg (0 : ℝ)) (by norm_num : (0 : ℝ) = -0)
  have hsame : HasDerivAt (fun x : ℝ ↦ f (-x)) f' 0 :=
    hf.congr_of_eventuallyEq heven
  have h : -f' = f' := hneg.unique hsame
  have htwo : (2 : ℝ) • f' = 0 := by
    calc
      (2 : ℝ) • f' = f' + f' := by rw [two_smul]
      _ = -f' + f' := by rw [h]
      _ = 0 := neg_add_cancel f'
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

/-- A `C²` map which vanishes at zero and is locally even is quadratically
small in the omitted signed amplitude.  This is the estimate-only form of
division by `x²` used at the one- and two-face boundary charts. -/
theorem ContDiffAt.exists_norm_le_sq_of_eventually_even_at_zero
    {f : ℝ → F}
    (hf : ContDiffAt ℝ 2 f 0)
    (hf0 : f 0 = 0)
    (heven : (fun x : ℝ ↦ f (-x)) =ᶠ[nhds 0] f) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ x : ℝ,
      |x| < r → ‖f x‖ ≤ C * x ^ 2 := by
  have hhas : HasDerivAt f (deriv f 0) 0 :=
    hf.differentiableAt (by norm_num) |>.hasDerivAt
  have hderiv : deriv f 0 = 0 :=
    ProofProject.HasDerivAt.eq_zero_of_eventually_even_at_zero hhas heven
  have hhas0 : HasDerivAt f 0 0 := hhas.congr_deriv hderiv
  obtain ⟨C, r, hC, hr, hbound⟩ :=
    ProofProject.ContDiffAt.exists_quadratic_remainder_bound hf
  refine ⟨C, r, hC, hr, ?_⟩
  intro x hx
  have hxnorm : ‖x - (0 : ℝ)‖ < r := by
    simpa [Real.norm_eq_abs] using hx
  have h := hbound x hxnorm
  have hfderiv : fderiv ℝ f 0 = 0 := by
    simpa using hhas0.hasFDerivAt.fderiv
  simpa [hf0, hfderiv, Real.norm_eq_abs, sq_abs] using h

end ProofProject
