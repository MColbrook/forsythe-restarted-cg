module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section


/-!
# Smooth fixed-endpoint parametric interval integrals

Mathlib provides continuity of a fixed-endpoint parametric interval integral
and a dominated differentiation theorem.  This file combines them into the
finite-dimensional local statement needed by the smooth Hadamard quotients:
integrating over a fixed compact interval preserves every finite order of
smoothness in the passive parameter.
-/

namespace ProofProject

noncomputable section

open Filter Metric Set MeasureTheory
open scoped Interval

set_option maxHeartbeats 2400000

variable {H E : Type}
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A jointly `C^n` integrand on a finite-dimensional parameter space has a
`C^n` fixed-endpoint interval integral in the parameter. -/
theorem contDiff_intervalIntegral_of_contDiff
    {n : ℕ} {F : H → ℝ → E} {a b : ℝ}
    (hF : ContDiff ℝ n F.uncurry) :
    ContDiff ℝ n (fun x ↦ ∫ t in a..b, F x t) := by
  induction n generalizing E with
  | zero =>
      exact contDiff_zero.2
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          hF.continuous a b)
  | succ n ih =>
      let F' : H → ℝ → (H →L[ℝ] E) := fun x t ↦
        fderiv ℝ (fun y ↦ F y t) x
      let sectionFamily : (H × ℝ) → H → E := fun p y ↦ F y p.2
      let sectionPoint : (H × ℝ) → H := fun p ↦ p.1
      have hsectionFamily : ContDiff ℝ (n + 1) sectionFamily.uncurry := by
        dsimp [sectionFamily]
        fun_prop
      have hsectionPoint : ContDiff ℝ n sectionPoint := by
        dsimp [sectionPoint]
        fun_prop
      have hF' : ContDiff ℝ n F'.uncurry := by
        have h := ContDiff.fderiv hsectionFamily hsectionPoint
          (by exact le_rfl)
        change ContDiff ℝ n
          (fun p : H × ℝ ↦ fderiv ℝ (fun y ↦ F y p.2) p.1)
        exact h
      have hIntegralDeriv :
          ContDiff ℝ n (fun x ↦ ∫ t in a..b, F' x t) :=
        ih hF'
      have hresult : ContDiff ℝ (n + 1)
          (fun x ↦ ∫ t in a..b, F x t) := by
        apply contDiff_succ_iff_hasFDerivAt.2
        refine ⟨(fun x ↦ ∫ t in a..b, F' x t), hIntegralDeriv, ?_⟩
        intro x₀
        have hFcont : Continuous F.uncurry := hF.continuous
        have hF'cont : Continuous F'.uncurry := hF'.continuous
        have hcompact : IsCompact
            (closedBall x₀ 1 ×ˢ uIcc a b) :=
          (isCompact_closedBall x₀ 1).prod isCompact_uIcc
        obtain ⟨C, hC⟩ :=
          hcompact.bddAbove_image hF'cont.norm.continuousOn
        have hbound : ∀ᵐ t : ℝ ∂volume,
            t ∈ Ι a b → ∀ x ∈ ball x₀ 1, ‖F' x t‖ ≤ C := by
          filter_upwards with t ht x hx
          apply hC
          exact ⟨(x, t),
            ⟨ball_subset_closedBall hx, uIoc_subset_uIcc ht⟩, rfl⟩
        have hmeas : ∀ᶠ x in nhds x₀,
            AEStronglyMeasurable (F x)
              (volume.restrict (Ι a b)) := by
          filter_upwards with x
          exact (hFcont.uncurry_left x).aestronglyMeasurable
        have hint : IntervalIntegrable (F x₀) volume a b :=
          (hFcont.uncurry_left x₀).intervalIntegrable a b
        have hderivMeas : AEStronglyMeasurable (F' x₀)
            (volume.restrict (Ι a b)) :=
          (hF'cont.uncurry_left x₀).aestronglyMeasurable
        have hCint : IntervalIntegrable (fun _ : ℝ ↦ C) volume a b :=
          continuous_const.intervalIntegrable a b
        have hdiff : ∀ᵐ t : ℝ ∂volume,
            t ∈ Ι a b → ∀ x ∈ ball x₀ 1,
              HasFDerivAt (fun y ↦ F y t) (F' x t) x := by
          filter_upwards with t _ht x _hx
          have hpair : DifferentiableAt ℝ (fun y : H ↦ (y, t)) x := by
            fun_prop
          have hout : DifferentiableAt ℝ F.uncurry (x, t) :=
            (hF.differentiable (by simp)).differentiableAt
          have hslice : DifferentiableAt ℝ (fun y ↦ F y t) x := by
            simpa [Function.comp_def, Function.uncurry] using hout.comp x hpair
          exact hslice.hasFDerivAt
        exact intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
          (ball_mem_nhds x₀ one_pos) hmeas hint hderivMeas hbound hCint hdiff
      simpa using hresult

end

end ProofProject
