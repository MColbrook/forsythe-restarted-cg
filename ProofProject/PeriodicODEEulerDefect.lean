module

public import ProofProject.PeriodicPicardCurveDynamics
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section


/-!
# Uniform Euler defect of a smooth periodic ODE orbit

A global periodic solution of a `C¹` autonomous vector field has bounded
acceleration. Consequently its one-step Euler defect is uniformly
quadratic in the step size. This is the time-discretization input in the shadowing construction.
-/

namespace ProofProject

noncomputable section

open Set

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem exists_periodicODE_eulerDefect_bound
    (F : E → E) (hF : ContDiff ℝ 1 F)
    (gamma : ℝ → E) (period : ℝ) (hperiod : period ≠ 0)
    (hgamma : ∀ t : ℝ, HasDerivAt gamma (F (gamma t)) t)
    (hgammaPeriodic : Function.Periodic gamma period) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t h : ℝ,
      ‖gamma (t + h) - gamma t - h • F (gamma t)‖ ≤ C * h ^ 2 := by
  let velocity : ℝ → E := fun t ↦ F (gamma t)
  let acceleration : ℝ → E := fun t ↦
    fderiv ℝ F (gamma t) (velocity t)
  have hgammaCont : Continuous gamma :=
    continuous_iff_continuousAt.2 fun t ↦ (hgamma t).continuousAt
  have hvelocityCont : Continuous velocity := hF.continuous.comp hgammaCont
  have hvelocityPeriodic : Function.Periodic velocity period := by
    intro t
    simp only [velocity, hgammaPeriodic t]
  have hvelocityDeriv (t : ℝ) :
      HasDerivAt velocity (acceleration t) t := by
    have houter : HasFDerivAt F (fderiv ℝ F (gamma t)) (gamma t) :=
      (hF.differentiable (by norm_num) (gamma t)).hasFDerivAt
    change HasDerivAt (F ∘ gamma) (acceleration t) t
    simpa only [acceleration, velocity] using
      houter.comp_hasDerivAt t (hgamma t)
  have haccelerationCont : Continuous acceleration := by
    exact (hF.continuous_fderiv_apply (by norm_num)).comp
      (hgammaCont.prodMk hvelocityCont)
  have haccelerationPeriodic : Function.Periodic acceleration period := by
    intro t
    simp only [acceleration, velocity, hgammaPeriodic t]
  have hcompact : IsCompact (range acceleration) :=
    haccelerationPeriodic.compact_of_continuous hperiod haccelerationCont
  obtain ⟨C₀, hC₀⟩ :=
    hcompact.exists_bound_of_continuousOn continuousOn_id
  let C := max 0 C₀
  have hC : 0 ≤ C := le_max_left _ _
  have haccelerationBound (t : ℝ) : ‖acceleration t‖ ≤ C := by
    calc
      ‖acceleration t‖ ≤ C₀ := hC₀ _ ⟨t, rfl⟩
      _ ≤ C := le_max_right _ _
  have hvelocityLipschitz (s t : ℝ) :
      ‖velocity s - velocity t‖ ≤ C * ‖s - t‖ := by
    exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := velocity)
      (f' := fun u ↦ ContinuousLinearMap.toSpanSingleton ℝ (acceleration u))
      (fun u _ ↦ (hvelocityDeriv u).hasFDerivAt.hasFDerivWithinAt)
      (fun u _ ↦ by
        rw [ContinuousLinearMap.norm_toSpanSingleton]
        exact haccelerationBound u)
      (mem_univ t) (mem_univ s)
  refine ⟨C, hC, ?_⟩
  intro t h
  have hbound : ∀ s ∈ segment ℝ t (t + h),
      ‖ContinuousLinearMap.toSpanSingleton ℝ (velocity s) -
          ContinuousLinearMap.toSpanSingleton ℝ (velocity t)‖ ≤
        (C * |h|) := by
    intro s hs
    have hspan :
        ContinuousLinearMap.toSpanSingleton ℝ (velocity s) -
            ContinuousLinearMap.toSpanSingleton ℝ (velocity t) =
          ContinuousLinearMap.toSpanSingleton ℝ
            (velocity s - velocity t) := by
      ext c
      simp [ContinuousLinearMap.toSpanSingleton_apply, smul_sub]
    rw [hspan, ContinuousLinearMap.norm_toSpanSingleton]
    calc
      ‖velocity s - velocity t‖ ≤ C * ‖s - t‖ :=
        hvelocityLipschitz s t
      _ ≤ C * ‖(t + h) - t‖ := by
        exact mul_le_mul_of_nonneg_left
          (norm_sub_le_of_mem_segment hs) hC
      _ = C * |h| := by simp [Real.norm_eq_abs]
  have hmvt := (convex_segment t (t + h)
    ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := gamma)
      (f' := fun s ↦ ContinuousLinearMap.toSpanSingleton ℝ (velocity s))
      (φ := ContinuousLinearMap.toSpanSingleton ℝ (velocity t))
      (fun s _ ↦ (hgamma s).hasFDerivAt.hasFDerivWithinAt)
      hbound (left_mem_segment ℝ t (t + h))
      (right_mem_segment ℝ t (t + h))
  rw [ContinuousLinearMap.toSpanSingleton_apply] at hmvt
  have hmvt' :
      ‖gamma (t + h) - gamma t - h • F (gamma t)‖ ≤
        C * (|h| * |h|) := by
    simpa only [velocity, add_sub_cancel_left, Real.norm_eq_abs,
      mul_assoc] using hmvt
  have habs : |h| * |h| = h ^ 2 := by
    calc
      |h| * |h| = |h| ^ 2 := (pow_two |h|).symm
      _ = h ^ 2 := sq_abs h
  rwa [habs] at hmvt'

/-- Orbit-local variant of `exists_periodicODE_eulerDefect_bound`.  Global
regularity of the vector field is unnecessary: analyticity at every point
of the periodic orbit already makes the velocity and acceleration along the
orbit continuous. -/
theorem exists_periodicODE_eulerDefect_bound_of_analyticAt_orbit
    (F : E → E)
    (gamma : ℝ → E) (period : ℝ) (hperiod : period ≠ 0)
    (hgamma : ∀ t : ℝ, HasDerivAt gamma (F (gamma t)) t)
    (hgammaPeriodic : Function.Periodic gamma period)
    (hF : ∀ t : ℝ, AnalyticAt ℝ F (gamma t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t h : ℝ,
      ‖gamma (t + h) - gamma t - h • F (gamma t)‖ ≤ C * h ^ 2 := by
  let velocity : ℝ → E := fun t ↦ F (gamma t)
  let acceleration : ℝ → E := fun t ↦
    fderiv ℝ F (gamma t) (velocity t)
  have hgammaCont : Continuous gamma :=
    continuous_iff_continuousAt.2 fun t ↦ (hgamma t).continuousAt
  have hvelocityCont : Continuous velocity := by
    rw [continuous_iff_continuousAt]
    intro t
    change ContinuousAt (F ∘ gamma) t
    exact Filter.Tendsto.comp (hF t).continuousAt
      (hgamma t).continuousAt
  have hvelocityPeriodic : Function.Periodic velocity period := by
    intro t
    simp only [velocity, hgammaPeriodic t]
  have hvelocityDeriv (t : ℝ) :
      HasDerivAt velocity (acceleration t) t := by
    have houter : HasFDerivAt F (fderiv ℝ F (gamma t)) (gamma t) :=
      (hF t).differentiableAt.hasFDerivAt
    change HasDerivAt (F ∘ gamma) (acceleration t) t
    simpa only [acceleration, velocity] using
      houter.comp_hasDerivAt t (hgamma t)
  have hfderivAlongCont : Continuous (fun t ↦ fderiv ℝ F (gamma t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact Filter.Tendsto.comp
      (((hF t).contDiffAt (n := 2)).continuousAt_fderiv
        (by norm_num : (2 : WithTop ℕ∞) ≠ 0))
      (hgamma t).continuousAt
  have haccelerationCont : Continuous acceleration := by
    have happ : Continuous
        (fun p : (E →L[ℝ] E) × E ↦ p.1 p.2) :=
      isBoundedBilinearMap_apply.continuous
    exact happ.comp (hfderivAlongCont.prodMk hvelocityCont)
  have haccelerationPeriodic : Function.Periodic acceleration period := by
    intro t
    simp only [acceleration, velocity, hgammaPeriodic t]
  have hcompact : IsCompact (range acceleration) :=
    haccelerationPeriodic.compact_of_continuous hperiod haccelerationCont
  obtain ⟨C₀, hC₀⟩ :=
    hcompact.exists_bound_of_continuousOn continuousOn_id
  let C := max 0 C₀
  have hC : 0 ≤ C := le_max_left _ _
  have haccelerationBound (t : ℝ) : ‖acceleration t‖ ≤ C := by
    calc
      ‖acceleration t‖ ≤ C₀ := hC₀ _ ⟨t, rfl⟩
      _ ≤ C := le_max_right _ _
  have hvelocityLipschitz (s t : ℝ) :
      ‖velocity s - velocity t‖ ≤ C * ‖s - t‖ := by
    exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := velocity)
      (f' := fun u ↦ ContinuousLinearMap.toSpanSingleton ℝ (acceleration u))
      (fun u _ ↦ (hvelocityDeriv u).hasFDerivAt.hasFDerivWithinAt)
      (fun u _ ↦ by
        rw [ContinuousLinearMap.norm_toSpanSingleton]
        exact haccelerationBound u)
      (mem_univ t) (mem_univ s)
  refine ⟨C, hC, ?_⟩
  intro t h
  have hbound : ∀ s ∈ segment ℝ t (t + h),
      ‖ContinuousLinearMap.toSpanSingleton ℝ (velocity s) -
          ContinuousLinearMap.toSpanSingleton ℝ (velocity t)‖ ≤
        (C * |h|) := by
    intro s hs
    have hspan :
        ContinuousLinearMap.toSpanSingleton ℝ (velocity s) -
            ContinuousLinearMap.toSpanSingleton ℝ (velocity t) =
          ContinuousLinearMap.toSpanSingleton ℝ
            (velocity s - velocity t) := by
      ext c
      simp [ContinuousLinearMap.toSpanSingleton_apply, smul_sub]
    rw [hspan, ContinuousLinearMap.norm_toSpanSingleton]
    calc
      ‖velocity s - velocity t‖ ≤ C * ‖s - t‖ :=
        hvelocityLipschitz s t
      _ ≤ C * ‖(t + h) - t‖ := by
        exact mul_le_mul_of_nonneg_left
          (norm_sub_le_of_mem_segment hs) hC
      _ = C * |h| := by simp [Real.norm_eq_abs]
  have hmvt := (convex_segment t (t + h)
    ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := gamma)
      (f' := fun s ↦ ContinuousLinearMap.toSpanSingleton ℝ (velocity s))
      (φ := ContinuousLinearMap.toSpanSingleton ℝ (velocity t))
      (fun s _ ↦ (hgamma s).hasFDerivAt.hasFDerivWithinAt)
      hbound (left_mem_segment ℝ t (t + h))
      (right_mem_segment ℝ t (t + h))
  rw [ContinuousLinearMap.toSpanSingleton_apply] at hmvt
  have hmvt' :
      ‖gamma (t + h) - gamma t - h • F (gamma t)‖ ≤
        C * (|h| * |h|) := by
    simpa only [velocity, add_sub_cancel_left, Real.norm_eq_abs,
      mul_assoc] using hmvt
  have habs : |h| * |h| = h ^ 2 := by
    calc
      |h| * |h| = |h| ^ 2 := (pow_two |h|).symm
      _ = h ^ 2 := sq_abs h
  rwa [habs] at hmvt'

end

end ProofProject
