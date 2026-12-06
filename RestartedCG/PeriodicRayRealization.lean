module

public import RestartedCG.PeriodicRayRealizationStatement

@[expose] public section


open MeasureTheory Set
open scoped ENNReal

namespace ForsytheCG

theorem continuousUnitIntervalProfile : ContinuousUnitIntervalProfile := by
  intro Z _ _ f h
  let clamp (s : ℝ) := max 0 (min s 1)
  have hc : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  have hr (s : ℝ) : clamp s ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩
  let g : PrescribedPeriodCircle → ℝ → Z := fun θ s ↦ f θ (clamp s)
  have hg : Continuous (Function.uncurry g) := by
    apply continuousOn_univ.mp
    exact h.comp (continuous_fst.prodMk (hc.comp continuous_snd)).continuousOn
      (fun u _ ↦ ⟨mem_univ _,hr u.2⟩)
  have hInt := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := (0 : ℝ)) hg (continuous_const (y := (1 : ℝ)))
  have he (θ : PrescribedPeriodCircle) :
      (∫ s in (0 : ℝ)..1, g θ s) = ∫ s in (0 : ℝ)..1, f θ s := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using hs
    change f θ (clamp s) = f θ s
    rw [show clamp s = s by dsimp only [clamp]; rw [min_eq_left hs'.2,max_eq_right hs'.1]]
  convert hInt using 1
  funext θ
  exact (he θ).symm

theorem prescribedPeriodicL2LinearRealization : PrescribedPeriodicL2LinearRealization := by
  intro X Z _ _ _ _ A M hM hA hCont
  let F : X → C(PrescribedPeriodCircle,Z) := fun v ↦
    ⟨fun θ ↦ A θ v,hCont v⟩
  let toC : X →ₗ[ℝ] C(PrescribedPeriodCircle,Z) :=
    { toFun := F
      map_add' := fun u v ↦ by
        ext θ
        change A θ (u+v) = A θ u+A θ v
        exact map_add (A θ) _ _
      map_smul' := fun c v ↦ by
        ext θ
        change A θ (c • v) = c • A θ v
        exact map_smul (A θ) _ _ }
  let L : X →L[ℝ] C(PrescribedPeriodCircle,Z) :=
    toC.mkContinuous M (fun v ↦ by
      change ‖F v‖ ≤ M*‖v‖
      apply (ContinuousMap.norm_le (f := F v) (mul_nonneg hM (norm_nonneg _))).2
      intro θ
      exact ((A θ).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hA θ) (norm_nonneg _)))
  refine ⟨(ContinuousMap.toLp 2 (volume : Measure PrescribedPeriodCircle) ℝ).comp L,fun v ↦ ?_⟩
  exact ContinuousMap.coeFn_toLp volume (F v) (p := 2) (𝕜 := ℝ)

end ForsytheCG
