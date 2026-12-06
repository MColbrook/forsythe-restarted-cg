module

public import ProofProject.PeriodicUnitCurveExtension
public import ProofProject.ShortStepPicardSolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section


/-!
# Global dynamics of a closed Picard curve

The shooting equation describes a closed curve on normalized time `[0,1]`.
This file proves that its fractional-part extension is a global
solution of the autonomous differential equation, including at the glued
integer times. The proof identifies the glued curve with the primitive of
its continuous periodic velocity, avoiding any differentiation of
`Int.fract` at a seam.
-/

namespace ProofProject

noncomputable section

open Set intervalIntegral

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A closed normalized Picard curve extends to a differentiable global
periodic solution. -/
theorem periodicUnitCurveExtension_hasDerivAt_of_picard_of_velocity_continuous
    (F : E → E)
    (scale : ℝ) (x₀ : E) (x : C(UnitTime, E))
    (hpicard : ∀ t : UnitTime,
      x t = x₀ + scale •
        ∫ u in (0 : ℝ)..t.1, F (extendUnitCurve x u))
    (hclosed : x ⟨0, by constructor <;> norm_num⟩ =
      x ⟨1, by constructor <;> norm_num⟩)
    (hvelocity : Continuous
      (fun s ↦ F (periodicUnitCurveExtension x s)))
    (t : ℝ) :
    HasDerivAt (periodicUnitCurveExtension x)
      (scale • F (periodicUnitCurveExtension x t)) t := by
  let y : ℝ → E := periodicUnitCurveExtension x
  let v : ℝ → E := fun s ↦ F (y s)
  let z : ℝ → E := fun s ↦ x₀ + scale • ∫ u in (0 : ℝ)..s, v u
  have hycont : Continuous y :=
    periodicUnitCurveExtension_continuous x hclosed
  have hyper : Function.Periodic y 1 :=
    periodicUnitCurveExtension_periodic x
  have hvcont : Continuous v := hvelocity
  have hvper : Function.Periodic v 1 := by
    intro s
    simp only [v, hyper s]
  have hvint : ∀ a b : ℝ,
      IntervalIntegrable v MeasureTheory.volume a b :=
    fun a b ↦ hvcont.intervalIntegrable a b
  have hy_eq_extend : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      y s = extendUnitCurve x s := by
    intro s hs
    by_cases hs_one : s = 1
    · subst s
      calc
        y 1 = y 0 := hyper.eq
        _ = x ⟨0, by constructor <;> norm_num⟩ := by
          simp only [y, periodicUnitCurveExtension_zero]
        _ = x ⟨1, by constructor <;> norm_num⟩ := hclosed
        _ = extendUnitCurve x 1 := by
          unfold extendUnitCurve unitTimeProj
          rw [Set.projIcc_of_mem (h := by norm_num)
            (by constructor <;> norm_num)]
    · have hslt : s < 1 := lt_of_le_of_ne hs.2 hs_one
      have hfract : Int.fract s = s := Int.fract_eq_self.2 ⟨hs.1, hslt⟩
      unfold y periodicUnitCurveExtension extendUnitCurve
      rw [hfract]
  have hv_eq_on_unit : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      v s = F (extendUnitCurve x s) := by
    intro s hs
    simp only [v, hy_eq_extend hs]
  have hscale_period_integral :
      scale • ∫ u in (0 : ℝ)..1, v u = 0 := by
    have hintEq : (∫ u in (0 : ℝ)..1, v u) =
        ∫ u in (0 : ℝ)..1, F (extendUnitCurve x u) := by
      apply intervalIntegral.integral_congr
      intro u hu
      apply hv_eq_on_unit
      simpa [uIcc_of_le zero_le_one] using hu
    rw [hintEq]
    have hzero := hpicard ⟨0, by constructor <;> norm_num⟩
    have hone := hpicard ⟨1, by constructor <;> norm_num⟩
    have hxzero : x ⟨0, by constructor <;> norm_num⟩ = x₀ := by
      simpa using hzero
    have hxone : x ⟨1, by constructor <;> norm_num⟩ = x₀ :=
      hclosed.symm.trans hxzero
    rw [hxone] at hone
    apply add_left_cancel (a := x₀)
    simpa using hone.symm
  have hzper : Function.Periodic z 1 := by
    intro s
    unfold z
    rw [hvper.intervalIntegral_add_eq_add 0 s hvint]
    simp only [zero_add, smul_add]
    rw [hscale_period_integral, add_zero]
  have hyz_unit : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → y s = z s := by
    intro s hs
    have hintEq : (∫ u in (0 : ℝ)..s, v u) =
        ∫ u in (0 : ℝ)..s, F (extendUnitCurve x u) := by
      apply intervalIntegral.integral_congr
      intro u hu
      apply hv_eq_on_unit
      have hu' : u ∈ uIcc (0 : ℝ) s := hu
      rw [uIcc_of_le hs.1] at hu'
      exact ⟨hu'.1, hu'.2.trans hs.2⟩
    rw [hy_eq_extend hs]
    unfold extendUnitCurve unitTimeProj z
    rw [Set.projIcc_of_mem (h := by norm_num) hs,
      hpicard ⟨s, hs⟩, hintEq]
  have hyz : y = z := by
    funext s
    let u := Int.fract s
    have hu : u ∈ Icc (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    have hyshift : y u = y s := by
      have hfract : u = s - (⌊s⌋ : ℝ) := by
        simp only [u, Int.fract]
      rw [hfract]
      simpa only [zsmul_eq_mul, mul_one] using
        (hyper.sub_zsmul_eq (x := s) ⌊s⌋)
    have hzshift : z u = z s := by
      have hfract : u = s - (⌊s⌋ : ℝ) := by
        simp only [u, Int.fract]
      rw [hfract]
      simpa only [zsmul_eq_mul, mul_one] using
        (hzper.sub_zsmul_eq (x := s) ⌊s⌋)
    exact hyshift.symm.trans ((hyz_unit hu).trans hzshift)
  have hzderiv : HasDerivAt z (scale • v t) t := by
    exact ((hvcont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_smul scale
      ).const_add x₀
  simpa only [y, v, hyz] using hzderiv

/-- Convenient global-field version of
`periodicUnitCurveExtension_hasDerivAt_of_picard_of_velocity_continuous`. -/
theorem periodicUnitCurveExtension_hasDerivAt_of_picard
    (F : E → E) (hF : Continuous F)
    (scale : ℝ) (x₀ : E) (x : C(UnitTime, E))
    (hpicard : ∀ t : UnitTime,
      x t = x₀ + scale •
        ∫ u in (0 : ℝ)..t.1, F (extendUnitCurve x u))
    (hclosed : x ⟨0, by constructor <;> norm_num⟩ =
      x ⟨1, by constructor <;> norm_num⟩)
    (t : ℝ) :
    HasDerivAt (periodicUnitCurveExtension x)
      (scale • F (periodicUnitCurveExtension x t)) t := by
  exact periodicUnitCurveExtension_hasDerivAt_of_picard_of_velocity_continuous
    F scale x₀ x hpicard hclosed
      (hF.comp (periodicUnitCurveExtension_continuous x hclosed)) t

/-- Velocity-continuous version of physical-time rescaling. -/
theorem periodicUnitCurveExtensionAtPeriod_hasDerivAt_of_picard_of_velocity_continuous
    (F : E → E)
    (period : ℝ) (hperiod : period ≠ 0) (x₀ : E)
    (x : C(UnitTime, E))
    (hpicard : ∀ t : UnitTime,
      x t = x₀ + period •
        ∫ u in (0 : ℝ)..t.1, F (extendUnitCurve x u))
    (hclosed : x ⟨0, by constructor <;> norm_num⟩ =
      x ⟨1, by constructor <;> norm_num⟩)
    (hvelocity : Continuous
      (fun s ↦ F (periodicUnitCurveExtension x s)))
    (t : ℝ) :
    HasDerivAt (periodicUnitCurveExtensionAtPeriod x period)
      (F (periodicUnitCurveExtensionAtPeriod x period t)) t := by
  have houter :=
    periodicUnitCurveExtension_hasDerivAt_of_picard_of_velocity_continuous
      F period x₀ x hpicard hclosed hvelocity (t / period)
  have hinner : HasDerivAt (fun s : ℝ ↦ s / period) (1 / period) t :=
    (hasDerivAt_id t).div_const period
  have hcomp := houter.hasFDerivAt.comp_hasDerivAt t hinner
  convert hcomp using 1
  · rfl
  · symm
    rw [ContinuousLinearMap.toSpanSingleton_apply]
    simp only [one_div, inv_smul_smul₀ hperiod,
      periodicUnitCurveExtensionAtPeriod]

/-- If the Picard scale is the nonzero physical period, rescaling normalized
time by that period removes the scale factor and produces the original
autonomous vector field. -/
theorem periodicUnitCurveExtensionAtPeriod_hasDerivAt_of_picard
    (F : E → E) (hF : Continuous F)
    (period : ℝ) (hperiod : period ≠ 0) (x₀ : E)
    (x : C(UnitTime, E))
    (hpicard : ∀ t : UnitTime,
      x t = x₀ + period •
        ∫ u in (0 : ℝ)..t.1, F (extendUnitCurve x u))
    (hclosed : x ⟨0, by constructor <;> norm_num⟩ =
      x ⟨1, by constructor <;> norm_num⟩)
    (t : ℝ) :
    HasDerivAt (periodicUnitCurveExtensionAtPeriod x period)
      (F (periodicUnitCurveExtensionAtPeriod x period t)) t := by
  exact
    periodicUnitCurveExtensionAtPeriod_hasDerivAt_of_picard_of_velocity_continuous
      F period hperiod x₀ x hpicard hclosed
        (hF.comp (periodicUnitCurveExtension_continuous x hclosed)) t

end

end ProofProject
