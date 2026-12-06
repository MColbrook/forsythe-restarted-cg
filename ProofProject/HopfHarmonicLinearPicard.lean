module

public import ProofProject.ShortStepFlow

@[expose] public section


/-!
# The harmonic solution of a linear Picard equation

This module gives the elementary rotating solution associated
to a real two-dimensional invariant plane of a continuous linear map.
-/

namespace ProofProject

noncomputable section

open Set intervalIntegral MeasureTheory

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The harmonic real-time curve which starts at `v` and initially moves
towards `u`.  Its angular speed in normalized time is `2π`. -/
def hopfHarmonicRealCurve (u v : E) (t : ℝ) : E :=
  Real.cos (2 * Real.pi * t) • v + Real.sin (2 * Real.pi * t) • u

@[continuity, fun_prop]
theorem continuous_hopfHarmonicRealCurve (u v : E) :
    Continuous (hopfHarmonicRealCurve u v) := by
  unfold hopfHarmonicRealCurve
  fun_prop

/-- The harmonic curve restricted to the normalized unit interval. -/
def hopfHarmonicUnitTimeCurve (u v : E) : C(UnitTime, E) where
  toFun t := hopfHarmonicRealCurve u v t.1
  continuous_toFun :=
    (continuous_hopfHarmonicRealCurve u v).comp continuous_subtype_val

@[simp]
theorem hopfHarmonicUnitTimeCurve_apply (u v : E) (t : UnitTime) :
    hopfHarmonicUnitTimeCurve u v t = hopfHarmonicRealCurve u v t.1 :=
  rfl

/-- The physical period corresponding to angular frequency `omega`. -/
def hopfBasePeriod (omega : ℝ) : ℝ :=
  2 * Real.pi / omega

/-- Exact derivative of the normalized harmonic curve. -/
theorem hopfHarmonicRealCurve_hasDerivAt (u v : E) (t : ℝ) :
    HasDerivAt (hopfHarmonicRealCurve u v)
      ((-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) • v +
        (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) • u) t := by
  unfold hopfHarmonicRealCurve
  have harg : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s)
      (2 * Real.pi) t :=
    by simpa only [id_eq, mul_one] using
      (hasDerivAt_id t).const_mul (2 * Real.pi)
  have h := (harg.cos.smul_const v).add (harg.sin.smul_const u)
  apply h.congr_of_eventuallyEq
  filter_upwards with s
  rfl

/-- On the invariant plane, the normalized harmonic derivative is the
base-period rescaling of `A` applied to the curve. -/
theorem hopfHarmonicRealCurve_hasDerivAt_rescaled
    (A : E →L[ℝ] E) (u v : E) (omega : ℝ)
    (homega : 0 < omega)
    (hu : A u = -(omega • v))
    (hv : A v = omega • u) (t : ℝ) :
    HasDerivAt (hopfHarmonicRealCurve u v)
      (hopfBasePeriod omega • A (hopfHarmonicRealCurve u v t)) t := by
  convert hopfHarmonicRealCurve_hasDerivAt u v t using 1
  unfold hopfHarmonicRealCurve
  rw [map_add, map_smul, map_smul, hu, hv]
  have homega0 : omega ≠ 0 := ne_of_gt homega
  have hscale : hopfBasePeriod omega * omega = 2 * Real.pi := by
    simp [hopfBasePeriod, homega0]
  simp only [smul_add, smul_smul, smul_neg]
  have hcosscale :
      hopfBasePeriod omega * (Real.cos (2 * Real.pi * t) * omega) =
        2 * Real.pi * Real.cos (2 * Real.pi * t) := by
    calc
      _ = (hopfBasePeriod omega * omega) * Real.cos (2 * Real.pi * t) := by ring
      _ = _ := by rw [hscale]
  have hsinscale :
      hopfBasePeriod omega * (Real.sin (2 * Real.pi * t) * omega) =
        2 * Real.pi * Real.sin (2 * Real.pi * t) := by
    calc
      _ = (hopfBasePeriod omega * omega) * Real.sin (2 * Real.pi * t) := by ring
      _ = _ := by rw [hscale]
  rw [hcosscale, hsinscale]
  module

/-- The harmonic unit-time curve solves the exact linear Picard equation. -/
theorem hopfHarmonicUnitTimeCurve_linearPicard
    (A : E →L[ℝ] E) (u v : E) (omega : ℝ)
    (homega : 0 < omega)
    (hu : A u = -(omega • v))
    (hv : A v = omega • u) :
    (1 - hopfBasePeriod omega • continuousCurveVolterra A)
        (hopfHarmonicUnitTimeCurve u v) =
      ContinuousMap.const UnitTime v := by
  ext t
  change
    hopfHarmonicRealCurve u v t.1 -
        hopfBasePeriod omega •
          (∫ s in (0 : ℝ)..t.1,
            A (extendUnitCurve (hopfHarmonicUnitTimeCurve u v) s)) = v
  rw [← intervalIntegral.integral_smul]
  have hprojected :
      (∫ s in (0 : ℝ)..t.1,
          hopfBasePeriod omega •
            A (extendUnitCurve (hopfHarmonicUnitTimeCurve u v) s)) =
        ∫ s in (0 : ℝ)..t.1,
          hopfBasePeriod omega • A (hopfHarmonicRealCurve u v s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le t.2.1] at hs
      exact ⟨hs.1, hs.2.trans t.2.2⟩
    have hproj : (unitTimeProj s).1 = s := by
      simp [unitTimeProj,
        Set.projIcc_of_mem (show (0 : ℝ) ≤ 1 by norm_num) hs']
    simp only [extendUnitCurve, hopfHarmonicUnitTimeCurve_apply]
    rw [hproj]
  rw [hprojected]
  have hintegrable : IntervalIntegrable
      (fun s : ℝ ↦ hopfBasePeriod omega •
        A (hopfHarmonicRealCurve u v s)) volume (0 : ℝ) t.1 := by
    exact (continuous_const.smul
      (A.continuous.comp (continuous_hopfHarmonicRealCurve u v))).intervalIntegrable _ _
  have hFTC :
      (∫ s in (0 : ℝ)..t.1,
          hopfBasePeriod omega • A (hopfHarmonicRealCurve u v s)) =
        hopfHarmonicRealCurve u v t.1 - hopfHarmonicRealCurve u v 0 := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _hs ↦
        hopfHarmonicRealCurve_hasDerivAt_rescaled
          A u v omega homega hu hv s) hintegrable
  rw [hFTC]
  have hzero : hopfHarmonicRealCurve u v 0 = v := by
    simp [hopfHarmonicRealCurve]
  rw [hzero]
  abel

/-- The harmonic curve returns to `v` at normalized time one. -/
theorem hopfHarmonicUnitTimeCurve_endpoint (u v : E) :
    shortStepEndpointEvaluation (hopfHarmonicUnitTimeCurve u v) = v := by
  rw [shortStepEndpointEvaluation_apply]
  simp [hopfHarmonicUnitTimeCurve, hopfHarmonicRealCurve]

end

end ProofProject
