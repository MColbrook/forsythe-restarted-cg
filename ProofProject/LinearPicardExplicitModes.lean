module

public import ProofProject.HopfHarmonicLinearPicard

@[expose] public section


/-!
# Explicit linear modes for the full-period Picard equation

This module supplies the scalar exponential mode and the
exponentially shifted Hopf mode used in the restart-four return map.
-/

namespace ProofProject

noncomputable section

open Set intervalIntegral MeasureTheory

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Restriction of a continuous real-time curve to normalized unit time. -/
def unitTimeCurveOfRealCurve (z : ℝ → E) (hz : Continuous z) : C(UnitTime, E) where
  toFun t := z t.1
  continuous_toFun := hz.comp continuous_subtype_val

@[simp]
theorem unitTimeCurveOfRealCurve_apply
    (z : ℝ → E) (hz : Continuous z) (t : UnitTime) :
    unitTimeCurveOfRealCurve z hz t = z t.1 :=
  rfl

/-- A globally differentiable real-time solution of `z' = T A z`, starting
at `v`, solves the normalized linear Picard equation after restriction to
unit time. -/
theorem unitTimeCurveOfRealCurve_linearPicard
    (A : E →L[ℝ] E) (T : ℝ) (z : ℝ → E) (hz : Continuous z) (v : E)
    (hzderiv : ∀ t : ℝ, HasDerivAt z (T • A (z t)) t)
    (hz0 : z 0 = v) :
    (1 - T • continuousCurveVolterra A) (unitTimeCurveOfRealCurve z hz) =
      ContinuousMap.const UnitTime v := by
  ext t
  change z t.1 - T •
      (∫ s in (0 : ℝ)..t.1, A (extendUnitCurve (unitTimeCurveOfRealCurve z hz) s)) = v
  rw [← intervalIntegral.integral_smul]
  have hprojected :
      (∫ s in (0 : ℝ)..t.1,
          T • A (extendUnitCurve (unitTimeCurveOfRealCurve z hz) s)) =
        ∫ s in (0 : ℝ)..t.1, T • A (z s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le t.2.1] at hs
      exact ⟨hs.1, hs.2.trans t.2.2⟩
    have hproj : (unitTimeProj s).1 = s := by
      simp [unitTimeProj,
        Set.projIcc_of_mem (show (0 : ℝ) ≤ 1 by norm_num) hs']
    simp only [extendUnitCurve, unitTimeCurveOfRealCurve_apply]
    rw [hproj]
  rw [hprojected]
  have hintegrable : IntervalIntegrable (fun s : ℝ ↦ T • A (z s))
      volume (0 : ℝ) t.1 := by
    exact (continuous_const.smul (A.continuous.comp hz)).intervalIntegrable _ _
  have hFTC :
      (∫ s in (0 : ℝ)..t.1, T • A (z s)) = z t.1 - z 0 := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _hs ↦ hzderiv s) hintegrable
  rw [hFTC, hz0]
  abel

/-- Endpoint evaluation of a restricted real-time curve. -/
theorem unitTimeCurveOfRealCurve_endpoint
    (z : ℝ → E) (hz : Continuous z) :
    shortStepEndpointEvaluation (unitTimeCurveOfRealCurve z hz) = z 1 := by
  rw [shortStepEndpointEvaluation_apply]
  rfl

/-! ## A real eigenmode -/

/-- The real exponential mode associated to eigenvalue `c`, expressed in
normalized time with physical duration `T`. -/
def linearEigenmodeRealCurve (T c : ℝ) (v : E) (t : ℝ) : E :=
  Real.exp (T * c * t) • v

@[continuity, fun_prop]
theorem continuous_linearEigenmodeRealCurve (T c : ℝ) (v : E) :
    Continuous (linearEigenmodeRealCurve T c v) := by
  unfold linearEigenmodeRealCurve
  fun_prop

/-- The exponential eigenmode restricted to normalized unit time. -/
def linearEigenmodeUnitTimeCurve (T c : ℝ) (v : E) : C(UnitTime, E) :=
  unitTimeCurveOfRealCurve (linearEigenmodeRealCurve T c v)
    (continuous_linearEigenmodeRealCurve T c v)

@[simp]
theorem linearEigenmodeUnitTimeCurve_apply
    (T c : ℝ) (v : E) (t : UnitTime) :
    linearEigenmodeUnitTimeCurve T c v t = linearEigenmodeRealCurve T c v t.1 :=
  rfl

/-- Exact derivative of the real exponential mode. -/
theorem linearEigenmodeRealCurve_hasDerivAt (T c : ℝ) (v : E) (t : ℝ) :
    HasDerivAt (linearEigenmodeRealCurve T c v)
      ((Real.exp (T * c * t) * (T * c)) • v) t := by
  unfold linearEigenmodeRealCurve
  have harg : HasDerivAt (fun s : ℝ ↦ (T * c) * s) (T * c) t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (T * c)
  exact harg.exp.smul_const v

/-- If `v` is a real eigenvector of `A`, its exponential mode solves the
rescaled linear ODE. -/
theorem linearEigenmodeRealCurve_hasDerivAt_rescaled
    (A : E →L[ℝ] E) (T c : ℝ) (v : E)
    (hv : A v = c • v) (t : ℝ) :
    HasDerivAt (linearEigenmodeRealCurve T c v)
      (T • A (linearEigenmodeRealCurve T c v t)) t := by
  convert linearEigenmodeRealCurve_hasDerivAt T c v t using 1
  unfold linearEigenmodeRealCurve
  rw [map_smul, hv]
  simp only [smul_smul]
  congr 1
  ring

/-- The eigenmode solves its exact linear Picard equation. -/
theorem linearEigenmodeUnitTimeCurve_linearPicard
    (A : E →L[ℝ] E) (T c : ℝ) (v : E) (hv : A v = c • v) :
    (1 - T • continuousCurveVolterra A) (linearEigenmodeUnitTimeCurve T c v) =
      ContinuousMap.const UnitTime v := by
  exact unitTimeCurveOfRealCurve_linearPicard A T
    (linearEigenmodeRealCurve T c v) (continuous_linearEigenmodeRealCurve T c v) v
    (linearEigenmodeRealCurve_hasDerivAt_rescaled A T c v hv) (by
      simp [linearEigenmodeRealCurve])

/-- Endpoint of the real exponential eigenmode. -/
theorem linearEigenmodeUnitTimeCurve_endpoint (T c : ℝ) (v : E) :
    shortStepEndpointEvaluation (linearEigenmodeUnitTimeCurve T c v) =
      Real.exp (T * c) • v := by
  rw [shortStepEndpointEvaluation_apply]
  simp [linearEigenmodeUnitTimeCurve, linearEigenmodeRealCurve]

/-! ## An exponentially shifted Hopf plane -/

/-- The rotating factor of the shifted Hopf mode. -/
def shiftedHopfRotationRealCurve (T omega : ℝ) (u v : E) (t : ℝ) : E :=
  Real.cos (omega * T * t) • v + Real.sin (omega * T * t) • u

@[continuity, fun_prop]
theorem continuous_shiftedHopfRotationRealCurve
    (T omega : ℝ) (u v : E) :
    Continuous (shiftedHopfRotationRealCurve T omega u v) := by
  unfold shiftedHopfRotationRealCurve
  fun_prop

/-- The shifted Hopf mode: exponential growth times planar rotation. -/
def shiftedHopfRealCurve (T omega : ℝ) (u v : E) : ℝ → E :=
  (fun t : ℝ ↦ Real.exp (T * t)) • shiftedHopfRotationRealCurve T omega u v

@[continuity, fun_prop]
theorem continuous_shiftedHopfRealCurve (T omega : ℝ) (u v : E) :
    Continuous (shiftedHopfRealCurve T omega u v) := by
  unfold shiftedHopfRealCurve
  fun_prop

/-- The shifted Hopf mode restricted to normalized unit time. -/
def shiftedHopfUnitTimeCurve (T omega : ℝ) (u v : E) : C(UnitTime, E) :=
  unitTimeCurveOfRealCurve (shiftedHopfRealCurve T omega u v)
    (continuous_shiftedHopfRealCurve T omega u v)

@[simp]
theorem shiftedHopfUnitTimeCurve_apply
    (T omega : ℝ) (u v : E) (t : UnitTime) :
    shiftedHopfUnitTimeCurve T omega u v t = shiftedHopfRealCurve T omega u v t.1 :=
  rfl

/-- Exact derivative of the rotating factor. -/
theorem shiftedHopfRotationRealCurve_hasDerivAt
    (T omega : ℝ) (u v : E) (t : ℝ) :
    HasDerivAt (shiftedHopfRotationRealCurve T omega u v)
      ((-Real.sin (omega * T * t) * (omega * T)) • v +
        (Real.cos (omega * T * t) * (omega * T)) • u) t := by
  unfold shiftedHopfRotationRealCurve
  have harg : HasDerivAt (fun s : ℝ ↦ (omega * T) * s) (omega * T) t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (omega * T)
  have h := (harg.cos.smul_const v).add (harg.sin.smul_const u)
  apply h.congr_of_eventuallyEq
  filter_upwards with s
  rfl

/-- Exact product-rule derivative of the shifted Hopf mode. -/
theorem shiftedHopfRealCurve_hasDerivAt
    (T omega : ℝ) (u v : E) (t : ℝ) :
    HasDerivAt (shiftedHopfRealCurve T omega u v)
      (Real.exp (T * t) •
          ((-Real.sin (omega * T * t) * (omega * T)) • v +
            (Real.cos (omega * T * t) * (omega * T)) • u) +
        (Real.exp (T * t) * T) •
          shiftedHopfRotationRealCurve T omega u v t) t := by
  unfold shiftedHopfRealCurve
  have hexpArg : HasDerivAt (fun s : ℝ ↦ T * s) T t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul T
  exact hexpArg.exp.smul
    (shiftedHopfRotationRealCurve_hasDerivAt T omega u v t)

/-- On a shifted Hopf plane, the explicit growing rotation solves the
rescaled linear ODE. -/
theorem shiftedHopfRealCurve_hasDerivAt_rescaled
    (A : E →L[ℝ] E) (T omega : ℝ) (u v : E)
    (hu : A u = u - omega • v)
    (hv : A v = omega • u + v) (t : ℝ) :
    HasDerivAt (shiftedHopfRealCurve T omega u v)
      (T • A (shiftedHopfRealCurve T omega u v t)) t := by
  convert shiftedHopfRealCurve_hasDerivAt T omega u v t using 1
  unfold shiftedHopfRealCurve shiftedHopfRotationRealCurve
  change
    T • A (Real.exp (T * t) •
        (Real.cos (omega * T * t) • v + Real.sin (omega * T * t) • u)) =
      Real.exp (T * t) •
          ((-Real.sin (omega * T * t) * (omega * T)) • v +
            (Real.cos (omega * T * t) * (omega * T)) • u) +
        (Real.exp (T * t) * T) •
          (Real.cos (omega * T * t) • v + Real.sin (omega * T * t) • u)
  rw [map_smul, map_add, map_smul, map_smul, hu, hv]
  simp only [smul_add, smul_sub, smul_smul]
  module

/-- The shifted Hopf mode solves its exact linear Picard equation. -/
theorem shiftedHopfUnitTimeCurve_linearPicard
    (A : E →L[ℝ] E) (T omega : ℝ) (u v : E)
    (hu : A u = u - omega • v)
    (hv : A v = omega • u + v) :
    (1 - T • continuousCurveVolterra A) (shiftedHopfUnitTimeCurve T omega u v) =
      ContinuousMap.const UnitTime v := by
  exact unitTimeCurveOfRealCurve_linearPicard A T
    (shiftedHopfRealCurve T omega u v) (continuous_shiftedHopfRealCurve T omega u v) v
    (shiftedHopfRealCurve_hasDerivAt_rescaled A T omega u v hu hv) (by
      simp [shiftedHopfRealCurve, shiftedHopfRotationRealCurve])

/-- General endpoint of the shifted Hopf mode. -/
theorem shiftedHopfUnitTimeCurve_endpoint (T omega : ℝ) (u v : E) :
    shortStepEndpointEvaluation (shiftedHopfUnitTimeCurve T omega u v) =
      Real.exp T •
        (Real.cos (omega * T) • v + Real.sin (omega * T) • u) := by
  rw [shortStepEndpointEvaluation_apply]
  simp [shiftedHopfUnitTimeCurve, shiftedHopfRealCurve,
    shiftedHopfRotationRealCurve]

/-- At one base period, the rotating factor returns to the initial vector,
leaving only the exponential multiplier. -/
theorem shiftedHopfUnitTimeCurve_endpoint_basePeriod
    (omega : ℝ) (homega : 0 < omega) (u v : E) :
    shortStepEndpointEvaluation
        (shiftedHopfUnitTimeCurve (hopfBasePeriod omega) omega u v) =
      Real.exp (hopfBasePeriod omega) • v := by
  rw [shiftedHopfUnitTimeCurve_endpoint]
  have homega0 : omega ≠ 0 := ne_of_gt homega
  have hangle : omega * hopfBasePeriod omega = 2 * Real.pi := by
    unfold hopfBasePeriod
    field_simp
  rw [hangle]
  simp

end

end ProofProject
