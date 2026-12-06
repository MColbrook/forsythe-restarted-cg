module

public import ProofProject.LinearFlowExponential

@[expose] public section


/-!
# Real Hopf planes for the operator exponential

A smoothly varying real Hopf pair gives an explicit exponentially weighted
rotation for the linear flow.  Differentiating this identity modulo the
range of the base return defect isolates the real eigenvalue crossing; the
variation of the eigenvectors and of the imaginary part disappears.
-/

namespace ProofProject

noncomputable section

open Filter

variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

/-- A real Hopf mode with arbitrary exponential rate `sigma`. -/
def realHopfExponentialRealCurve
    (sigma T omega : ℝ) (u v : E) : ℝ → E :=
  (fun t : ℝ ↦ Real.exp (sigma * T * t)) •
    shiftedHopfRotationRealCurve T omega u v

theorem continuous_realHopfExponentialRealCurve
    (sigma T omega : ℝ) (u v : E) :
    Continuous (realHopfExponentialRealCurve sigma T omega u v) := by
  unfold realHopfExponentialRealCurve
  fun_prop

/-- Product-rule derivative of the general real Hopf mode. -/
theorem realHopfExponentialRealCurve_hasDerivAt
    (sigma T omega : ℝ) (u v : E) (t : ℝ) :
    HasDerivAt (realHopfExponentialRealCurve sigma T omega u v)
      (Real.exp (sigma * T * t) •
          ((-Real.sin (omega * T * t) * (omega * T)) • v +
            (Real.cos (omega * T * t) * (omega * T)) • u) +
        (Real.exp (sigma * T * t) * (sigma * T)) •
          shiftedHopfRotationRealCurve T omega u v t) t := by
  unfold realHopfExponentialRealCurve
  have hexpArg : HasDerivAt (fun s : ℝ ↦ (sigma * T) * s)
      (sigma * T) t := by
    simpa only [id_eq, mul_one] using
      (hasDerivAt_id t).const_mul (sigma * T)
  exact hexpArg.exp.smul
    (shiftedHopfRotationRealCurve_hasDerivAt T omega u v t)

/-- The general real Hopf mode solves the rescaled linear ODE. -/
theorem realHopfExponentialRealCurve_hasDerivAt_rescaled
    (A : E →L[ℝ] E) (sigma T omega : ℝ) (u v : E)
    (hu : A u = sigma • u - omega • v)
    (hv : A v = omega • u + sigma • v) (t : ℝ) :
    HasDerivAt (realHopfExponentialRealCurve sigma T omega u v)
      (T • A (realHopfExponentialRealCurve sigma T omega u v t)) t := by
  convert realHopfExponentialRealCurve_hasDerivAt sigma T omega u v t using 1
  unfold realHopfExponentialRealCurve shiftedHopfRotationRealCurve
  change
    T • A (Real.exp (sigma * T * t) •
        (Real.cos (omega * T * t) • v +
          Real.sin (omega * T * t) • u)) = _
  rw [map_smul, map_add, map_smul, map_smul, hu, hv]
  simp only [smul_add, smul_sub, smul_smul]
  module

/-- Restriction of the general Hopf mode to unit time. -/
def realHopfExponentialUnitTimeCurve
    (sigma T omega : ℝ) (u v : E) : C(UnitTime, E) :=
  unitTimeCurveOfRealCurve
    (realHopfExponentialRealCurve sigma T omega u v)
    (continuous_realHopfExponentialRealCurve sigma T omega u v)

theorem realHopfExponentialUnitTimeCurve_linearPicard
    (A : E →L[ℝ] E) (sigma T omega : ℝ) (u v : E)
    (hu : A u = sigma • u - omega • v)
    (hv : A v = omega • u + sigma • v) :
    (1 - T • continuousCurveVolterra A)
        (realHopfExponentialUnitTimeCurve sigma T omega u v) =
      ContinuousMap.const UnitTime v := by
  exact unitTimeCurveOfRealCurve_linearPicard A T
    (realHopfExponentialRealCurve sigma T omega u v)
    (continuous_realHopfExponentialRealCurve sigma T omega u v) v
    (realHopfExponentialRealCurve_hasDerivAt_rescaled
      A sigma T omega u v hu hv) (by
        simp [realHopfExponentialRealCurve,
          shiftedHopfRotationRealCurve])

theorem realHopfExponentialUnitTimeCurve_endpoint
    (sigma T omega : ℝ) (u v : E) :
    shortStepEndpointEvaluation
        (realHopfExponentialUnitTimeCurve sigma T omega u v) =
      Real.exp (sigma * T) •
        (Real.cos (omega * T) • v + Real.sin (omega * T) • u) := by
  rw [shortStepEndpointEvaluation_apply]
  simp [realHopfExponentialUnitTimeCurve,
    realHopfExponentialRealCurve, shiftedHopfRotationRealCurve,
    smul_add, smul_smul]

/-- Explicit action of the operator exponential on the second member of a
real invariant Hopf pair. -/
theorem linearFlowExponential_apply_of_realHopfPair
    (A : E →L[ℝ] E) (sigma T omega : ℝ) (u v : E)
    (hu : A u = sigma • u - omega • v)
    (hv : A v = omega • u + sigma • v) :
    linearFlowExponential A T v =
      Real.exp (sigma * T) •
        (Real.cos (omega * T) • v + Real.sin (omega * T) • u) := by
  let B : C(UnitTime, E) →L[ℝ] C(UnitTime, E) :=
    1 - T • continuousCurveVolterra A
  have hExp := linearFlowExponentialUnitTimeCurve_linearPicard A T v
  have hHopf := realHopfExponentialUnitTimeCurve_linearPicard
    A sigma T omega u v hu hv
  have hinv : B.IsInvertible :=
    one_sub_smul_continuousCurveVolterra_isInvertible A T
  have hcurves :
      linearFlowExponentialUnitTimeCurve A T v =
        realHopfExponentialUnitTimeCurve sigma T omega u v := by
    apply hinv.injective
    exact hExp.trans hHopf.symm
  calc
    linearFlowExponential A T v =
        shortStepEndpointEvaluation
          (linearFlowExponentialUnitTimeCurve A T v) :=
      (linearFlowExponentialUnitTimeCurve_endpoint A T v).symm
    _ = shortStepEndpointEvaluation
          (realHopfExponentialUnitTimeCurve sigma T omega u v) := by
      rw [hcurves]
    _ = _ := realHopfExponentialUnitTimeCurve_endpoint sigma T omega u v

/-- The explicit return profile carried by a varying real Hopf pair. -/
def realHopfReturnProfile
    (T : ℝ) (sigma omega : ℝ → ℝ) (u v : ℝ → E) (q : ℝ) : E :=
  Real.exp (sigma q * T) •
    (Real.cos (omega q * T) • v q +
      Real.sin (omega q * T) • u q)

/-- At a full rotation and zero real part, the derivative of the explicit
return profile has only three terms: real crossing, eigenvector drift, and
frequency drift. -/
theorem realHopfReturnProfile_hasDerivAt_fullRotation
    (T sigma₀ omega₀ dsigma domega : ℝ)
    (sigma omega : ℝ → ℝ) (u v : ℝ → E)
    (u₀ v₀ du dv : E)
    (hsigma : HasDerivAt sigma dsigma 0)
    (homega : HasDerivAt omega domega 0)
    (hu : HasDerivAt u du 0) (hv : HasDerivAt v dv 0)
    (hsigma₀ : sigma 0 = sigma₀) (homega₀ : omega 0 = omega₀)
    (hu₀ : u 0 = u₀) (hv₀ : v 0 = v₀)
    (hsigmaZero : sigma₀ = 0)
    (hcos : Real.cos (omega₀ * T) = 1)
    (hsin : Real.sin (omega₀ * T) = 0) :
    HasDerivAt (realHopfReturnProfile T sigma omega u v)
      ((T * dsigma) • v₀ + dv + (T * domega) • u₀) 0 := by
  have he : HasDerivAt (fun q : ℝ ↦ Real.exp (sigma q * T))
      (Real.exp (sigma 0 * T) * (dsigma * T)) 0 :=
    (hsigma.mul_const T).exp
  have hc : HasDerivAt (fun q : ℝ ↦ Real.cos (omega q * T))
      (-Real.sin (omega 0 * T) * (domega * T)) 0 :=
    (homega.mul_const T).cos
  have hs : HasDerivAt (fun q : ℝ ↦ Real.sin (omega q * T))
      (Real.cos (omega 0 * T) * (domega * T)) 0 :=
    (homega.mul_const T).sin
  have hrot := (hc.smul hv).add (hs.smul hu)
  have htotal := he.smul hrot
  convert htotal using 1
  · rfl
  · change (T * dsigma) • v₀ + dv + (T * domega) • u₀ =
      Real.exp (sigma 0 * T) •
          (Real.cos (omega 0 * T) • dv +
            (-Real.sin (omega 0 * T) * (domega * T)) • v 0 +
            (Real.sin (omega 0 * T) • du +
              (Real.cos (omega 0 * T) * (domega * T)) • u 0)) +
        (Real.exp (sigma 0 * T) * (dsigma * T)) •
          (Real.cos (omega 0 * T) • v 0 +
            Real.sin (omega 0 * T) • u 0)
    rw [hsigma₀, homega₀, hu₀, hv₀, hsigmaZero,
      zero_mul, Real.exp_zero, hcos, hsin]
    simp only [neg_zero, zero_mul, one_mul,
      zero_smul, one_smul, zero_add, add_zero]
    module

/-- Differentiating a return family along a varying Hopf eigenvector shows
that its parameter column equals the transverse Hopf-plane contribution,
up to an element of `range (R-I)`. -/
theorem returnParameterColumn_eq_hopfDrift_sub_range
    (F : ℝ → (E →L[ℝ] E))
    (T sigma₀ omega₀ dsigma domega : ℝ)
    (sigma omega : ℝ → ℝ) (u v : ℝ → E)
    (u₀ v₀ du dv : E)
    (hF : DifferentiableAt ℝ F 0)
    (hsigma : HasDerivAt sigma dsigma 0)
    (homega : HasDerivAt omega domega 0)
    (hu : HasDerivAt u du 0) (hv : HasDerivAt v dv 0)
    (hsigma₀ : sigma 0 = sigma₀) (homega₀ : omega 0 = omega₀)
    (hu₀ : u 0 = u₀) (hv₀ : v 0 = v₀)
    (hsigmaZero : sigma₀ = 0)
    (hcos : Real.cos (omega₀ * T) = 1)
    (hsin : Real.sin (omega₀ * T) = 0)
    (hreturn :
      (fun q : ℝ ↦ F q (v q)) =ᶠ[nhds 0]
        realHopfReturnProfile T sigma omega u v) :
    deriv F 0 v₀ =
      (T * dsigma) • v₀ + (T * domega) • u₀ -
        (F 0 - 1) dv := by
  have hleft : HasDerivAt (fun q : ℝ ↦ F q (v q))
      (deriv F 0 (v 0) + F 0 dv) 0 :=
    hF.hasDerivAt.clm_apply hv
  have hright := realHopfReturnProfile_hasDerivAt_fullRotation
    T sigma₀ omega₀ dsigma domega sigma omega u v u₀ v₀ du dv
      hsigma homega hu hv hsigma₀ homega₀ hu₀ hv₀ hsigmaZero hcos hsin
  have hright' : HasDerivAt (fun q : ℝ ↦ F q (v q))
      ((T * dsigma) • v₀ + dv + (T * domega) • u₀) 0 :=
    hright.congr_of_eventuallyEq hreturn
  have heq := hleft.unique hright'
  rw [hv₀] at heq
  change deriv F 0 v₀ =
    (T * dsigma) • v₀ + (T * domega) • u₀ -
      (F 0 dv - dv)
  calc
    deriv F 0 v₀ = (deriv F 0 v₀ + F 0 dv) - F 0 dv := by abel
    _ = ((T * dsigma) • v₀ + dv + (T * domega) • u₀) -
          F 0 dv := by rw [heq]
    _ = (T * dsigma) • v₀ + (T * domega) • u₀ -
          (F 0 dv - dv) := by abel

end

end ProofProject
