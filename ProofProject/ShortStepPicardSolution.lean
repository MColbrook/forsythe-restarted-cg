module

public import ProofProject.ShortStepFlow

@[expose] public section


/-!
# Exact solution properties of the short-step Picard branch

The implicit-function construction in `ShortStepFlow` produces zeros of a
curve-space residual.  This module turns that residual identity back into
the pointwise integral equation, initial condition, and differential
equation needed by the later shooting construction.
-/

namespace ProofProject

noncomputable section

open intervalIntegral

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A zero of the parameterized Picard residual is exactly the normalized
integral equation on the unit time interval. -/
theorem parameterizedShortStepPicardResidual_eq_zero_iff
    (G : ℝ × E → E) (hG : Continuous G)
    (mu h : ℝ) (x₀ : E) (x : C(UnitTime, E)) :
    parameterizedShortStepPicardResidualOfContinuous G hG
          ((((mu, h), x₀) : ShortStepParameters E), x) = 0 ↔
      ∀ t : UnitTime,
        x t = x₀ + h •
          ∫ u in (0 : ℝ)..t.1, G (mu, extendUnitCurve x u) := by
  constructor
  · intro hz t
    have ht := congrArg (fun y : C(UnitTime, E) ↦ y t) hz
    simp only [parameterizedShortStepPicardResidualOfContinuous,
      Pi.sub_apply, Pi.smul_apply, ContinuousMap.const_apply,
      continuousCurvePrimitive_apply, shortStepCurveFieldOfContinuous_apply,
      ContinuousMap.zero_apply] at ht
    change x t - x₀ - h •
      (∫ u in (0 : ℝ)..t.1, G (mu, extendUnitCurve x u)) = 0 at ht
    calc
      x t = (x t - x₀ - h •
          (∫ u in (0 : ℝ)..t.1, G (mu, extendUnitCurve x u))) +
          (x₀ + h •
            ∫ u in (0 : ℝ)..t.1, G (mu, extendUnitCurve x u)) := by
        abel
      _ = x₀ + h •
          ∫ u in (0 : ℝ)..t.1, G (mu, extendUnitCurve x u) := by
        rw [ht, zero_add]
  · intro hx
    ext t
    simp only [parameterizedShortStepPicardResidualOfContinuous,
      Pi.sub_apply, Pi.smul_apply, ContinuousMap.const_apply,
      continuousCurvePrimitive_apply, shortStepCurveFieldOfContinuous_apply,
      ContinuousMap.zero_apply]
    change x t - x₀ - h •
      (∫ u in (0 : ℝ)..t.1, G (mu, extendUnitCurve x u)) = 0
    rw [hx t]
    abel

/-- Every zero of the Picard residual starts at the prescribed initial
state. -/
theorem parameterizedShortStepPicardResidual_zero_initial
    (G : ℝ × E → E) (hG : Continuous G)
    (mu h : ℝ) (x₀ : E) (x : C(UnitTime, E))
    (hz : parameterizedShortStepPicardResidualOfContinuous G hG
      ((((mu, h), x₀) : ShortStepParameters E), x) = 0) :
    x ⟨0, by constructor <;> norm_num⟩ = x₀ := by
  have hEq := (parameterizedShortStepPicardResidual_eq_zero_iff
    G hG mu h x₀ x).1 hz ⟨0, by constructor <;> norm_num⟩
  simpa only [Subtype.coe_mk, integral_same, smul_zero, add_zero] using hEq

/-- Endpoint form of the exact normalized integral equation. -/
theorem parameterizedShortStepPicardResidual_zero_endpoint
    (G : ℝ × E → E) (hG : Continuous G)
    (mu h : ℝ) (x₀ : E) (x : C(UnitTime, E))
    (hz : parameterizedShortStepPicardResidualOfContinuous G hG
      ((((mu, h), x₀) : ShortStepParameters E), x) = 0) :
    shortStepEndpointEvaluation x =
      x₀ + h • ∫ u in (0 : ℝ)..1, G (mu, extendUnitCurve x u) := by
  rw [shortStepEndpointEvaluation_apply]
  convert (parameterizedShortStepPicardResidual_eq_zero_iff
    G hG mu h x₀ x).1 hz ⟨1, by constructor <;> norm_num⟩ using 1 <;>
    simp

/-- Extend a residual-zero curve to real time by its integral formula.  Its
derivative is the rescaled vector field at every real time. -/
theorem parameterizedShortStepPicardResidual_zero_hasDerivAt_integralExtension
    (G : ℝ × E → E) (hG : Continuous G)
    (mu h : ℝ) (x₀ : E) (x : C(UnitTime, E))
    (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ x₀ + h •
        ∫ u in (0 : ℝ)..s, G (mu, extendUnitCurve x u))
      (h • G (mu, extendUnitCurve x t)) t := by
  have hint : Continuous (fun u : ℝ ↦ G (mu, extendUnitCurve x u)) :=
    hG.comp (continuous_const.prodMk (continuous_extendUnitCurve x))
  exact ((hint.integral_hasStrictDerivAt 0 t).hasDerivAt.const_smul h).const_add x₀

end

end ProofProject
