module

public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section


/-!
# The Volterra operator on continuous unit-interval curves

The local shooting construction uses the Picard integral equation on a
normalized short time interval. This module treats its linear part as a
bounded endomorphism of the Banach space of continuous curves. The useful
point is that a short step makes `I - h V_A` invertible by the geometric
series in the Banach algebra of bounded endomorphisms.
-/

namespace ProofProject

noncomputable section

open Set intervalIntegral

/-- The normalized compact time interval used for one short shooting step. -/
abbrev UnitTime := Set.Icc (0 : ℝ) 1

/-- Projection of a real time to the normalized unit interval. -/
def unitTimeProj (t : ℝ) : UnitTime :=
  Set.projIcc (0 : ℝ) 1 (by norm_num) t

@[continuity, fun_prop]
theorem continuous_unitTimeProj : Continuous unitTimeProj := by
  exact continuous_projIcc (h := by norm_num)

/-- Extend a unit-interval curve constantly beyond both endpoints. -/
def extendUnitCurve {E : Type*} [TopologicalSpace E]
    (x : C(UnitTime, E)) (t : ℝ) : E :=
  x (unitTimeProj t)

@[continuity, fun_prop]
theorem continuous_extendUnitCurve {E : Type*} [TopologicalSpace E]
    (x : C(UnitTime, E)) : Continuous (extendUnitCurve x) := by
  exact x.continuous.comp continuous_unitTimeProj

/-- The Volterra primitive associated to a bounded linear map. -/
def continuousCurveVolterraPrimitive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (x : C(UnitTime, E)) : C(UnitTime, E) where
  toFun t := ∫ u in (0 : ℝ)..t.1, A (extendUnitCurve x u)
  continuous_toFun := by
    have hint : Continuous (fun u : ℝ ↦ A (extendUnitCurve x u)) :=
      A.continuous.comp (continuous_extendUnitCurve x)
    exact (intervalIntegral.continuous_primitive
      (fun a b ↦ hint.intervalIntegrable a b) 0).comp continuous_subtype_val

@[simp]
theorem continuousCurveVolterraPrimitive_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (x : C(UnitTime, E)) (t : UnitTime) :
    continuousCurveVolterraPrimitive A x t =
      ∫ u in (0 : ℝ)..t.1, A (extendUnitCurve x u) :=
  rfl

/-- The Volterra primitive as a linear map on continuous curves. -/
def continuousCurveVolterraLinear
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) : C(UnitTime, E) →ₗ[ℝ] C(UnitTime, E) where
  toFun := continuousCurveVolterraPrimitive A
  map_add' x y := by
    ext t
    change (∫ u in (0 : ℝ)..t.1,
      A ((x + y) (unitTimeProj u))) =
      (∫ u in (0 : ℝ)..t.1, A (x (unitTimeProj u))) +
        ∫ u in (0 : ℝ)..t.1, A (y (unitTimeProj u))
    rw [← intervalIntegral.integral_add]
    · congr 1
      funext u
      simp
    · exact (A.continuous.comp (continuous_extendUnitCurve x)).intervalIntegrable _ _
    · exact (A.continuous.comp (continuous_extendUnitCurve y)).intervalIntegrable _ _
  map_smul' c x := by
    ext t
    change (∫ u in (0 : ℝ)..t.1,
      A ((c • x) (unitTimeProj u))) =
      c • ∫ u in (0 : ℝ)..t.1, A (x (unitTimeProj u))
    rw [← intervalIntegral.integral_smul]
    congr 1
    funext u
    simp

/-- Pointwise norm bound for the Volterra primitive on the unit interval. -/
theorem norm_continuousCurveVolterraPrimitive_apply_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (x : C(UnitTime, E)) (t : UnitTime) :
    ‖continuousCurveVolterraPrimitive A x t‖ ≤ ‖A‖ * ‖x‖ := by
  rw [continuousCurveVolterraPrimitive_apply]
  calc
    ‖∫ u in (0 : ℝ)..t.1, A (extendUnitCurve x u)‖ ≤
        (‖A‖ * ‖x‖) * |t.1 - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro u hu
      exact (A.le_opNorm _).trans <| by
        gcongr
        exact ContinuousMap.norm_coe_le_norm x (unitTimeProj u)
    _ ≤ ‖A‖ * ‖x‖ := by
      have ht : |t.1 - 0| ≤ 1 := by
        rw [sub_zero, abs_of_nonneg t.2.1]
        exact t.2.2
      have hnonneg : 0 ≤ ‖A‖ * ‖x‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      nlinarith

/-- The Volterra primitive is a bounded linear endomorphism, with operator
norm at most the norm of its coefficient. -/
def continuousCurveVolterra
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) : C(UnitTime, E) →L[ℝ] C(UnitTime, E) :=
  (continuousCurveVolterraLinear A).mkContinuous ‖A‖ fun x ↦ by
    change ‖continuousCurveVolterraPrimitive A x‖ ≤ ‖A‖ * ‖x‖
    exact (ContinuousMap.norm_le
      (f := continuousCurveVolterraPrimitive A x)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
      (norm_continuousCurveVolterraPrimitive_apply_le A x)

@[simp]
theorem continuousCurveVolterra_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (x : C(UnitTime, E)) (t : UnitTime) :
    continuousCurveVolterra A x t =
      ∫ u in (0 : ℝ)..t.1, A (extendUnitCurve x u) :=
  rfl

/-- The basic operator-norm estimate for the unit-time Volterra map. -/
theorem norm_continuousCurveVolterra_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) :
    ‖continuousCurveVolterra A‖ ≤ ‖A‖ := by
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) fun x ↦ by
    change ‖continuousCurveVolterraPrimitive A x‖ ≤ ‖A‖ * ‖x‖
    exact (ContinuousMap.norm_le
      (f := continuousCurveVolterraPrimitive A x)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
      (norm_continuousCurveVolterraPrimitive_apply_le A x)

/-- A norm-small perturbation of the identity on a Banach space is an
invertible continuous linear map.  This translates the Banach-algebra unit
supplied by the geometric series into the `IsInvertible` interface used by
Mathlib's implicit-function theorem. -/
theorem continuousLinearMap_one_sub_isInvertible_of_norm_lt_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (hT : ‖T‖ < 1) :
    (1 - T).IsInvertible := by
  rcases isUnit_one_sub_of_norm_lt_one hT with ⟨u, hu⟩
  let S : E →L[ℝ] E := u.inv
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := S) ?_ ?_
  · ext x
    change (1 - T) (S x) = x
    have h := congrArg (fun L : E →L[ℝ] E ↦ L x) u.val_inv
    simpa only [hu, S, mul_apply_eq_comp, one_apply_eq_self] using h
  · ext x
    change S ((1 - T) x) = x
    have h := congrArg (fun L : E →L[ℝ] E ↦ L x) u.inv_val
    simpa only [hu, S, mul_apply_eq_comp, one_apply_eq_self] using h

/-- On a short normalized time step, the linearized Picard equation has an
invertible curve derivative. -/
theorem shortStep_one_sub_continuousCurveVolterra_isInvertible
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (h : ℝ)
    (hshort : |h| * ‖A‖ < 1) :
    (1 - h • continuousCurveVolterra A).IsInvertible := by
  apply continuousLinearMap_one_sub_isInvertible_of_norm_lt_one
  calc
    ‖h • continuousCurveVolterra A‖ ≤
        ‖h‖ * ‖continuousCurveVolterra A‖ :=
      ContinuousLinearMap.opNorm_smul_le h _
    _ = |h| * ‖continuousCurveVolterra A‖ := by
      rw [Real.norm_eq_abs]
    _ ≤ |h| * ‖A‖ := by
      gcongr
      exact norm_continuousCurveVolterra_le A
    _ < 1 := hshort

end

end ProofProject
