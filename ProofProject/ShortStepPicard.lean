module

public import ProofProject.ContinuousCurveVolterraResolvent
public import ProofProject.ContinuousMapSuperposition

@[expose] public section


/-!
# A normalized short-step Picard equation

For a vector field `G`, initial state `x₀`, and step length `h`, the curve
residual is

`x - const x₀ - h ∫₀ᵗ G (x u) du`.

At the zero equilibrium its curve derivative is exactly `I - h V_A`, where
`A = DG(0)`.  The preceding Volterra estimate therefore supplies the
invertibility needed by the implicit-function theorem on a sufficiently
short step.
-/

namespace ProofProject

noncomputable section

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The ordinary primitive on unit-time continuous curves. -/
def continuousCurvePrimitive : C(UnitTime, E) →L[ℝ] C(UnitTime, E) :=
  continuousCurveVolterra (ContinuousLinearMap.id ℝ E)

@[simp]
theorem continuousCurvePrimitive_apply
    (x : C(UnitTime, E)) (t : UnitTime) :
    continuousCurvePrimitive x t =
      ∫ u in (0 : ℝ)..t.1, extendUnitCurve x u := by
  simp [continuousCurvePrimitive]

/-- Picard residual with an explicit, proof-irrelevant continuity witness. -/
def shortStepPicardResidualOfContinuous
    (G : E → E) (hG : Continuous G) (h : ℝ) (x₀ : E)
    (x : C(UnitTime, E)) : C(UnitTime, E) :=
  x - ContinuousMap.const UnitTime x₀ -
    h • continuousCurvePrimitive
      (continuousMapSuperposition G hG x)

@[simp]
theorem shortStepPicardResidualOfContinuous_zero
    (G : E → E) (hG : Continuous G) (h : ℝ)
    (hzero : G 0 = 0) :
    shortStepPicardResidualOfContinuous G hG h 0 0 = 0 := by
  have hsuper : continuousMapSuperposition (K := UnitTime) G hG
      (0 : C(UnitTime, E)) = 0 := by
    ext t
    simp [hzero]
  rw [shortStepPicardResidualOfContinuous, hsuper]
  simp

/-- Composing the ordinary primitive with pointwise application of `A`
recovers the Volterra operator with coefficient `A`. -/
theorem continuousCurvePrimitive_comp_pointwiseLinear_const
    (A : E →L[ℝ] E) :
    continuousCurvePrimitive ∘L
        continuousMapPointwiseLinear (ContinuousMap.const UnitTime A) =
      continuousCurveVolterra A := by
  ext x t
  simp only [ContinuousLinearMap.comp_apply,
    continuousCurvePrimitive_apply, continuousMapPointwiseLinear_apply,
    ContinuousMap.const_apply, continuousCurveVolterra_apply,
    extendUnitCurve]

/-- Exact curve derivative of the short-step Picard residual at the zero
equilibrium. -/
theorem shortStepPicardResidualOfContinuous_hasFDerivAt_zero
    (G : E → E) (hG : ContDiff ℝ 1 G) (h : ℝ) (x₀ : E) :
    HasFDerivAt
      (shortStepPicardResidualOfContinuous G hG.continuous h x₀)
      (1 - h • continuousCurveVolterra (fderiv ℝ G 0)) 0 := by
  let c0 : C(UnitTime, E) := ContinuousMap.const UnitTime (0 : E)
  have hsuper : HasFDerivAt
      (continuousMapSuperposition (K := UnitTime) G hG.continuous)
      (continuousMapPointwiseLinear
        (ContinuousMap.const UnitTime (fderiv ℝ G 0))) c0 :=
    hasFDerivAt_continuousMapSuperposition_const
      (K := UnitTime) G hG 0
  have hprimitive :=
    (continuousCurvePrimitive (E := E)).hasFDerivAt.comp c0 hsuper
  have hraw := ((hasFDerivAt_id c0).sub
      (hasFDerivAt_const (ContinuousMap.const UnitTime x₀) c0)).sub
      (hprimitive.const_smul h)
  have hcurveZero : c0 = (0 : C(UnitTime, E)) := by
    ext t
    rfl
  rw [hcurveZero] at hraw
  apply hraw.congr_fderiv
  rw [continuousCurvePrimitive_comp_pointwiseLinear_const]
  have hid : ContinuousLinearMap.id ℝ C(UnitTime, E) = 1 := by
    ext x
    rfl
  rw [hid]
  simp

/-- The curve derivative is invertible whenever the normalized step is short
relative to the equilibrium Jacobian. -/
theorem shortStepPicardResidualOfContinuous_fderiv_isInvertible
    (G : E → E) (hG : ContDiff ℝ 1 G) (h : ℝ) (x₀ : E)
    (hshort : |h| * ‖fderiv ℝ G 0‖ < 1) :
    (fderiv ℝ
      (shortStepPicardResidualOfContinuous G hG.continuous h x₀) 0).IsInvertible := by
  have hderiv :=
    (shortStepPicardResidualOfContinuous_hasFDerivAt_zero G hG h x₀).fderiv
  rw [hderiv]
  exact shortStep_one_sub_continuousCurveVolterra_isInvertible
    (fderiv ℝ G 0) h hshort

/-- The same curve derivative is in fact invertible for every finite step
length; Volterra iteration supplies the factorial gain omitted by the crude
short-step estimate. -/
theorem shortStepPicardResidualOfContinuous_fderiv_isInvertible_unrestricted
    (G : E → E) (hG : ContDiff ℝ 1 G) (h : ℝ) (x₀ : E) :
    (fderiv ℝ
      (shortStepPicardResidualOfContinuous G hG.continuous h x₀) 0).IsInvertible := by
  have hderiv :=
    (shortStepPicardResidualOfContinuous_hasFDerivAt_zero G hG h x₀).fderiv
  rw [hderiv]
  exact one_sub_smul_continuousCurveVolterra_isInvertible
    (fderiv ℝ G 0) h

/-! ## Smooth dependence on parameter, step, and initial state -/

/-- Parameters for a normalized short flow step: vector-field parameter,
step length, and initial state. -/
abbrev ShortStepParameters (E : Type*) := (ℝ × ℝ) × E

/-- Evaluate a jointly parameterized vector field pointwise along a curve. -/
def shortStepCurveFieldOfContinuous
    (G : ℝ × E → E) (hG : Continuous G)
    (mux : ℝ × C(UnitTime, E)) : C(UnitTime, E) :=
  continuousMapSuperposition G hG
    (continuousMapParameterStateCurve mux)

@[simp]
theorem shortStepCurveFieldOfContinuous_apply
    (G : ℝ × E → E) (hG : Continuous G)
    (mux : ℝ × C(UnitTime, E)) (t : UnitTime) :
    shortStepCurveFieldOfContinuous G hG mux t =
      G (mux.1, mux.2 t) :=
  rfl

/-- The joint Picard residual, with all finite-dimensional inputs placed in
the parameter factor required by the product-domain implicit-function
theorem. -/
def parameterizedShortStepPicardResidualOfContinuous
    (G : ℝ × E → E) (hG : Continuous G)
    (px : ShortStepParameters E × C(UnitTime, E)) : C(UnitTime, E) :=
  px.2 - ContinuousMap.const UnitTime px.1.2 -
    px.1.1.2 • continuousCurvePrimitive
      (shortStepCurveFieldOfContinuous G hG (px.1.1.1, px.2))

/-- Fixing the finite-dimensional parameters recovers the Picard
residual exactly. -/
theorem parameterizedShortStepPicardResidualOfContinuous_slice
    (G : ℝ × E → E) (hG : Continuous G)
    (mu h : ℝ) (x₀ : E) (x : C(UnitTime, E)) :
    parameterizedShortStepPicardResidualOfContinuous G hG
        ((((mu, h), x₀) : ShortStepParameters E), x) =
      shortStepPicardResidualOfContinuous
        (fun z : E ↦ G (mu, z))
        (hG.comp (continuous_const.prodMk continuous_id)) h x₀ x := by
  ext t
  rfl

/-- A `C²` finite-dimensional vector field gives a `C²` joint Picard
residual on the Banach curve space. -/
theorem parameterizedShortStepPicardResidualOfContinuous_contDiff_two
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G) :
    ContDiff ℝ 2
      (parameterizedShortStepPicardResidualOfContinuous G hG.continuous) := by
  have hpair : ContDiff ℝ 2
      (fun px : ShortStepParameters E × C(UnitTime, E) ↦
        (px.1.1.1, px.2)) := by
    fun_prop
  have hcurve : ContDiff ℝ 2
      (fun px : ShortStepParameters E × C(UnitTime, E) ↦
        continuousMapParameterStateCurve (px.1.1.1, px.2)) :=
    (continuousMapParameterStateCurve
      (K := UnitTime) (E := E)).contDiff.comp hpair
  have hsuperBase : ContDiff ℝ 2
      (continuousMapSuperposition (K := UnitTime) G hG.continuous) :=
    contDiff_two_continuousMapSuperposition (K := UnitTime) G hG
  have hsuper : ContDiff ℝ 2
      (fun px : ShortStepParameters E × C(UnitTime, E) ↦
        shortStepCurveFieldOfContinuous G hG.continuous
          (px.1.1.1, px.2)) := by
    exact hsuperBase.comp hcurve
  have hprimitive : ContDiff ℝ 2
      (fun px : ShortStepParameters E × C(UnitTime, E) ↦
        continuousCurvePrimitive
          (shortStepCurveFieldOfContinuous G hG.continuous
            (px.1.1.1, px.2))) :=
    (continuousCurvePrimitive (E := E)).contDiff.comp hsuper
  have hstep : ContDiff ℝ 2
      (fun px : ShortStepParameters E × C(UnitTime, E) ↦ px.1.1.2) := by
    fun_prop
  have hscaled : ContDiff ℝ 2
      (fun px : ShortStepParameters E × C(UnitTime, E) ↦
        px.1.1.2 • continuousCurvePrimitive
          (shortStepCurveFieldOfContinuous G hG.continuous
            (px.1.1.1, px.2))) :=
    hstep.smul hprimitive
  have hstate : ContDiff ℝ 2
      (fun px : ShortStepParameters E × C(UnitTime, E) ↦ px.2) := by
    fun_prop
  have hinitial : ContDiff ℝ 2
      (fun px : ShortStepParameters E × C(UnitTime, E) ↦
        ContinuousMap.const UnitTime px.1.2) := by
    have hproj : ContDiff ℝ 2
        (fun px : ShortStepParameters E × C(UnitTime, E) ↦ px.1.2) := by
      fun_prop
    exact ContDiff.continuousLinearMap_comp
      (ContinuousLinearMap.const ℝ UnitTime : E →L[ℝ] C(UnitTime, E)) hproj
  exact hstate.sub hinitial |>.sub hscaled

/-- The curve-block derivative of the joint residual is the same short-step
Volterra perturbation as in the fixed-parameter calculation. -/
theorem parameterizedShortStepPicardResidualOfContinuous_curve_fderiv
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G) (mu h : ℝ) :
    fderiv ℝ
        (parameterizedShortStepPicardResidualOfContinuous G hG.continuous)
        (((mu, h), (0 : E)), (0 : C(UnitTime, E))) ∘L
        ContinuousLinearMap.inr ℝ (ShortStepParameters E) C(UnitTime, E) =
      1 - h • continuousCurveVolterra
        (fderiv ℝ (fun z : E ↦ G (mu, z)) 0) := by
  let p : ShortStepParameters E := ((mu, h), 0)
  let R := parameterizedShortStepPicardResidualOfContinuous G hG.continuous
  have hR : ContDiff ℝ 2 R :=
    parameterizedShortStepPicardResidualOfContinuous_contDiff_two G hG
  have hfull : HasFDerivAt R (fderiv ℝ R (p, 0)) (p, 0) :=
    (hR.differentiable (by norm_num) (p, 0)).hasFDerivAt
  have hins : HasFDerivAt
      (fun x : C(UnitTime, E) ↦ (p, x))
      (ContinuousLinearMap.inr ℝ (ShortStepParameters E) C(UnitTime, E)) 0 :=
    hasFDerivAt_prodMk_right p 0
  have hcomp := hfull.comp (0 : C(UnitTime, E)) hins
  have hGslice : ContDiff ℝ 1 (fun z : E ↦ G (mu, z)) := by
    have harg : ContDiff ℝ 1 (fun z : E ↦ (mu, z)) := by
      fun_prop
    exact (hG.of_le (by norm_num)).comp harg
  have hsliceEq :
      R ∘ (fun x : C(UnitTime, E) ↦ (p, x)) =
        shortStepPicardResidualOfContinuous
          (fun z : E ↦ G (mu, z)) hGslice.continuous h 0 := by
    funext x
    simpa only [Function.comp_apply, R, p] using
      parameterizedShortStepPicardResidualOfContinuous_slice
        G hG.continuous mu h 0 x
  rw [hsliceEq] at hcomp
  have hfixed := shortStepPicardResidualOfContinuous_hasFDerivAt_zero
    (fun z : E ↦ G (mu, z)) hGslice h 0
  change fderiv ℝ R (p, 0) ∘L
      ContinuousLinearMap.inr ℝ (ShortStepParameters E) C(UnitTime, E) = _
  exact hcomp.fderiv.symm.trans hfixed.fderiv

/-- The curve block required by the product implicit-function theorem is
invertible under the same dimension-free short-step estimate. -/
theorem parameterizedShortStepPicardResidualOfContinuous_curve_fderiv_isInvertible
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G) (mu h : ℝ)
    (hshort : |h| * ‖fderiv ℝ (fun z : E ↦ G (mu, z)) 0‖ < 1) :
    (fderiv ℝ
        (parameterizedShortStepPicardResidualOfContinuous G hG.continuous)
        (((mu, h), (0 : E)), (0 : C(UnitTime, E))) ∘L
      ContinuousLinearMap.inr ℝ (ShortStepParameters E) C(UnitTime, E)).IsInvertible := by
  rw [parameterizedShortStepPicardResidualOfContinuous_curve_fderiv
    G hG mu h]
  exact shortStep_one_sub_continuousCurveVolterra_isInvertible
    (fderiv ℝ (fun z : E ↦ G (mu, z)) 0) h hshort

/-- The curve block required by the product implicit-function theorem is
invertible for every finite normalized step length. -/
theorem parameterizedShortStepPicardResidualOfContinuous_curve_fderiv_isInvertible_unrestricted
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G) (mu h : ℝ) :
    (fderiv ℝ
        (parameterizedShortStepPicardResidualOfContinuous G hG.continuous)
        (((mu, h), (0 : E)), (0 : C(UnitTime, E))) ∘L
      ContinuousLinearMap.inr ℝ (ShortStepParameters E) C(UnitTime, E)).IsInvertible := by
  rw [parameterizedShortStepPicardResidualOfContinuous_curve_fderiv
    G hG mu h]
  exact one_sub_smul_continuousCurveVolterra_isInvertible
    (fderiv ℝ (fun z : E ↦ G (mu, z)) 0) h

end

end ProofProject
