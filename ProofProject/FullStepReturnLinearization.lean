module

public import ProofProject.HopfShootingMap

@[expose] public section


/-!
# Identifying the full-step return derivative

The derivative of the nonlinear Picard branch in an initial-state direction
is the unique solution of the corresponding linear Volterra equation.  This
lets an explicitly periodic linearized curve certify a fixed vector of the
full-period return derivative, without developing a separate matrix-
exponential flow theory.
-/

namespace ProofProject

noncomputable section

open Filter

variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

/-- The nonlinear full-step return derivative sends an initial direction to
the endpoint of the unique solution of the corresponding linear Volterra
equation. -/
theorem fullStepReturnLinearization_apply_eq_endpoint_of_linearPicard
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ)
    (v : E) (z : C(UnitTime, E))
    (hlinear :
      (1 - h₀ • continuousCurveVolterra
          (fderiv ℝ (fun x : E ↦ G (0, x)) 0)) z =
        ContinuousMap.const UnitTime v) :
    fullStepReturnLinearization G hG hzero h₀ v =
      shortStepEndpointEvaluation z := by
  let R := parameterizedShortStepPicardResidualOfContinuous G hG.continuous
  let Ccurve := globalFullStepPicardCurve G hG hzero h₀
  let p₀ : ShortStepParameters E := ((0, h₀), 0)
  let e : ShortStepParameters E := ((0, 0), v)
  let p : ℝ → ShortStepParameters E := fun r ↦ ((0, h₀), r • v)
  let D : C(UnitTime, E) := fderiv ℝ Ccurve p₀ e
  let B : C(UnitTime, E) →L[ℝ] C(UnitTime, E) :=
    1 - h₀ • continuousCurveVolterra
      (fderiv ℝ (fun x : E ↦ G (0, x)) 0)
  have hstate : HasDerivAt (fun r : ℝ ↦ r • v) v 0 := by
    simpa using ((hasDerivAt_id (x := (0 : ℝ))).smul_const v)
  have hp : HasDerivAt p e 0 := by
    have hmh : HasDerivAt (fun _r : ℝ ↦ ((0, h₀) : ℝ × ℝ)) 0 0 :=
      hasDerivAt_const (x := (0 : ℝ)) (c := ((0, h₀) : ℝ × ℝ))
    convert hmh.prodMk hstate using 1 <;> simp [p, e]
  have hpzero : p 0 = p₀ := by simp [p, p₀]
  have hCcurve : HasFDerivAt Ccurve (fderiv ℝ Ccurve p₀) p₀ :=
    ((globalFullStepPicardCurve_contDiff G hG hzero h₀).differentiable
      (by norm_num) p₀).hasFDerivAt
  have hcurveLine : HasDerivAt (fun r : ℝ ↦ Ccurve (p r)) D 0 := by
    simpa only [Function.comp_def, D] using
      hCcurve.comp_hasDerivAt_of_eq 0 hp hpzero.symm
  have hpair : HasDerivAt (fun r : ℝ ↦ (p r, Ccurve (p r))) (e, D) 0 :=
    hp.prodMk hcurveLine
  have hR : HasFDerivAt R (fderiv ℝ R (p₀, 0)) (p₀, 0) :=
    ((parameterizedShortStepPicardResidualOfContinuous_contDiff_two G hG).differentiable
      (by norm_num) (p₀, 0)).hasFDerivAt
  have hresidualChain : HasDerivAt
      (fun r : ℝ ↦ R (p r, Ccurve (p r)))
      (fderiv ℝ R (p₀, 0) (e, D)) 0 :=
    hR.comp_hasDerivAt_of_eq 0 hpair (by
      rw [hpzero]
      simp [p₀, Ccurve])
  have hresidualEventually :
      (fun r : ℝ ↦ R (p r, Ccurve (p r))) =ᶠ[nhds 0]
        (fun _r : ℝ ↦ (0 : C(UnitTime, E))) := by
    have hpTend : Tendsto p (nhds 0) (nhds p₀) := by
      rw [← hpzero]
      exact hp.continuousAt
    exact hpTend.eventually
      (globalFullStepPicardCurve_residual_eventually G hG hzero h₀)
  have hresidualZero : HasDerivAt
      (fun r : ℝ ↦ R (p r, Ccurve (p r))) 0 0 :=
    (hasDerivAt_const (x := (0 : ℝ))
      (c := (0 : C(UnitTime, E)))).congr_of_eventuallyEq
        hresidualEventually
  have hDRzero : fderiv ℝ R (p₀, 0) (e, D) = 0 :=
    hresidualChain.unique hresidualZero

  have hpairZero : HasDerivAt
      (fun r : ℝ ↦ (p r, (0 : C(UnitTime, E)))) (e, 0) 0 :=
    hp.prodMk (hasDerivAt_const (x := (0 : ℝ))
      (c := (0 : C(UnitTime, E))))
  have hparameterChain : HasDerivAt
      (fun r : ℝ ↦ R (p r, (0 : C(UnitTime, E))))
      (fderiv ℝ R (p₀, 0) (e, 0)) 0 :=
    hR.comp_hasDerivAt_of_eq 0 hpairZero (by rw [hpzero])
  let constCLM : E →L[ℝ] C(UnitTime, E) :=
    ContinuousLinearMap.const ℝ UnitTime
  have hconstLine : HasDerivAt
      (fun r : ℝ ↦ -(constCLM (r • v))) (-(constCLM v)) 0 := by
    exact ((constCLM.hasFDerivAt.comp_hasDerivAt 0 hstate).neg)
  have hparameterEq :
      (fun r : ℝ ↦ R (p r, (0 : C(UnitTime, E)))) =
        (fun r : ℝ ↦ -(constCLM (r • v))) := by
    funext r
    have hfieldZero :
        shortStepCurveFieldOfContinuous G hG.continuous
          ((0 : ℝ), (0 : C(UnitTime, E))) = 0 := by
      ext s
      simp [shortStepCurveFieldOfContinuous_apply, hzero]
    ext t
    simp [R, p, constCLM, hfieldZero,
      parameterizedShortStepPicardResidualOfContinuous,
      continuousCurvePrimitive_apply]
  rw [hparameterEq] at hparameterChain
  have hparameterValue :
      fderiv ℝ R (p₀, 0) (e, 0) = -(constCLM v) :=
    hparameterChain.unique hconstLine
  have hblock := parameterizedShortStepPicardResidualOfContinuous_curve_fderiv
    G hG 0 h₀
  have hdecomp :
      fderiv ℝ R (p₀, 0) (e, D) =
        fderiv ℝ R (p₀, 0) (e, 0) + B D := by
    calc
      _ = fderiv ℝ R (p₀, 0) ((e, 0) + (0, D)) := by
        congr 2 <;> ext <;> simp
      _ = fderiv ℝ R (p₀, 0) (e, 0) +
          fderiv ℝ R (p₀, 0) (0, D) := by rw [map_add]
      _ = fderiv ℝ R (p₀, 0) (e, 0) + B D := by
        congr 1
        have happ := congrArg (fun T : C(UnitTime, E) →L[ℝ] C(UnitTime, E) ↦ T D)
          hblock
        simpa [R, p₀, B] using happ
  have hBD : B D = constCLM v := by
    rw [hdecomp, hparameterValue] at hDRzero
    calc
      B D = (-(constCLM v) + B D) + constCLM v := by abel
      _ = 0 + constCLM v := by rw [hDRzero]
      _ = constCLM v := zero_add _
  have hBz : B z = constCLM v := by
    change B z = ContinuousMap.const UnitTime v
    simpa only [B] using hlinear
  have hinv : B.IsInvertible := by
    exact one_sub_smul_continuousCurveVolterra_isInvertible
      (fderiv ℝ (fun x : E ↦ G (0, x)) 0) h₀
  have hDz : D = z := hinv.injective (hBD.trans hBz.symm)

  let H := faceCorrectedFullStepEndpoint G hG hzero h₀
  have hH : HasFDerivAt H (fderiv ℝ H p₀) p₀ :=
    ((faceCorrectedFullStepEndpoint_contDiff G hG hzero h₀).differentiable
      (by norm_num) p₀).hasFDerivAt
  have hHline : HasDerivAt (fun r : ℝ ↦ H (p r))
      (fderiv ℝ H p₀ e) 0 :=
    hH.comp_hasDerivAt_of_eq 0 hp hpzero.symm
  have hendpointLine : HasDerivAt
      (fun r : ℝ ↦ shortStepEndpointEvaluation (Ccurve (p r)))
      (shortStepEndpointEvaluation D) 0 := by
    simpa only [Function.comp_def] using
      (shortStepEndpointEvaluation (E := E)).hasFDerivAt.comp_hasDerivAt
        0 hcurveLine
  have hHlineEq :
      (fun r : ℝ ↦ H (p r)) =
        (fun r : ℝ ↦ shortStepEndpointEvaluation (Ccurve (p r))) := by
    funext r
    simp [H, faceCorrectedFullStepEndpoint, p,
      globalFullStepEndpoint, Ccurve]
  rw [hHlineEq] at hHline
  have hreturnDirection : fderiv ℝ H p₀ e =
      shortStepEndpointEvaluation D :=
    hHline.unique hendpointLine
  calc
    fullStepReturnLinearization G hG hzero h₀ v =
        fderiv ℝ H p₀ e := by
      simp [fullStepReturnLinearization, H, p₀, e]
      congr 2
    _ = shortStepEndpointEvaluation D := hreturnDirection
    _ = shortStepEndpointEvaluation z := by rw [hDz]

/-- Any solution of the linearized Picard equation with equal initial and
final values is fixed by the nonlinear full-step return derivative. -/
theorem fullStepReturnLinearization_apply_eq_of_linearPicard
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ)
    (v : E) (z : C(UnitTime, E))
    (hlinear :
      (1 - h₀ • continuousCurveVolterra
          (fderiv ℝ (fun x : E ↦ G (0, x)) 0)) z =
        ContinuousMap.const UnitTime v)
    (hend : shortStepEndpointEvaluation z = v) :
    fullStepReturnLinearization G hG hzero h₀ v = v := by
  rw [fullStepReturnLinearization_apply_eq_endpoint_of_linearPicard
    G hG hzero h₀ v z hlinear]
  exact hend

end

end ProofProject
