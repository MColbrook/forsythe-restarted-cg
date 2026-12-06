module

public import ProofProject.FullStepReturnLinearization
public import ProofProject.HopfShootingLinearization
public import ProofProject.LinearPicardExplicitModes
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section


/-!
# Linear flows as Banach-algebra exponentials

The Volterra presentation used by the nonlinear Picard branch agrees with
the ordinary exponential of its constant state linearisation.  Recording
this equality makes differentiation in the period and the Hopf parameter a
finite-dimensional Banach-algebra calculation.
-/

namespace ProofProject

noncomputable section

open NormedSpace
open Filter

variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

/-- The exact constant-coefficient linear flow at real time `T`. -/
def linearFlowExponential (A : E →L[ℝ] E) (T : ℝ) : E →L[ℝ] E :=
  NormedSpace.exp (T • A)

/-- The exponential orbit through `v`, parametrized on ordinary real time. -/
def linearFlowExponentialRealCurve
    (A : E →L[ℝ] E) (T : ℝ) (v : E) (t : ℝ) : E :=
  linearFlowExponential A (T * t) v

/-- The exponential orbit solves `x' = T A x`. -/
theorem linearFlowExponentialRealCurve_hasDerivAt
    (A : E →L[ℝ] E) (T : ℝ) (v : E) (t : ℝ) :
    HasDerivAt (linearFlowExponentialRealCurve A T v)
      (T • A (linearFlowExponentialRealCurve A T v t)) t := by
  change HasDerivAt
    (fun s : ℝ ↦ NormedSpace.exp ((T * s) • A) v)
    (T • A (NormedSpace.exp ((T * t) • A) v)) t
  let ev : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E v
  have harg : HasDerivAt (fun s : ℝ ↦ T * s) T t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul T
  have hexp : HasDerivAt
      (fun s : ℝ ↦ NormedSpace.exp (s • A))
      (A * NormedSpace.exp ((T * t) • A)) (T * t) :=
    hasDerivAt_exp_smul_const' A (T * t)
  have hcomp := hexp.scomp t harg
  have hev := ev.hasFDerivAt.comp_hasDerivAt t hcomp
  simpa [linearFlowExponentialRealCurve, linearFlowExponential, ev,
    Function.comp_def, mul_apply_eq_comp] using hev

/-- Continuity of the exponential orbit. -/
theorem continuous_linearFlowExponentialRealCurve
    (A : E →L[ℝ] E) (T : ℝ) (v : E) :
    Continuous (linearFlowExponentialRealCurve A T v) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact (linearFlowExponentialRealCurve_hasDerivAt A T v t).continuousAt

/-- The exponential orbit restricted to normalized unit time. -/
def linearFlowExponentialUnitTimeCurve
    (A : E →L[ℝ] E) (T : ℝ) (v : E) : C(UnitTime, E) :=
  unitTimeCurveOfRealCurve (linearFlowExponentialRealCurve A T v)
    (continuous_linearFlowExponentialRealCurve A T v)

@[simp] theorem linearFlowExponentialUnitTimeCurve_apply
    (A : E →L[ℝ] E) (T : ℝ) (v : E) (t : UnitTime) :
    linearFlowExponentialUnitTimeCurve A T v t =
      linearFlowExponential A (T * t.1) v :=
  rfl

/-- The exponential orbit is the exact solution of the linear Picard
equation with initial value `v`. -/
theorem linearFlowExponentialUnitTimeCurve_linearPicard
    (A : E →L[ℝ] E) (T : ℝ) (v : E) :
    (1 - T • continuousCurveVolterra A)
        (linearFlowExponentialUnitTimeCurve A T v) =
      ContinuousMap.const UnitTime v := by
  exact unitTimeCurveOfRealCurve_linearPicard A T
    (linearFlowExponentialRealCurve A T v)
    (continuous_linearFlowExponentialRealCurve A T v) v
    (linearFlowExponentialRealCurve_hasDerivAt A T v) (by
      simp [linearFlowExponentialRealCurve, linearFlowExponential])

/-- Endpoint of the exponential orbit. -/
theorem linearFlowExponentialUnitTimeCurve_endpoint
    (A : E →L[ℝ] E) (T : ℝ) (v : E) :
    shortStepEndpointEvaluation
        (linearFlowExponentialUnitTimeCurve A T v) =
      linearFlowExponential A T v := by
  rw [shortStepEndpointEvaluation_apply]
  simp [linearFlowExponentialUnitTimeCurve,
    linearFlowExponentialRealCurve]

/-- The return derivative of the nonlinear Picard branch is exactly the
Banach-algebra exponential of the state Jacobian. -/
theorem fullStepReturnLinearization_eq_linearFlowExponential
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (T : ℝ) :
    fullStepReturnLinearization G hG hzero T =
      linearFlowExponential
        (fderiv ℝ (fun x : E ↦ G (0, x)) 0) T := by
  ext v
  rw [fullStepReturnLinearization_apply_eq_endpoint_of_linearPicard
    G hG hzero T v
    (linearFlowExponentialUnitTimeCurve
      (fderiv ℝ (fun x : E ↦ G (0, x)) 0) T v)]
  · exact linearFlowExponentialUnitTimeCurve_endpoint _ T v
  · exact linearFlowExponentialUnitTimeCurve_linearPicard _ T v

/-- Pointwise version for the parameter/period-dependent return map.  The
two local hypotheses say that the globally extended Picard branch is still
the zero-state solution and still satisfies its defining residual near the
specified parameter. -/
theorem fullStepReturnLinearizationAt_apply_eq_endpoint_of_linearPicard
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ mu T : ℝ)
    (hmuZero : G (mu, 0) = 0)
    (hcurveZero :
      globalFullStepPicardCurve G hG hzero h₀ ((mu, T), 0) = 0)
    (hresidual :
      ∀ᶠ p in nhds (((mu, T), 0) : ShortStepParameters E),
        parameterizedShortStepPicardResidualOfContinuous G hG.continuous
          (p, globalFullStepPicardCurve G hG hzero h₀ p) = 0)
    (v : E) (z : C(UnitTime, E))
    (hlinear :
      (1 - T • continuousCurveVolterra
          (fderiv ℝ (fun x : E ↦ G (mu, x)) 0)) z =
        ContinuousMap.const UnitTime v) :
    fullStepReturnLinearizationAt G hG hzero h₀ (mu, T) v =
      shortStepEndpointEvaluation z := by
  let R := parameterizedShortStepPicardResidualOfContinuous G hG.continuous
  let Ccurve := globalFullStepPicardCurve G hG hzero h₀
  let p₀ : ShortStepParameters E := ((mu, T), 0)
  let e : ShortStepParameters E := ((0, 0), v)
  let p : ℝ → ShortStepParameters E := fun r ↦ ((mu, T), r • v)
  let D : C(UnitTime, E) := fderiv ℝ Ccurve p₀ e
  let B : C(UnitTime, E) →L[ℝ] C(UnitTime, E) :=
    1 - T • continuousCurveVolterra
      (fderiv ℝ (fun x : E ↦ G (mu, x)) 0)
  have hstate : HasDerivAt (fun r : ℝ ↦ r • v) v 0 := by
    simpa using ((hasDerivAt_id (x := (0 : ℝ))).smul_const v)
  have hp : HasDerivAt p e 0 := by
    have hmh : HasDerivAt (fun _r : ℝ ↦ ((mu, T) : ℝ × ℝ)) 0 0 :=
      hasDerivAt_const (x := (0 : ℝ)) (c := ((mu, T) : ℝ × ℝ))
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
      simpa [p₀, Ccurve] using hcurveZero.symm)
  have hpTend : Tendsto p (nhds 0) (nhds p₀) := by
    rw [← hpzero]
    exact hp.continuousAt
  have hresidualEventually :
      (fun r : ℝ ↦ R (p r, Ccurve (p r))) =ᶠ[nhds 0]
        (fun _r : ℝ ↦ (0 : C(UnitTime, E))) := by
    filter_upwards [hpTend.eventually hresidual] with r hr
    exact hr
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
          ((mu : ℝ), (0 : C(UnitTime, E))) = 0 := by
      ext s
      simp [shortStepCurveFieldOfContinuous_apply, hmuZero]
    ext t
    simp [R, p, constCLM, hfieldZero,
      parameterizedShortStepPicardResidualOfContinuous,
      continuousCurvePrimitive_apply]
  rw [hparameterEq] at hparameterChain
  have hparameterValue :
      fderiv ℝ R (p₀, 0) (e, 0) = -(constCLM v) :=
    hparameterChain.unique hconstLine
  have hblock := parameterizedShortStepPicardResidualOfContinuous_curve_fderiv
    G hG mu T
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
        have happ := congrArg
          (fun L : C(UnitTime, E) →L[ℝ] C(UnitTime, E) ↦ L D) hblock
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
      (fderiv ℝ (fun x : E ↦ G (mu, x)) 0) T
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
      globalFullStepEndpoint, Ccurve, hcurveZero]
  rw [hHlineEq] at hHline
  have hreturnDirection : fderiv ℝ H p₀ e =
      shortStepEndpointEvaluation D :=
    hHline.unique hendpointLine
  calc
    fullStepReturnLinearizationAt G hG hzero h₀ (mu, T) v =
        fderiv ℝ H p₀ e := by
      simp [fullStepReturnLinearizationAt, H, p₀, e]
      congr 2
    _ = shortStepEndpointEvaluation D := hreturnDirection
    _ = shortStepEndpointEvaluation z := by rw [hDz]

/-- On a whole neighbourhood of the shooting base, the parameter/period
return linearisation is the exponential of the corresponding state
Jacobian.  Consequently their Fréchet derivatives at the base agree. -/
theorem fullStepReturnLinearizationAt_eventuallyEq_linearFlowExponential
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ)
    (hface : ∀ mu : ℝ, G (mu, 0) = 0) :
    fullStepReturnLinearizationAt G hG hzero h₀ =ᶠ[
      nhds ((0, h₀) : ℝ × ℝ)]
      (fun mh : ℝ × ℝ ↦
        linearFlowExponential
          (fderiv ℝ (fun x : E ↦ G (mh.1, x)) 0) mh.2) := by
  let insert : ℝ × ℝ → ShortStepParameters E :=
    fun mh ↦ (mh, (0 : E))
  have hinsert : Tendsto insert
      (nhds ((0, h₀) : ℝ × ℝ))
      (nhds (((0, h₀), 0) : ShortStepParameters E)) := by
    exact continuousAt_id.prodMk continuousAt_const
  have hcurveZero :=
    globalFullStepPicardCurve_zero_face_eventually
      G hG hzero h₀ hface
  have hresidualBase :=
    globalFullStepPicardCurve_residual_eventually G hG hzero h₀
  have hresidualAt : ∀ᶠ mh in nhds ((0, h₀) : ℝ × ℝ),
      ∀ᶠ p in nhds (insert mh),
        parameterizedShortStepPicardResidualOfContinuous G hG.continuous
          (p, globalFullStepPicardCurve G hG hzero h₀ p) = 0 :=
    hinsert.eventually hresidualBase.eventually_nhds
  filter_upwards [hcurveZero, hresidualAt] with mh hcurve hresidual
  ext v
  let A : E →L[ℝ] E := fderiv ℝ (fun x : E ↦ G (mh.1, x)) 0
  calc
    fullStepReturnLinearizationAt G hG hzero h₀ mh v =
        shortStepEndpointEvaluation
          (linearFlowExponentialUnitTimeCurve A mh.2 v) := by
      apply fullStepReturnLinearizationAt_apply_eq_endpoint_of_linearPicard
        G hG hzero h₀ mh.1 mh.2 (hface mh.1) hcurve
          (by simpa only [insert] using hresidual) v
      exact linearFlowExponentialUnitTimeCurve_linearPicard A mh.2 v
    _ = linearFlowExponential A mh.2 v :=
      linearFlowExponentialUnitTimeCurve_endpoint A mh.2 v

/-- The derivative used for the two shooting columns can therefore be
computed from the finite-dimensional exponential family. -/
theorem fderiv_fullStepReturnLinearizationAt_eq_exponential
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ)
    (hface : ∀ mu : ℝ, G (mu, 0) = 0) :
    fderiv ℝ (fullStepReturnLinearizationAt G hG hzero h₀) (0, h₀) =
      fderiv ℝ
        (fun mh : ℝ × ℝ ↦
          linearFlowExponential
            (fderiv ℝ (fun x : E ↦ G (mh.1, x)) 0) mh.2)
        (0, h₀) := by
  exact Filter.EventuallyEq.fderiv_eq
    (fullStepReturnLinearizationAt_eventuallyEq_linearFlowExponential
      G hG hzero h₀ hface)

/-- The period-direction derivative of the return linearisation. -/
theorem fderiv_fullStepReturnLinearizationAt_period
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ)
    (hface : ∀ mu : ℝ, G (mu, 0) = 0) (dh : ℝ) :
    fderiv ℝ (fullStepReturnLinearizationAt G hG hzero h₀) (0, h₀)
        ((0, dh) : ℝ × ℝ) =
      dh •
        ((fderiv ℝ (fun x : E ↦ G (0, x)) 0) *
          linearFlowExponential
            (fderiv ℝ (fun x : E ↦ G (0, x)) 0) h₀) := by
  let A : E →L[ℝ] E := fderiv ℝ (fun x : E ↦ G (0, x)) 0
  let F : ℝ × ℝ → (E →L[ℝ] E) := fun mh ↦
    linearFlowExponential
      (fderiv ℝ (fun x : E ↦ G (mh.1, x)) 0) mh.2
  let q : ℝ → ℝ × ℝ := fun s ↦ (0, h₀ + s * dh)
  have heq := fullStepReturnLinearizationAt_eventuallyEq_linearFlowExponential
    G hG hzero h₀ hface
  have hRdiff : DifferentiableAt ℝ
      (fullStepReturnLinearizationAt G hG hzero h₀) (0, h₀) :=
    (fullStepReturnLinearizationAt_contDiff G hG hzero h₀).differentiable
      (by norm_num) (0, h₀)
  have hFdiff : DifferentiableAt ℝ F (0, h₀) := by
    apply hRdiff.congr_of_eventuallyEq
    simpa only [F] using heq.symm
  have hscalar : HasDerivAt (fun s : ℝ ↦ h₀ + s * dh) dh 0 := by
    simpa only [id_eq, one_mul] using
      ((hasDerivAt_id (x := (0 : ℝ))).mul_const dh).const_add h₀
  have hq : HasDerivAt q ((0, dh) : ℝ × ℝ) 0 := by
    exact (hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ))).prodMk hscalar
  have hchain : HasDerivAt (fun s : ℝ ↦ F (q s))
      (fderiv ℝ F (0, h₀) ((0, dh) : ℝ × ℝ)) 0 := by
    simpa only [Function.comp_def] using
      hFdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hq (by simp [q])
  have hexp : HasDerivAt
      (fun s : ℝ ↦ NormedSpace.exp ((h₀ + s * dh) • A))
      (dh • (A * NormedSpace.exp (h₀ • A))) 0 := by
    simpa only [Function.comp_def] using
      (hasDerivAt_exp_smul_const' A h₀).scomp_of_eq 0 hscalar (by simp)
  have hchain' : HasDerivAt (fun s : ℝ ↦ F (q s))
      (dh • (A * linearFlowExponential A h₀)) 0 := by
    simpa [F, q, A, linearFlowExponential] using hexp
  have hFderiv : fderiv ℝ F (0, h₀) ((0, dh) : ℝ × ℝ) =
      dh • (A * linearFlowExponential A h₀) :=
    hchain.unique hchain'
  rw [fderiv_fullStepReturnLinearizationAt_eq_exponential
    G hG hzero h₀ hface]
  simpa only [F, A] using hFderiv

/-- Pointwise form of the period column used by the Hopf shooting block. -/
theorem fullStepReturnParameterLinearization_period_apply
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ)
    (hface : ∀ mu : ℝ, G (mu, 0) = 0)
    (v : E) (dh : ℝ) :
    fullStepReturnParameterLinearization G hG hzero h₀ v (0, dh) =
      dh •
        (fderiv ℝ (fun x : E ↦ G (0, x)) 0)
          (linearFlowExponential
            (fderiv ℝ (fun x : E ↦ G (0, x)) 0) h₀ v) := by
  rw [show fullStepReturnParameterLinearization G hG hzero h₀ v (0, dh) =
      fderiv ℝ (fullStepReturnLinearizationAt G hG hzero h₀) (0, h₀)
        ((0, dh) : ℝ × ℝ) v by rfl,
    fderiv_fullStepReturnLinearizationAt_period G hG hzero h₀ hface dh]
  simp [mul_apply_eq_comp]

end

end ProofProject
