module

public import ProofProject.FullStepReturnLinearization

@[expose] public section


/-!
# Linearization of a full-step Picard profile along a parameter curve

At the zero-state equilibrium face, variation of the field parameter and of
the physical duration contributes nothing to first order unless the initial
state also varies.  Consequently, along any differentiable parameter curve
whose initial-state derivative is `v`, the derivative of the selected Picard
profile is the unique solution of the constant-coefficient linear Picard
equation with initial value `v`.
-/

namespace ProofProject

noncomputable section

open Filter

variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

/-- Linearize the selected full-step Picard curve along an arbitrary
differentiable parameter path through the equilibrium face.  Only the
initial-state component of the path derivative appears in the resulting
linear Picard equation. -/
theorem globalFullStepPicardCurve_comp_hasDerivAt_of_linearPicard
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ)
    (hface : ∀ mu : ℝ, G (mu, 0) = 0)
    (p : ℝ → ShortStepParameters E) (emh : ℝ × ℝ) (v : E)
    (hp : HasDerivAt p (emh, v) 0)
    (hp₀ : p 0 = (((0, h₀), 0) : ShortStepParameters E))
    (z : C(UnitTime, E))
    (hlinear :
      (1 - h₀ • continuousCurveVolterra
          (fderiv ℝ (fun x : E ↦ G (0, x)) 0)) z =
        ContinuousMap.const UnitTime v) :
    HasDerivAt
      (fun r : ℝ ↦ globalFullStepPicardCurve G hG hzero h₀ (p r)) z 0 := by
  let R := parameterizedShortStepPicardResidualOfContinuous G hG.continuous
  let Ccurve := globalFullStepPicardCurve G hG hzero h₀
  let p₀ : ShortStepParameters E := ((0, h₀), 0)
  let e : ShortStepParameters E := (emh, v)
  let D : C(UnitTime, E) := fderiv ℝ Ccurve p₀ e
  let B : C(UnitTime, E) →L[ℝ] C(UnitTime, E) :=
    1 - h₀ • continuousCurveVolterra
      (fderiv ℝ (fun x : E ↦ G (0, x)) 0)
  have hCcurve : HasFDerivAt Ccurve (fderiv ℝ Ccurve p₀) p₀ :=
    ((globalFullStepPicardCurve_contDiff G hG hzero h₀).differentiable
      (by norm_num) p₀).hasFDerivAt
  have hcurveLine : HasDerivAt (fun r : ℝ ↦ Ccurve (p r)) D 0 := by
    simpa only [Function.comp_def, D, e, p₀] using
      hCcurve.comp_hasDerivAt_of_eq 0 hp hp₀.symm
  have hpair : HasDerivAt (fun r : ℝ ↦ (p r, Ccurve (p r))) (e, D) 0 := by
    simpa only [e] using hp.prodMk hcurveLine
  have hR : HasFDerivAt R (fderiv ℝ R (p₀, 0)) (p₀, 0) :=
    ((parameterizedShortStepPicardResidualOfContinuous_contDiff_two G hG).differentiable
      (by norm_num) (p₀, 0)).hasFDerivAt
  have hresidualChain : HasDerivAt
      (fun r : ℝ ↦ R (p r, Ccurve (p r)))
      (fderiv ℝ R (p₀, 0) (e, D)) 0 :=
    hR.comp_hasDerivAt_of_eq 0 hpair (by
      rw [hp₀]
      simp [p₀, Ccurve])
  have hpTend : Tendsto p (nhds 0) (nhds p₀) := by
    change Tendsto p (nhds 0)
      (nhds ((((0 : ℝ), h₀), (0 : E)) : ShortStepParameters E))
    rw [← hp₀]
    exact hp.continuousAt
  have hresidualEventually :
      (fun r : ℝ ↦ R (p r, Ccurve (p r))) =ᶠ[nhds 0]
        (fun _r : ℝ ↦ (0 : C(UnitTime, E))) := by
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
      (fun r : ℝ ↦ (p r, (0 : C(UnitTime, E)))) (e, 0) 0 := by
    simpa only [e] using hp.prodMk
      (hasDerivAt_const (x := (0 : ℝ))
        (c := (0 : C(UnitTime, E))))
  have hparameterChain : HasDerivAt
      (fun r : ℝ ↦ R (p r, (0 : C(UnitTime, E))))
      (fderiv ℝ R (p₀, 0) (e, 0)) 0 :=
    hR.comp_hasDerivAt_of_eq 0 hpairZero (by rw [hp₀])
  have hinitial : HasDerivAt (fun r : ℝ ↦ (p r).2) v 0 := by
    let sndCLM : ShortStepParameters E →L[ℝ] E :=
      ContinuousLinearMap.snd ℝ (ℝ × ℝ) E
    have hs : HasDerivAt (fun r : ℝ ↦ sndCLM (p r))
        (sndCLM (emh, v)) 0 :=
      sndCLM.hasFDerivAt.comp_hasDerivAt 0 hp
    change HasDerivAt (fun r : ℝ ↦ sndCLM (p r))
      (sndCLM (emh, v)) 0
    exact hs
  let constCLM : E →L[ℝ] C(UnitTime, E) :=
    ContinuousLinearMap.const ℝ UnitTime
  have hconstLine : HasDerivAt
      (fun r : ℝ ↦ -(constCLM (p r).2)) (-(constCLM v)) 0 := by
    exact (constCLM.hasFDerivAt.comp_hasDerivAt 0 hinitial).neg
  have hparameterEq :
      (fun r : ℝ ↦ R (p r, (0 : C(UnitTime, E)))) =
        (fun r : ℝ ↦ -(constCLM (p r).2)) := by
    funext r
    have hfieldZero :
        shortStepCurveFieldOfContinuous G hG.continuous
          ((p r).1.1, (0 : C(UnitTime, E))) = 0 := by
      ext s
      simp [shortStepCurveFieldOfContinuous_apply, hface]
    ext t
    simp [R, constCLM, hfieldZero,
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
  have hinv : B.IsInvertible :=
    one_sub_smul_continuousCurveVolterra_isInvertible
      (fderiv ℝ (fun x : E ↦ G (0, x)) 0) h₀
  have hDz : D = z := hinv.injective (hBD.trans hBz.symm)
  simpa only [Ccurve, hDz] using hcurveLine

end

end ProofProject
