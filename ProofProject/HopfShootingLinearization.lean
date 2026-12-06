module

public import ProofProject.HopfShootingMap

@[expose] public section


/-!
# The exact finite-dimensional zero-amplitude shooting equation

Amplitude division turns the raw shooting map into a
finite-dimensional equation.  This module identifies its restriction to
zero amplitude at every shooting unknown, and consequently identifies the
unknown derivative used by the implicit-function theorem.
-/

namespace ProofProject

noncomputable section

variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

/-- State-to-endpoint derivative at an arbitrary parameter/period pair. -/
def fullStepReturnLinearizationAt
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ) (mh : ℝ × ℝ) : E →L[ℝ] E :=
  fderiv ℝ (faceCorrectedFullStepEndpoint G hG hzero h₀)
      ((mh, 0) : ShortStepParameters E) ∘L
    ContinuousLinearMap.inr ℝ (ℝ × ℝ) E

@[simp] theorem fullStepReturnLinearizationAt_base
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ) :
    fullStepReturnLinearizationAt G hG hzero h₀ (0, h₀) =
      fullStepReturnLinearization G hG hzero h₀ := rfl

/-- The return linearization varies `C¹` with parameter and period. -/
theorem fullStepReturnLinearizationAt_contDiff
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ) :
    ContDiff ℝ 1 (fullStepReturnLinearizationAt G hG hzero h₀) := by
  let H := faceCorrectedFullStepEndpoint G hG hzero h₀
  have hH : ContDiff ℝ 2 H :=
    faceCorrectedFullStepEndpoint_contDiff G hG hzero h₀
  have hfd : ContDiff ℝ 1 (fderiv ℝ H) :=
    hH.fderiv_right (m := 1) (by norm_num)
  have hinsert : ContDiff ℝ 1
      (fun mh : ℝ × ℝ ↦ ((mh, 0) : ShortStepParameters E)) := by
    fun_prop
  have hpre : ContDiff ℝ 1
      (fun mh : ℝ × ℝ ↦ fderiv ℝ H ((mh, 0) : ShortStepParameters E)) :=
    hfd.comp hinsert
  have hpost : ContDiff ℝ 1
      (fun _mh : ℝ × ℝ ↦ ContinuousLinearMap.inr ℝ (ℝ × ℝ) E) :=
    contDiff_const
  unfold fullStepReturnLinearizationAt
  simpa only [H] using hpre.clm_comp hpost

/-- The two parameter columns of the zero-amplitude shooting derivative:
differentiate the state return linearization and then apply it to the chosen
Hopf direction. -/
def fullStepReturnParameterLinearization
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ) (v : E) :
    (ℝ × ℝ) →L[ℝ] E :=
  (fderiv ℝ (fullStepReturnLinearizationAt G hG hzero h₀) (0, h₀)).flip v

/-- The exact finite-dimensional equation obtained by restricting the
amplitude-divided shooting map to amplitude zero. -/
def hopfShootingZeroAmplitudeEquation
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ)
    (v : E) (ℓ₁ ℓ₂ : E →L[ℝ] ℝ)
    (u : HopfShootingUnknown E) : HopfShootingTarget E :=
  let w := v + u.2
  (fullStepReturnLinearizationAt G hG hzero h₀ u.1 w - w,
    (ℓ₁ u.2, ℓ₂ u.2))

/-- The raw amplitude-direction derivative is exactly the explicit
zero-amplitude shooting equation. -/
theorem hopfShootingRaw_amplitude_fderiv
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ)
    (v : E) (ℓ₁ ℓ₂ : E →L[ℝ] ℝ)
    (u : HopfShootingUnknown E) :
    fderiv ℝ (hopfShootingRaw G hG hzero h₀ v ℓ₁ ℓ₂) (u, 0) (0, 1) =
      hopfShootingZeroAmplitudeEquation G hG hzero h₀ v ℓ₁ ℓ₂ u := by
  let H := faceCorrectedFullStepEndpoint G hG hzero h₀
  let p₀ : ShortStepParameters E := (u.1, 0)
  let w : E := v + u.2
  let p : ℝ → ShortStepParameters E := fun r ↦ (u.1, r • w)
  have hstate : HasDerivAt (fun r : ℝ ↦ r • w) w 0 := by
    simpa using ((hasDerivAt_id (x := (0 : ℝ))).smul_const w)
  have hp : HasDerivAt p (((0, 0), w) : ShortStepParameters E) 0 := by
    have hmh : HasDerivAt (fun _r : ℝ ↦ u.1) 0 0 :=
      hasDerivAt_const (x := (0 : ℝ)) (c := u.1)
    convert hmh.prodMk hstate using 1 <;> simp [p]
  have hpzero : p 0 = p₀ := by simp [p, p₀]
  have hH : HasFDerivAt H (fderiv ℝ H p₀) p₀ :=
    ((faceCorrectedFullStepEndpoint_contDiff G hG hzero h₀).differentiable
      (by norm_num) p₀).hasFDerivAt
  have hendpoint : HasDerivAt (fun r : ℝ ↦ H (p r))
      (fderiv ℝ H p₀ (((0, 0), w) : ShortStepParameters E)) 0 :=
    hH.comp_hasDerivAt_of_eq 0 hp hpzero.symm
  have hdefect : HasDerivAt (fun r : ℝ ↦ H (p r) - r • w)
      (fderiv ℝ H p₀ (((0, 0), w) : ShortStepParameters E) - w) 0 :=
    hendpoint.sub hstate
  have hgauge₁ : HasDerivAt (fun r : ℝ ↦ r * ℓ₁ u.2) (ℓ₁ u.2) 0 := by
    simpa using (hasDerivAt_id (x := (0 : ℝ))).mul_const (ℓ₁ u.2)
  have hgauge₂ : HasDerivAt (fun r : ℝ ↦ r * ℓ₂ u.2) (ℓ₂ u.2) 0 := by
    simpa using (hasDerivAt_id (x := (0 : ℝ))).mul_const (ℓ₂ u.2)
  have hgauge : HasDerivAt
      (fun r : ℝ ↦ (r * ℓ₁ u.2, r * ℓ₂ u.2))
      (ℓ₁ u.2, ℓ₂ u.2) 0 :=
    hgauge₁.prodMk hgauge₂
  have hcalc : HasDerivAt
      (fun r : ℝ ↦ hopfShootingRaw G hG hzero h₀ v ℓ₁ ℓ₂ (u, r))
      (hopfShootingZeroAmplitudeEquation G hG hzero h₀ v ℓ₁ ℓ₂ u) 0 := by
    have hpair := hdefect.prodMk hgauge
    convert hpair using 1 <;>
      simp [H, p, p₀, w, hopfShootingRaw,
        hopfShootingPicardParameters, hopfShootingInitial,
        hopfShootingZeroAmplitudeEquation,
        fullStepReturnLinearizationAt]
    congr 1
  have hur : HasDerivAt (fun r : ℝ ↦ (u, r))
      ((0, 1) : HopfShootingUnknown E × ℝ) 0 :=
    (hasDerivAt_const (x := (0 : ℝ)) (c := u)).prodMk
      (hasDerivAt_id (x := (0 : ℝ)))
  have hraw : HasFDerivAt
      (hopfShootingRaw G hG hzero h₀ v ℓ₁ ℓ₂)
      (fderiv ℝ (hopfShootingRaw G hG hzero h₀ v ℓ₁ ℓ₂) (u, 0))
      (u, 0) :=
    ((hopfShootingRaw_contDiff G hG hzero h₀ v ℓ₁ ℓ₂).differentiable
      (by norm_num) (u, 0)).hasFDerivAt
  exact (hraw.comp_hasDerivAt 0 hur).unique hcalc

/-- The implicit-function derivative is the ordinary derivative of the
explicit finite-dimensional zero-amplitude equation. -/
theorem amplitudeDividedEquation_hopfShooting_unknown_fderiv
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ)
    (v : E) (ℓ₁ ℓ₂ : E →L[ℝ] ℝ)
    (u : HopfShootingUnknown E) :
    fderiv ℝ
        (amplitudeDividedEquation
          (hopfShootingRaw G hG hzero h₀ v ℓ₁ ℓ₂)) (0, u) ∘L
        ContinuousLinearMap.inr ℝ ℝ (HopfShootingUnknown E) =
      fderiv ℝ
        (hopfShootingZeroAmplitudeEquation G hG hzero h₀ v ℓ₁ ℓ₂) u := by
  rw [amplitudeDividedEquation_unknown_fderiv_at_zero
    (hopfShootingRaw G hG hzero h₀ v ℓ₁ ℓ₂)
    (hopfShootingRaw_contDiff G hG hzero h₀ v ℓ₁ ℓ₂) u]
  congr 1
  funext x
  exact hopfShootingRaw_amplitude_fderiv G hG hzero h₀ v ℓ₁ ℓ₂ x

/-- Pointwise block formula for the finite-dimensional shooting derivative
at the Hopf base.  The parameter/period columns are isolated in
`fullStepReturnParameterLinearization`; the state block is `R-I`, and the
last two rows are exactly the gauges. -/
theorem fderiv_hopfShootingZeroAmplitudeEquation_base_apply
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ)
    (v : E) (ℓ₁ ℓ₂ : E →L[ℝ] ℝ)
    (du : HopfShootingUnknown E) :
    fderiv ℝ
        (hopfShootingZeroAmplitudeEquation G hG hzero h₀ v ℓ₁ ℓ₂)
        (((0, h₀), 0) : HopfShootingUnknown E) du =
      (fullStepReturnParameterLinearization G hG hzero h₀ v du.1 +
          (fullStepReturnLinearization G hG hzero h₀ - 1) du.2,
        (ℓ₁ du.2, ℓ₂ du.2)) := by
  let R := fullStepReturnLinearizationAt G hG hzero h₀
  let base : HopfShootingUnknown E := ((0, h₀), 0)
  let fstL : HopfShootingUnknown E →L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearMap.fst ℝ (ℝ × ℝ) E
  let sndL : HopfShootingUnknown E →L[ℝ] E :=
    ContinuousLinearMap.snd ℝ (ℝ × ℝ) E
  have hR : DifferentiableAt ℝ R (0, h₀) :=
    (fullStepReturnLinearizationAt_contDiff G hG hzero h₀).differentiable
      (by norm_num) (0, h₀)
  have hfst : HasFDerivAt (fun x : HopfShootingUnknown E ↦ x.1)
      fstL base := by
    exact hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun x : HopfShootingUnknown E ↦ x.2)
      sndL base := by
    exact hasFDerivAt_snd
  have hc : HasFDerivAt (fun x : HopfShootingUnknown E ↦ R x.1)
      ((fderiv ℝ R (0, h₀)).comp fstL) base := by
    exact hR.hasFDerivAt.comp base hfst
  have hw : HasFDerivAt (fun x : HopfShootingUnknown E ↦ v + x.2)
      sndL base := by
    exact hsnd.const_add v
  have happ : HasFDerivAt
      (fun x : HopfShootingUnknown E ↦ R x.1 (v + x.2))
      ((R (0, h₀)).comp sndL +
        ((fderiv ℝ R (0, h₀)).comp fstL).flip v) base := by
    simpa [base] using hc.clm_apply hw
  have hdefect : HasFDerivAt
      (fun x : HopfShootingUnknown E ↦
        R x.1 (v + x.2) - (v + x.2))
      ((R (0, h₀)).comp sndL +
          ((fderiv ℝ R (0, h₀)).comp fstL).flip v - sndL) base := by
    exact happ.sub hw
  have hgauge₁ : HasFDerivAt
      (fun x : HopfShootingUnknown E ↦ ℓ₁ x.2) (ℓ₁.comp sndL) base := by
    exact ℓ₁.hasFDerivAt.comp base hsnd
  have hgauge₂ : HasFDerivAt
      (fun x : HopfShootingUnknown E ↦ ℓ₂ x.2) (ℓ₂.comp sndL) base := by
    exact ℓ₂.hasFDerivAt.comp base hsnd
  have hpair : HasFDerivAt
      (hopfShootingZeroAmplitudeEquation G hG hzero h₀ v ℓ₁ ℓ₂)
      (((R (0, h₀)).comp sndL +
            ((fderiv ℝ R (0, h₀)).comp fstL).flip v - sndL).prod
        ((ℓ₁.comp sndL).prod (ℓ₂.comp sndL))) base := by
    change HasFDerivAt
      (fun x : HopfShootingUnknown E ↦
        (R x.1 (v + x.2) - (v + x.2), (ℓ₁ x.2, ℓ₂ x.2)))
      (((R (0, h₀)).comp sndL +
            ((fderiv ℝ R (0, h₀)).comp fstL).flip v - sndL).prod
        ((ℓ₁.comp sndL).prod (ℓ₂.comp sndL))) base
    exact hdefect.prodMk (hgauge₁.prodMk hgauge₂)
  have hfd := congrArg
    (fun L : HopfShootingUnknown E →L[ℝ] HopfShootingTarget E ↦ L du)
    hpair.fderiv
  simpa [R, base, fstL, sndL, fullStepReturnParameterLinearization,
    sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hfd

end

end ProofProject
