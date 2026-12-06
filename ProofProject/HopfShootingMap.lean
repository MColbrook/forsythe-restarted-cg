module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import ProofProject.FullStepPicardBranch
public import ProofProject.AmplitudeDividedImplicitZero

@[expose] public section


/-!
# A finite-dimensional amplitude-divided shooting map

For a centered parameterized vector field, a prescribed small amplitude `r`
is inserted into the initial state as `r • (v + y)`.  The unknowns are the
field parameter, the period, and the correction `y`.  Two linear gauges remove
the real Hopf plane.  Every component of the raw equation has the exact factor
`r`, including at zero amplitude.
-/

namespace ProofProject

noncomputable section

open Filter

variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

/-- Unknowns `(parameter, period, state correction)` for shooting. -/
abbrev HopfShootingUnknown (E : Type) := (ℝ × ℝ) × E

/-- Return defect together with two real gauge equations. -/
abbrev HopfShootingTarget (E : Type) := E × (ℝ × ℝ)

/-- Initial state with prescribed scalar amplitude. -/
def hopfShootingInitial (v : E)
    (ur : HopfShootingUnknown E × ℝ) : E :=
  ur.2 • (v + ur.1.2)

/-- Insert shooting unknowns into the Picard parameter tuple. -/
def hopfShootingPicardParameters (v : E)
    (ur : HopfShootingUnknown E × ℝ) : ShortStepParameters E :=
  (ur.1.1, hopfShootingInitial v ur)

/-- Subtract the globally chosen zero-initial-state face.  This makes the
zero-state identity global without changing the actual endpoint germ. -/
def faceCorrectedFullStepEndpoint
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ)
    (p : ShortStepParameters E) : E :=
  globalFullStepEndpoint G hG hzero h₀ p -
    globalFullStepEndpoint G hG hzero h₀ (p.1, 0)

/-- State-to-endpoint derivative of one full base period. -/
def fullStepReturnLinearization
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ) : E →L[ℝ] E :=
  fderiv ℝ (faceCorrectedFullStepEndpoint G hG hzero h₀)
      (((0, h₀), 0) : ShortStepParameters E) ∘L
    ContinuousLinearMap.inr ℝ (ℝ × ℝ) E

theorem faceCorrectedFullStepEndpoint_contDiff
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ) :
    ContDiff ℝ 2 (faceCorrectedFullStepEndpoint G hG hzero h₀) := by
  have hfaceArg : ContDiff ℝ 2
      (fun p : ShortStepParameters E ↦ (p.1, (0 : E))) := by
    fun_prop
  exact (globalFullStepEndpoint_contDiff G hG hzero h₀).sub
    ((globalFullStepEndpoint_contDiff G hG hzero h₀).comp hfaceArg)

@[simp] theorem faceCorrectedFullStepEndpoint_zero
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ) (mh : ℝ × ℝ) :
    faceCorrectedFullStepEndpoint G hG hzero h₀ (mh, 0) = 0 := by
  simp [faceCorrectedFullStepEndpoint]

/-- The raw finite-dimensional shooting equation before amplitude division. -/
def hopfShootingRaw
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ)
    (v : E) (ℓ₁ ℓ₂ : E →L[ℝ] ℝ)
    (ur : HopfShootingUnknown E × ℝ) : HopfShootingTarget E :=
  let initial := hopfShootingInitial v ur
  let p := hopfShootingPicardParameters v ur
  (faceCorrectedFullStepEndpoint G hG hzero h₀ p - initial,
    (ur.2 * ℓ₁ ur.1.2, ur.2 * ℓ₂ ur.1.2))

theorem hopfShootingRaw_contDiff
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ)
    (v : E) (ℓ₁ ℓ₂ : E →L[ℝ] ℝ) :
    ContDiff ℝ 2 (hopfShootingRaw G hG hzero h₀ v ℓ₁ ℓ₂) := by
  have hp : ContDiff ℝ 2
      (hopfShootingPicardParameters v :
        HopfShootingUnknown E × ℝ → ShortStepParameters E) := by
    unfold hopfShootingPicardParameters hopfShootingInitial
    fun_prop
  have hinitial : ContDiff ℝ 2
      (hopfShootingInitial v : HopfShootingUnknown E × ℝ → E) := by
    unfold hopfShootingInitial
    fun_prop
  have hendpoint : ContDiff ℝ 2
      (fun ur : HopfShootingUnknown E × ℝ ↦
        faceCorrectedFullStepEndpoint G hG hzero h₀
          (hopfShootingPicardParameters v ur)) :=
    (faceCorrectedFullStepEndpoint_contDiff G hG hzero h₀).comp hp
  have hgauge₁ : ContDiff ℝ 2
      (fun ur : HopfShootingUnknown E × ℝ ↦ ur.2 * ℓ₁ ur.1.2) := by
    fun_prop
  have hgauge₂ : ContDiff ℝ 2
      (fun ur : HopfShootingUnknown E × ℝ ↦ ur.2 * ℓ₂ ur.1.2) := by
    fun_prop
  exact (hendpoint.sub hinitial).prodMk (hgauge₁.prodMk hgauge₂)

/-- The whole raw equation vanishes identically on the zero-amplitude face. -/
@[simp] theorem hopfShootingRaw_zeroAmplitude
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ)
    (v : E) (ℓ₁ ℓ₂ : E →L[ℝ] ℝ)
    (u : HopfShootingUnknown E) :
    hopfShootingRaw G hG hzero h₀ v ℓ₁ ℓ₂ (u, 0) = 0 := by
  simp [hopfShootingRaw, hopfShootingPicardParameters,
    hopfShootingInitial]

/-- The zero-amplitude divided equation is exactly the linear full-period
return defect of the chosen Hopf direction; both gauges vanish there. -/
theorem amplitudeDividedEquation_hopfShooting_base
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ)
    (v : E) (ℓ₁ ℓ₂ : E →L[ℝ] ℝ) :
    amplitudeDividedEquation
        (hopfShootingRaw G hG hzero h₀ v ℓ₁ ℓ₂)
        (0, (((0, h₀), 0) : HopfShootingUnknown E)) =
      (fullStepReturnLinearization G hG hzero h₀ v - v, (0, 0)) := by
  rw [amplitudeDividedEquation_zero]
  let u₀ : HopfShootingUnknown E := ((0, h₀), 0)
  let base : HopfShootingUnknown E × ℝ := (u₀, 0)
  let p₀ : ShortStepParameters E := ((0, h₀), 0)
  let H := faceCorrectedFullStepEndpoint G hG hzero h₀
  let p : ℝ → ShortStepParameters E := fun r ↦ ((0, h₀), r • v)
  have hstate : HasDerivAt (fun r : ℝ ↦ r • v) v 0 := by
    simpa using ((hasDerivAt_id (x := (0 : ℝ))).smul_const v)
  have hp : HasDerivAt p (((0, 0), v) : ShortStepParameters E) 0 := by
    have hmh : HasDerivAt (fun _r : ℝ ↦ ((0, h₀) : ℝ × ℝ)) 0 0 :=
      hasDerivAt_const (x := (0 : ℝ)) (c := ((0, h₀) : ℝ × ℝ))
    convert hmh.prodMk hstate using 1 <;> simp [p]
  have hH : HasFDerivAt H (fderiv ℝ H p₀) p₀ :=
    ((faceCorrectedFullStepEndpoint_contDiff G hG hzero h₀).differentiable
      (by norm_num) p₀).hasFDerivAt
  have hpzero : p 0 = p₀ := by simp [p, p₀]
  have hendpoint : HasDerivAt (fun r : ℝ ↦ H (p r))
      (fderiv ℝ H p₀ (((0, 0), v) : ShortStepParameters E)) 0 :=
    hH.comp_hasDerivAt_of_eq 0 hp hpzero.symm
  have hdefect : HasDerivAt (fun r : ℝ ↦ H (p r) - r • v)
      (fderiv ℝ H p₀ (((0, 0), v) : ShortStepParameters E) - v) 0 :=
    hendpoint.sub hstate
  have hgauge : HasDerivAt (fun _r : ℝ ↦ ((0, 0) : ℝ × ℝ)) 0 0 :=
    hasDerivAt_const (x := (0 : ℝ)) (c := ((0, 0) : ℝ × ℝ))
  have hcalc : HasDerivAt
      (fun r : ℝ ↦ hopfShootingRaw G hG hzero h₀ v ℓ₁ ℓ₂ (u₀, r))
      (fullStepReturnLinearization G hG hzero h₀ v - v, (0, 0)) 0 := by
    have hpair := hdefect.prodMk hgauge
    convert hpair using 1 <;>
      simp [u₀, p, H, hopfShootingRaw, hopfShootingPicardParameters,
        hopfShootingInitial, fullStepReturnLinearization, p₀]
    all_goals congr 1
  have hur : HasDerivAt (fun r : ℝ ↦ (u₀, r))
      ((0, 1) : HopfShootingUnknown E × ℝ) 0 := by
    exact (hasDerivAt_const (x := (0 : ℝ)) (c := u₀)).prodMk
      (hasDerivAt_id (x := (0 : ℝ)))
  have hraw : HasFDerivAt
      (hopfShootingRaw G hG hzero h₀ v ℓ₁ ℓ₂)
      (fderiv ℝ (hopfShootingRaw G hG hzero h₀ v ℓ₁ ℓ₂) base)
      base :=
    ((hopfShootingRaw_contDiff G hG hzero h₀ v ℓ₁ ℓ₂).differentiable
      (by norm_num) base).hasFDerivAt
  have hchain := hraw.comp_hasDerivAt 0 hur
  simpa only [base] using hchain.unique hcalc

/-- Near the shooting base, a zero of the raw equation is an exact periodic
Picard curve for the original (uncorrected) vector field. -/
theorem hopfShootingRaw_zero_eventually_exact_periodic
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ)
    (hface : ∀ mu : ℝ, G (mu, 0) = 0)
    (v : E) (ℓ₁ ℓ₂ : E →L[ℝ] ℝ) :
    ∀ᶠ ur in nhds
        (((((0, h₀), (0 : E)) : HopfShootingUnknown E), 0)),
      hopfShootingRaw G hG hzero h₀ v ℓ₁ ℓ₂ ur = 0 →
        parameterizedShortStepPicardResidualOfContinuous G hG.continuous
          (hopfShootingPicardParameters v ur,
            globalFullStepPicardCurve G hG hzero h₀
              (hopfShootingPicardParameters v ur)) = 0 ∧
        shortStepEndpointEvaluation
            (globalFullStepPicardCurve G hG hzero h₀
              (hopfShootingPicardParameters v ur)) =
          hopfShootingInitial v ur := by
  let base : HopfShootingUnknown E × ℝ := ((((0, h₀), 0)), 0)
  have hp : Tendsto (hopfShootingPicardParameters v)
      (nhds base)
      (nhds (((0, h₀), 0) : ShortStepParameters E)) := by
    have hcontinuous : Continuous (hopfShootingPicardParameters v :
        HopfShootingUnknown E × ℝ → ShortStepParameters E) := by
      unfold hopfShootingPicardParameters hopfShootingInitial
      fun_prop
    have hpoint : hopfShootingPicardParameters v base =
        (((0, h₀), 0) : ShortStepParameters E) := by
      simp [base, hopfShootingPicardParameters, hopfShootingInitial]
    rw [← hpoint]
    exact hcontinuous.continuousAt
  have hmh : Tendsto (fun ur : HopfShootingUnknown E × ℝ ↦ ur.1.1)
      (nhds base) (nhds ((0, h₀) : ℝ × ℝ)) := by
    have hcontinuous : Continuous
        (fun ur : HopfShootingUnknown E × ℝ ↦ ur.1.1) :=
      continuous_fst.comp continuous_fst
    have hpoint : base.1.1 = ((0, h₀) : ℝ × ℝ) := by simp [base]
    rw [← hpoint]
    exact hcontinuous.continuousAt
  have hresidual := hp.eventually
    (globalFullStepPicardCurve_residual_eventually G hG hzero h₀)
  have hzeroFace := hmh.eventually
    (globalFullStepPicardCurve_zero_face_eventually G hG hzero h₀ hface)
  filter_upwards [hresidual, hzeroFace] with ur hresidual hzeroFace hraw
  refine ⟨hresidual, ?_⟩
  have hfirst := congrArg Prod.fst hraw
  change faceCorrectedFullStepEndpoint G hG hzero h₀
        (hopfShootingPicardParameters v ur) - hopfShootingInitial v ur = 0
    at hfirst
  have hcorrected : faceCorrectedFullStepEndpoint G hG hzero h₀
      (hopfShootingPicardParameters v ur) =
      globalFullStepEndpoint G hG hzero h₀
        (hopfShootingPicardParameters v ur) := by
    have hzeroEndpoint : globalFullStepEndpoint G hG hzero h₀
        (ur.1.1, (0 : E)) = 0 := by
      simp [globalFullStepEndpoint, hzeroFace]
    simp only [faceCorrectedFullStepEndpoint]
    rw [show (hopfShootingPicardParameters v ur).1 = ur.1.1 by rfl,
      hzeroEndpoint, sub_zero]
  rw [hcorrected] at hfirst
  exact sub_eq_zero.mp hfirst

/-- Once the amplitude-divided shooting derivative is invertible, arbitrarily
small positive amplitudes give exact periodic Picard curves.  Thus all
remaining Hopf work is finite-dimensional: identify the divided base equation
and certify this one derivative inverse. -/
theorem exists_exact_periodic_picard_of_hopfShooting_invertible
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ)
    (hface : ∀ mu : ℝ, G (mu, 0) = 0)
    (v : E) (ℓ₁ ℓ₂ : E →L[ℝ] ℝ)
    (hbase : amplitudeDividedEquation
        (hopfShootingRaw G hG hzero h₀ v ℓ₁ ℓ₂)
        (0, (((0, h₀), 0) : HopfShootingUnknown E)) = 0)
    (hinv :
      (fderiv ℝ (amplitudeDividedEquation
          (hopfShootingRaw G hG hzero h₀ v ℓ₁ ℓ₂))
          (0, (((0, h₀), 0) : HopfShootingUnknown E)) ∘L
        ContinuousLinearMap.inr ℝ ℝ
          (HopfShootingUnknown E)).IsInvertible)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, ∃ u : HopfShootingUnknown E,
      0 < r ∧ r < ε ∧
      hopfShootingRaw G hG hzero h₀ v ℓ₁ ℓ₂ (u, r) = 0 ∧
      parameterizedShortStepPicardResidualOfContinuous G hG.continuous
        (hopfShootingPicardParameters v (u, r),
          globalFullStepPicardCurve G hG hzero h₀
            (hopfShootingPicardParameters v (u, r))) = 0 ∧
      shortStepEndpointEvaluation
          (globalFullStepPicardCurve G hG hzero h₀
            (hopfShootingPicardParameters v (u, r))) =
        hopfShootingInitial v (u, r) := by
  let raw := hopfShootingRaw G hG hzero h₀ v ℓ₁ ℓ₂
  let base : HopfShootingUnknown E × ℝ := ((((0, h₀), 0)), 0)
  let S : Set (HopfShootingUnknown E × ℝ) :=
    {ur | raw ur = 0 →
      parameterizedShortStepPicardResidualOfContinuous G hG.continuous
        (hopfShootingPicardParameters v ur,
          globalFullStepPicardCurve G hG hzero h₀
            (hopfShootingPicardParameters v ur)) = 0 ∧
      shortStepEndpointEvaluation
          (globalFullStepPicardCurve G hG hzero h₀
            (hopfShootingPicardParameters v ur)) =
        hopfShootingInitial v ur}
  have hS : S ∈ nhds base := by
    change ∀ᶠ ur in nhds base, raw ur = 0 →
      parameterizedShortStepPicardResidualOfContinuous G hG.continuous
        (hopfShootingPicardParameters v ur,
          globalFullStepPicardCurve G hG hzero h₀
            (hopfShootingPicardParameters v ur)) = 0 ∧
      shortStepEndpointEvaluation
          (globalFullStepPicardCurve G hG hzero h₀
            (hopfShootingPicardParameters v ur)) =
        hopfShootingInitial v ur
    simpa only [raw, base] using
      hopfShootingRaw_zero_eventually_exact_periodic
        G hG hzero h₀ hface v ℓ₁ ℓ₂
  obtain ⟨r, u, hrpos, hrlt, hrmem, hrzero⟩ :=
    exists_nonzero_implicit_raw_zero_of_amplitude_division_mem
      (hopfShootingRaw_contDiff G hG hzero h₀ v ℓ₁ ℓ₂)
      (hopfShootingRaw_zeroAmplitude G hG hzero h₀ v ℓ₁ ℓ₂)
      hbase hinv hS hε
  have hexact := hrmem hrzero
  exact ⟨r, u, hrpos, hrlt, hrzero, hexact.1, hexact.2⟩

end

end ProofProject
