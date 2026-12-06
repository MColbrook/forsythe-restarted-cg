module

public import ProofProject.ShortStepPicard
public import Mathlib.Analysis.Calculus.ImplicitContDiff

@[expose] public section


/-!
# A smooth local short-step flow

The curve-space Picard residual has an invertible curve block at the zero
equilibrium when the normalized time step is short.  The product implicit-
function theorem therefore supplies a `C²` family of exact integral curves,
jointly in the vector-field parameter, step length, and initial state.
-/

namespace ProofProject

noncomputable section

open Filter

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A smooth local family of exact Picard curves around a short zero-
equilibrium step. -/
theorem exists_contDiff_shortStepPicard_solution
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ)
    (hshort : |h₀| * ‖fderiv ℝ (fun z : E ↦ G (0, z)) 0‖ < 1) :
    ∃ curve : ShortStepParameters E → C(UnitTime, E),
      curve ((0, h₀), 0) = 0 ∧
      ContDiffAt ℝ 2 curve ((0, h₀), 0) ∧
      ∀ᶠ p in nhds (((0, h₀), 0) : ShortStepParameters E),
        parameterizedShortStepPicardResidualOfContinuous G hG.continuous
          (p, curve p) = 0 := by
  let R := parameterizedShortStepPicardResidualOfContinuous G hG.continuous
  let p₀ : ShortStepParameters E := ((0, h₀), 0)
  have hR : ContDiff ℝ 2 R :=
    parameterizedShortStepPicardResidualOfContinuous_contDiff_two G hG
  have hRAt : ContDiffAt ℝ 2 R (p₀, 0) := hR.contDiffAt
  have hRzero : R (p₀, 0) = 0 := by
    change parameterizedShortStepPicardResidualOfContinuous G hG.continuous
      ((((0, h₀), (0 : E)) : ShortStepParameters E), 0) = 0
    rw [parameterizedShortStepPicardResidualOfContinuous_slice]
    exact shortStepPicardResidualOfContinuous_zero
      (fun z : E ↦ G (0, z))
      (hG.continuous.comp (continuous_const.prodMk continuous_id))
      h₀ hzero
  have hinv :
      (fderiv ℝ R (p₀, 0) ∘L
        ContinuousLinearMap.inr ℝ (ShortStepParameters E) C(UnitTime, E)).IsInvertible := by
    exact parameterizedShortStepPicardResidualOfContinuous_curve_fderiv_isInvertible
      G hG 0 h₀ hshort
  let curve := hRAt.implicitFunction (by norm_num) hinv
  refine ⟨curve, hRAt.implicitFunction_apply_self (by norm_num) hinv,
    hRAt.contDiffAt_implicitFunction (by norm_num) hinv, ?_⟩
  have hbranch := hRAt.eventually_apply_implicitFunction (by norm_num) hinv
  simpa [curve, hRzero] using hbranch

/-- A `C²` local family of exact Picard curves exists around the zero
equilibrium for every finite step length.  The Volterra factorial estimate
removes the short-step hypothesis entirely. -/
theorem exists_contDiff_fullStepPicard_solution
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ) :
    ∃ curve : ShortStepParameters E → C(UnitTime, E),
      curve ((0, h₀), 0) = 0 ∧
      ContDiffAt ℝ 2 curve ((0, h₀), 0) ∧
      ∀ᶠ p in nhds (((0, h₀), 0) : ShortStepParameters E),
        parameterizedShortStepPicardResidualOfContinuous G hG.continuous
          (p, curve p) = 0 := by
  let R := parameterizedShortStepPicardResidualOfContinuous G hG.continuous
  let p₀ : ShortStepParameters E := ((0, h₀), 0)
  have hR : ContDiff ℝ 2 R :=
    parameterizedShortStepPicardResidualOfContinuous_contDiff_two G hG
  have hRAt : ContDiffAt ℝ 2 R (p₀, 0) := hR.contDiffAt
  have hRzero : R (p₀, 0) = 0 := by
    change parameterizedShortStepPicardResidualOfContinuous G hG.continuous
      ((((0, h₀), (0 : E)) : ShortStepParameters E), 0) = 0
    rw [parameterizedShortStepPicardResidualOfContinuous_slice]
    exact shortStepPicardResidualOfContinuous_zero
      (fun z : E ↦ G (0, z))
      (hG.continuous.comp (continuous_const.prodMk continuous_id))
      h₀ hzero
  have hinv :
      (fderiv ℝ R (p₀, 0) ∘L
        ContinuousLinearMap.inr ℝ (ShortStepParameters E) C(UnitTime, E)).IsInvertible := by
    exact parameterizedShortStepPicardResidualOfContinuous_curve_fderiv_isInvertible_unrestricted
      G hG 0 h₀
  let curve := hRAt.implicitFunction (by norm_num) hinv
  refine ⟨curve, hRAt.implicitFunction_apply_self (by norm_num) hinv,
    hRAt.contDiffAt_implicitFunction (by norm_num) hinv, ?_⟩
  have hbranch := hRAt.eventually_apply_implicitFunction (by norm_num) hinv
  simpa [curve, hRzero] using hbranch

/-- Evaluation of a short Picard curve at normalized time one. -/
def shortStepEndpointEvaluation : C(UnitTime, E) →L[ℝ] E :=
  ContinuousMap.evalCLM ℝ (⟨1, by constructor <;> norm_num⟩ : UnitTime)

@[simp]
theorem shortStepEndpointEvaluation_apply (x : C(UnitTime, E)) :
    shortStepEndpointEvaluation x = x ⟨1, by constructor <;> norm_num⟩ :=
  rfl

/-- The endpoint selected from any local Picard branch retains its local
`C²` dependence on all finite-dimensional inputs. -/
theorem ContDiffAt.shortStepEndpoint
    {curve : ShortStepParameters E → C(UnitTime, E)}
    {p : ShortStepParameters E} (hcurve : ContDiffAt ℝ 2 curve p) :
    ContDiffAt ℝ 2 (fun q ↦ shortStepEndpointEvaluation (curve q)) p :=
  (shortStepEndpointEvaluation (E := E)).contDiff.contDiffAt.comp p hcurve

end

end ProofProject
