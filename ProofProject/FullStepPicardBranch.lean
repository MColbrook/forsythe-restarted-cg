module

public import ProofProject.ShortStepFlow
public import ProofProject.ContDiffGermExtension

@[expose] public section


/-!
# A global representative of the finite-time Picard branch

The unrestricted Volterra resolvent gives a local `C²` family of exact
Picard curves for every finite base time.  Later amplitude division is most
convenient with a globally smooth map, so this file chooses the local branch
and then globalizes its germ with a finite-dimensional bump.  The global
representative still satisfies the exact Picard equation near the base point.
-/

namespace ProofProject

noncomputable section

open Filter

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

/-- The local `C²` Picard branch supplied by the unrestricted Volterra
resolvent, packaged so its three defining properties can be reused together. -/
structure FullStepPicardLocalBranch
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ) where
  curve : ShortStepParameters E → C(UnitTime, E)
  curve_base : curve ((0, h₀), 0) = 0
  curve_contDiffAt : ContDiffAt ℝ 2 curve ((0, h₀), 0)
  residual_eventually :
    ∀ᶠ p in nhds (((0, h₀), 0) : ShortStepParameters E),
      parameterizedShortStepPicardResidualOfContinuous G hG.continuous
        (p, curve p) = 0

/-- Choose the local branch canonically by classical choice. -/
def fullStepPicardLocalBranch
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ) :
    FullStepPicardLocalBranch G hG hzero h₀ := by
  let hexists := exists_contDiff_fullStepPicard_solution G hG hzero h₀
  let curve := Classical.choose hexists
  have hspec := Classical.choose_spec hexists
  exact ⟨curve, hspec.1, hspec.2.1, hspec.2.2⟩

/-- When zero is an equilibrium for every parameter, the selected local
Picard branch with zero initial value is itself the zero curve.  This is a
local uniqueness consequence of the same curve-block inverse used to build
the branch; no small-time assumption is needed. -/
theorem fullStepPicardLocalBranch_zero_face_eventually
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ)
    (hface : ∀ mu : ℝ, G (mu, 0) = 0) :
    ∀ᶠ mh in nhds ((0, h₀) : ℝ × ℝ),
      (fullStepPicardLocalBranch G hG hzero h₀).curve (mh, 0) = 0 := by
  let R := parameterizedShortStepPicardResidualOfContinuous G hG.continuous
  let p₀ : ShortStepParameters E := ((0, h₀), 0)
  let branch := fullStepPicardLocalBranch G hG hzero h₀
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
      h₀ (hface 0)
  have hinv :
      (fderiv ℝ R (p₀, 0) ∘L
        ContinuousLinearMap.inr ℝ (ShortStepParameters E)
          C(UnitTime, E)).IsInvertible := by
    exact parameterizedShortStepPicardResidualOfContinuous_curve_fderiv_isInvertible_unrestricted
      G hG 0 h₀
  let psi := hRAt.implicitFunction (by norm_num) hinv
  have hunique :=
    hRAt.eventually_apply_eq_iff_implicitFunction (by norm_num) hinv
  let insert : ℝ × ℝ → ShortStepParameters E := fun mh ↦ (mh, 0)
  have hinsert : Tendsto insert (nhds ((0, h₀) : ℝ × ℝ)) (nhds p₀) := by
    dsimp only [insert, p₀]
    exact continuousAt_id.prodMk continuousAt_const
  have hcurveTendRaw : Tendsto (fun mh ↦ branch.curve (insert mh))
      (nhds ((0, h₀) : ℝ × ℝ)) (nhds (branch.curve p₀)) :=
    branch.curve_contDiffAt.continuousAt.tendsto.comp hinsert
  have hcurveTend : Tendsto (fun mh ↦ branch.curve (insert mh))
      (nhds ((0, h₀) : ℝ × ℝ)) (nhds 0) := by
    simpa only [branch, p₀,
      (fullStepPicardLocalBranch G hG hzero h₀).curve_base] using
      hcurveTendRaw
  have huniqueBranch :=
    (hinsert.prodMk_nhds hcurveTend).eventually hunique
  have huniqueZero :=
    (hinsert.prodMk_nhds tendsto_const_nhds).eventually hunique
  have hresidualBranch := hinsert.eventually branch.residual_eventually
  have hresidualZero : ∀ᶠ mh in nhds ((0, h₀) : ℝ × ℝ),
      R (insert mh, 0) = 0 := by
    filter_upwards [] with mh
    change parameterizedShortStepPicardResidualOfContinuous G hG.continuous
      (((mh, (0 : E)) : ShortStepParameters E), 0) = 0
    rw [parameterizedShortStepPicardResidualOfContinuous_slice]
    exact shortStepPicardResidualOfContinuous_zero
      (fun z : E ↦ G (mh.1, z))
      (hG.continuous.comp (continuous_const.prodMk continuous_id))
      mh.2 (hface mh.1)
  filter_upwards [huniqueBranch, huniqueZero, hresidualBranch,
    hresidualZero] with mh hbranchUnique hzeroUnique hbranchResidual hzeroResidual
  have hbranchEq : psi (insert mh) = branch.curve (insert mh) := by
    exact hbranchUnique.mp (by simpa [hRzero] using hbranchResidual)
  have hzeroEq : psi (insert mh) = 0 := by
    exact hzeroUnique.mp (by simpa [hRzero] using hzeroResidual)
  exact hbranchEq.symm.trans hzeroEq

/-- A global `C²` representative of the chosen local Picard-curve germ. -/
def fullStepPicardCurveGermExtension
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ) :
    ContDiffGermExtension 2
      (fullStepPicardLocalBranch G hG hzero h₀).curve
      (((0, h₀), 0) : ShortStepParameters E) :=
  Classical.choice <| exists_contDiffGermExtension
    (fullStepPicardLocalBranch G hG hzero h₀).curve_contDiffAt

/-- The globally defined Picard-curve representative used by shooting. -/
def globalFullStepPicardCurve
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ) :
    ShortStepParameters E → C(UnitTime, E) :=
  (fullStepPicardCurveGermExtension G hG hzero h₀).extension

theorem globalFullStepPicardCurve_contDiff
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ) :
    ContDiff ℝ 2 (globalFullStepPicardCurve G hG hzero h₀) :=
  (fullStepPicardCurveGermExtension G hG hzero h₀).contDiff_extension

theorem globalFullStepPicardCurve_eventuallyEq
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ) :
    globalFullStepPicardCurve G hG hzero h₀ =ᶠ[
      nhds (((0, h₀), 0) : ShortStepParameters E)]
      (fullStepPicardLocalBranch G hG hzero h₀).curve :=
  (fullStepPicardCurveGermExtension G hG hzero h₀).eventuallyEq

@[simp] theorem globalFullStepPicardCurve_base
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ) :
    globalFullStepPicardCurve G hG hzero h₀ ((0, h₀), 0) = 0 := by
  rw [(globalFullStepPicardCurve_eventuallyEq G hG hzero h₀).self_of_nhds]
  exact (fullStepPicardLocalBranch G hG hzero h₀).curve_base

/-- Near the base point, the global representative is still an exact zero
of the parameterized Picard residual. -/
theorem globalFullStepPicardCurve_residual_eventually
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ) :
    ∀ᶠ p in nhds (((0, h₀), 0) : ShortStepParameters E),
      parameterizedShortStepPicardResidualOfContinuous G hG.continuous
        (p, globalFullStepPicardCurve G hG hzero h₀ p) = 0 := by
  filter_upwards [globalFullStepPicardCurve_eventuallyEq G hG hzero h₀,
    (fullStepPicardLocalBranch G hG hzero h₀).residual_eventually]
      with p heq hresidual
  simpa [heq] using hresidual

/-- The global representative retains the zero-initial-value equilibrium
face on a neighbourhood of the base parameter and time. -/
theorem globalFullStepPicardCurve_zero_face_eventually
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ)
    (hface : ∀ mu : ℝ, G (mu, 0) = 0) :
    ∀ᶠ mh in nhds ((0, h₀) : ℝ × ℝ),
      globalFullStepPicardCurve G hG hzero h₀ (mh, 0) = 0 := by
  let insert : ℝ × ℝ → ShortStepParameters E := fun mh ↦ (mh, 0)
  have hinsert : Tendsto insert (nhds ((0, h₀) : ℝ × ℝ))
      (nhds (((0, h₀), 0) : ShortStepParameters E)) := by
    dsimp only [insert]
    exact continuousAt_id.prodMk continuousAt_const
  have heq := hinsert.eventually
    (globalFullStepPicardCurve_eventuallyEq G hG hzero h₀)
  have hlocal := fullStepPicardLocalBranch_zero_face_eventually
    G hG hzero h₀ hface
  filter_upwards [heq, hlocal] with mh heq hzeroLocal
  rw [heq, hzeroLocal]

/-- Endpoint of the global Picard representative. -/
def globalFullStepEndpoint
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ) :
    ShortStepParameters E → E := fun p ↦
  shortStepEndpointEvaluation
    (globalFullStepPicardCurve G hG hzero h₀ p)

theorem globalFullStepEndpoint_contDiff
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ) :
    ContDiff ℝ 2 (globalFullStepEndpoint G hG hzero h₀) := by
  exact shortStepEndpointEvaluation.contDiff.comp
    (globalFullStepPicardCurve_contDiff G hG hzero h₀)

@[simp] theorem globalFullStepEndpoint_base
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ) :
    globalFullStepEndpoint G hG hzero h₀ ((0, h₀), 0) = 0 := by
  simp [globalFullStepEndpoint]

end

end ProofProject
