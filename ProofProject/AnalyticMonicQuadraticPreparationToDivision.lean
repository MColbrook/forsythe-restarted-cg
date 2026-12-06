module

public import ProofProject.AnalyticFourLineFinFourTransport

@[expose] public section


/-!
# From analytic monic preparation to variable-quadratic division

This module isolates the elementary unit-cancellation step after analytic
preparation.  It is independent of how the prepared coefficients are
selected (the companion/implicit-function construction supplies the input
law in a separate module).
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 1000000

/-- Preparation boundary for a four-variable analytic germ whose
distinguished-axis restriction is the monic quadratic `b^2`. -/
def AnalyticFinFourMonicQuadraticPreparationLaw : Prop :=
  ∀ (g : (Fin 4 → ℝ) → ℝ),
    AnalyticAt ℝ g 0 →
    (∀ b : ℝ, g (finFourJoin 0 b) = b ^ 2) →
    ∃ (unit : (Fin 4 → ℝ) → ℝ)
      (a beta : (Fin 3 → ℝ) → ℝ),
      AnalyticAt ℝ unit 0 ∧ AnalyticAt ℝ a 0 ∧
        AnalyticAt ℝ beta 0 ∧ unit 0 = 1 ∧
        a 0 = 0 ∧ beta 0 = 0 ∧
        ∀ᶠ x in nhds (0 : Fin 4 → ℝ),
          g x = (x 3 ^ 2 - a (finFourBase x) * x 3 +
            beta (finFourBase x)) * unit x

/-- Analytic preparation and ordinary monic-quadratic division imply
division by the original variable-coefficient four-line quadratic. -/
theorem analyticFinFourVariableQuadraticDivisionLaw_of_preparation
    (hpreparation : AnalyticFinFourMonicQuadraticPreparationLaw) :
    AnalyticFinFourVariableQuadraticDivisionLaw := by
  intro f t hf ht
  let g : (Fin 4 → ℝ) → ℝ := fun x ↦
    x 3 ^ 2 - (x 1 + x 2) * x 3 + t x * x 1 * x 2
  have hx1 : AnalyticAt ℝ (fun x : Fin 4 → ℝ ↦ x 1) 0 :=
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 4 ↦ ℝ) (1 : Fin 4)).analyticAt 0
  have hx2 : AnalyticAt ℝ (fun x : Fin 4 → ℝ ↦ x 2) 0 :=
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 4 ↦ ℝ) (2 : Fin 4)).analyticAt 0
  have hx3 : AnalyticAt ℝ (fun x : Fin 4 → ℝ ↦ x 3) 0 :=
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 4 ↦ ℝ) (3 : Fin 4)).analyticAt 0
  have hg : AnalyticAt ℝ g 0 := by
    dsimp only [g]
    exact ((hx3.pow 2).sub ((hx1.add hx2).mul hx3)).add
      ((ht.mul hx1).mul hx2)
  have haxis : ∀ b : ℝ, g (finFourJoin 0 b) = b ^ 2 := by
    intro b
    simp [g, finFourJoin]
  obtain ⟨unit, a, beta, hunit, ha, hbeta, hunit0,
      ha0, hbeta0, hfactor⟩ :=
    hpreparation g hg haxis
  obtain ⟨qP, r0, r1, hqP, hr0, hr1, hdivideP⟩ :=
    exists_analyticAt_finFour_monicQuadratic_division
      hf ha hbeta ha0 hbeta0
  have hunitNe : unit 0 ≠ 0 := by
    rw [hunit0]
    exact one_ne_zero
  let q : (Fin 4 → ℝ) → ℝ :=
    fun x ↦ qP x * (unit x)⁻¹
  have hq : AnalyticAt ℝ q 0 := by
    dsimp only [q]
    exact hqP.mul (hunit.inv hunitNe)
  have hunitEventuallyNe : ∀ᶠ x in nhds (0 : Fin 4 → ℝ),
      unit x ≠ 0 :=
    hunit.continuousAt.eventually_ne hunitNe
  refine ⟨q, r0, r1, hq, hr0, hr1, ?_⟩
  filter_upwards [hdivideP, hfactor, hunitEventuallyNe] with
    x hx hgx hux
  change f x = g x * q x +
    r0 (finFourBase x) + x 3 * r1 (finFourBase x)
  rw [hx, hgx]
  dsimp only [q]
  field_simp [hux]

end

end ProofProject
