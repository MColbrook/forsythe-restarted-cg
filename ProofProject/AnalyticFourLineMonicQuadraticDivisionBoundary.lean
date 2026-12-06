module

public import ProofProject.AnalyticFourLineHorizontalFaceDivisionReduction
public import ProofProject.AnalyticFourLineVariableQuadraticRemainder

@[expose] public section


/-!
# Exact analytic-division boundary for the four-line face

The explicit blow-up argument proves that an affine Weierstrass remainder
which vanishes on the variable-coefficient quadratic has zero coefficients.
Thus the sole remaining input is ordinary convergent monic-quadratic
division.  This file states that input for an arbitrary passive normed real
space and derives the normalized face-division law used by both the two-face
and one-face endpoint closures.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 4000000

variable {P : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Monic quadratic division with passive variables in a real normed space. Taking the passive space to be the real line gives the scalar case. -/
def AnalyticFourLineNormalizedPrimaryFaceDivisionLawFor
    (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] : Prop :=
  ∀ (f t : AnalyticFourLineHorizontalFaceSource (P := P) → ℝ),
    AnalyticAt ℝ f 0 →
    AnalyticAt ℝ t 0 →
    (∀ᶠ x in nhds 0,
      analyticFourLineHorizontalFacePrimaryGenerator x +
          t x * analyticFourLineHorizontalFaceOppositeGenerator x = 0 →
        f x = 0) →
    ∃ q : AnalyticFourLineHorizontalFaceSource (P := P) → ℝ,
      AnalyticAt ℝ q 0 ∧
      ∀ᶠ x in nhds 0,
        f x =
          (analyticFourLineHorizontalFacePrimaryGenerator x +
            t x * analyticFourLineHorizontalFaceOppositeGenerator x) * q x

/-- The exact remaining coefficient lemma: convergent analytic division by
the distinguished monic quadratic, with an affine remainder in `b`.

Mathlib's formal Weierstrass-preparation file concerns univariate formal
power series over an adic coefficient ring; no bridge to its multivariable
real-analytic germs is presently available in this project. -/
def AnalyticFourLineMonicQuadraticDivisionLawFor
    (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] : Prop :=
  ∀ (f t : AnalyticFourLineHorizontalFaceBase P × ℝ → ℝ),
    AnalyticAt ℝ f 0 →
    AnalyticAt ℝ t 0 →
    ∃ (q : AnalyticFourLineHorizontalFaceBase P × ℝ → ℝ)
      (r0 r1 : AnalyticFourLineHorizontalFaceBase P → ℝ),
      AnalyticAt ℝ q 0 ∧ AnalyticAt ℝ r0 0 ∧
        AnalyticAt ℝ r1 0 ∧
        ∀ᶠ x in nhds 0,
          f x = analyticFourLineVariableQuadratic t x * q x +
            r0 x.1 + x.2 * r1 x.1

@[simp]
theorem analyticFourLineVariableQuadratic_eq_faceGenerators
    (t : AnalyticFourLineHorizontalFaceSource (P := P) → ℝ)
    (x : AnalyticFourLineHorizontalFaceSource (P := P)) :
    analyticFourLineVariableQuadratic t x =
      analyticFourLineHorizontalFacePrimaryGenerator x +
        t x * analyticFourLineHorizontalFaceOppositeGenerator x := by
  simp [analyticFourLineVariableQuadratic,
    analyticFourLineHorizontalFacePrimaryGenerator,
    analyticFourLineHorizontalFaceOppositeGenerator]
  ring

/-- Monic quadratic division plus the compiled two-sheet rigidity theorem
gives the full normalized face-division law. -/
theorem analyticFourLineNormalizedPrimaryFaceDivisionLawFor_of_monicQuadratic
    [CompleteSpace P]
    (hdivision : AnalyticFourLineMonicQuadraticDivisionLawFor P) :
    AnalyticFourLineNormalizedPrimaryFaceDivisionLawFor P := by
  intro f t hf ht hzero
  obtain ⟨q, r0, r1, hq, hr0, hr1, hdecomp⟩ :=
    hdivision f t hf ht
  have hzeroQ : ∀ᶠ x in nhds 0,
      analyticFourLineVariableQuadratic t x = 0 → f x = 0 := by
    filter_upwards [hzero] with x hx
    intro hQ
    apply hx
    simpa only [analyticFourLineVariableQuadratic_eq_faceGenerators] using hQ
  have hremZero : ∀ᶠ x in nhds 0,
      analyticFourLineVariableQuadratic t x = 0 →
        r0 x.1 + x.2 * r1 x.1 = 0 := by
    filter_upwards [hzeroQ, hdecomp] with x hx hdx
    intro hQ
    have hfzero := hx hQ
    rw [hdx, hQ, zero_mul, zero_add] at hfzero
    exact hfzero
  obtain ⟨hr0zero, hr1zero⟩ :=
    eventually_affine_remainder_coefficients_zero_of_variableQuadratic_zero
      t r0 r1 ht hr0 hr1 hremZero
  have hfstT : Tendsto
      (fun x : AnalyticFourLineHorizontalFaceBase P × ℝ ↦ x.1)
      (nhds 0) (nhds 0) := by
    have hc : ContinuousAt
        (fun x : AnalyticFourLineHorizontalFaceBase P × ℝ ↦ x.1) 0 := by
      fun_prop
    simpa using hc.tendsto
  have hr0full := hfstT.eventually hr0zero
  have hr1full := hfstT.eventually hr1zero
  refine ⟨q, hq, ?_⟩
  filter_upwards [hdecomp, hr0full, hr1full] with x hx h0 h1
  have h0' : r0 x.1 = 0 := by simpa using h0
  have h1' : r1 x.1 = 0 := by simpa using h1
  rw [hx, h0', h1', mul_zero, add_zero]
  simpa only [add_zero] using
    congrArg (fun z : ℝ ↦ z * q x)
      (analyticFourLineVariableQuadratic_eq_faceGenerators t x)

/-- Scalar specialization of the quadratic division law. -/
theorem analyticFourLineNormalizedPrimaryFaceDivisionLaw_of_for_real
    (h : AnalyticFourLineNormalizedPrimaryFaceDivisionLawFor ℝ) :
    AnalyticFourLineNormalizedPrimaryFaceDivisionLaw := by
  exact h

/-- The sole monic-quadratic division input, specialized to the passive
real line used by the two-face chart, supplies the normalized law. -/
theorem analyticFourLineNormalizedPrimaryFaceDivisionLaw_of_monicQuadratic
    (hdivision : AnalyticFourLineMonicQuadraticDivisionLawFor ℝ) :
    AnalyticFourLineNormalizedPrimaryFaceDivisionLaw :=
  analyticFourLineNormalizedPrimaryFaceDivisionLaw_of_for_real
    (analyticFourLineNormalizedPrimaryFaceDivisionLawFor_of_monicQuadratic
      hdivision)

/-- Monic quadratic division gives the division law on the singular horizontal face. -/
theorem analyticFourLineHorizontalReducedFaceDivisionLaw_of_monicQuadratic
    (hdivision : AnalyticFourLineMonicQuadraticDivisionLawFor ℝ) :
    AnalyticFourLineHorizontalReducedFaceDivisionLaw :=
  analyticFourLineHorizontalReducedFaceDivisionLaw_of_normalizedPrimary
    (analyticFourLineNormalizedPrimaryFaceDivisionLaw_of_monicQuadratic
      hdivision)

/-- The scalar division law implies the specialization of the law with passive variables. -/
theorem analyticFourLineNormalizedPrimaryFaceDivisionLawFor_real_of_old
    (h : AnalyticFourLineNormalizedPrimaryFaceDivisionLaw) :
    AnalyticFourLineNormalizedPrimaryFaceDivisionLawFor ℝ := by
  exact h

/-- The division law for the one-face endpoint chart. -/
abbrev AnalyticFourLineNormalizedPrimaryFaceDivisionLawFin2 : Prop :=
  AnalyticFourLineNormalizedPrimaryFaceDivisionLawFor (Fin 2 → ℝ)

/-- The same sole monic-quadratic input proves the `Fin 2` passive-space
specialization. -/
theorem analyticFourLineNormalizedPrimaryFaceDivisionLawFin2_of_monicQuadratic
    (hdivision :
      AnalyticFourLineMonicQuadraticDivisionLawFor (Fin 2 → ℝ)) :
    AnalyticFourLineNormalizedPrimaryFaceDivisionLawFin2 :=
  analyticFourLineNormalizedPrimaryFaceDivisionLawFor_of_monicQuadratic
    hdivision

end

end ProofProject
