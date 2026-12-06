module

public import ProofProject.SixNodeSignedEndpointParameterizedChart
public import ProofProject.SmoothHadamardDivision
public import ProofProject.SixNodeQuadraticRoots
public import ProofProject.FiniteChristoffelDarboux

@[expose] public section


/-!
# Actual roots in the signed-endpoint weight chart

This module evaluates the current and two-block returned recovered
quadratics directly on the polynomial signed-amplitude reconstruction. It
then applies exact smooth Hadamard division to the labelled root increments
at either support face.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped BigOperators

set_option maxHeartbeats 2400000

/-- Boundary-regular fixed-sheet data still give an exact two-block fixed
weight.  Positivity is unnecessary: the fixed factor identity makes both
cubic evaluations have nonzero product at every node, while the two energy
denominators are explicit hypotheses. -/
theorem threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    threeStepWeightReturn lam w = w := by
  obtain ⟨hHnext, -, -⟩ :=
    sixNode_explicit_fixedSheet_base_coordinates_of_regular
      hlam hdet henergy hdetNext henergyNext hfixed
  funext i
  have hprod := sixNode_product_at_nodes_of_fixedSheet hfixed i
  unfold threeStepWeightReturn
  change (w i * threeStepWeightEval lam w (lam i) ^ 2 /
      threeStepWeightEnergy lam w *
        threeStepWeightEval lam (threeStepWeightMap lam w) (lam i) ^ 2 /
      threeStepWeightEnergy lam (threeStepWeightMap lam w)) = w i
  rw [hHnext]
  simp only [← sixNodeCanonicalCubic_eval] at hprod ⊢
  field_simp [henergy]
  calc
    w i * (sixNodeCanonicalCubic lam w).eval (lam i) ^ 2 *
          (sixNodeCanonicalCubic lam
            (threeStepWeightMap lam w)).eval (lam i) ^ 2 =
        w i * ((sixNodeCanonicalCubic lam w).eval (lam i) *
          (sixNodeCanonicalCubic lam
            (threeStepWeightMap lam w)).eval (lam i)) ^ 2 := by ring
    _ = w i * threeStepWeightEnergy lam w ^ 2 := by rw [hprod]

/-- Current recovered-quadratic coefficients in the raw signed chart. -/
def sixNodeSignedEndpointCurrentQuadraticCoefficients
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : SixNodeSignedEndpointWeightChartSpace gamma beta) : Fin 2 → ℝ :=
  sixNodeExplicitRecoveredQuadraticCoefficients lam
    (sixNodeSignedEndpointWeight base gamma beta pivot p)

/-- Two-block returned recovered-quadratic coefficients in the raw
signed chart. -/
def sixNodeSignedEndpointReturnedQuadraticCoefficients
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : SixNodeSignedEndpointWeightChartSpace gamma beta) : Fin 2 → ℝ :=
  sixNodeExplicitRecoveredQuadraticCoefficients lam
    (threeStepWeightReturn lam
      (sixNodeSignedEndpointWeight base gamma beta pivot p))

/-- Current lower labelled root in the signed chart. -/
def sixNodeSignedEndpointCurrentLowerRoot
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : SixNodeSignedEndpointWeightChartSpace gamma beta) : ℝ :=
  sixNodeLowerRootOfCoefficients
    (sixNodeSignedEndpointCurrentQuadraticCoefficients
      lam base gamma beta pivot p)

/-- Returned lower labelled root in the signed chart. -/
def sixNodeSignedEndpointReturnedLowerRoot
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : SixNodeSignedEndpointWeightChartSpace gamma beta) : ℝ :=
  sixNodeLowerRootOfCoefficients
    (sixNodeSignedEndpointReturnedQuadraticCoefficients
      lam base gamma beta pivot p)

/-- Current upper labelled root in the signed chart. -/
def sixNodeSignedEndpointCurrentUpperRoot
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : SixNodeSignedEndpointWeightChartSpace gamma beta) : ℝ :=
  sixNodeUpperRootOfCoefficients
    (sixNodeSignedEndpointCurrentQuadraticCoefficients
      lam base gamma beta pivot p)

/-- Returned upper labelled root in the signed chart. -/
def sixNodeSignedEndpointReturnedUpperRoot
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : SixNodeSignedEndpointWeightChartSpace gamma beta) : ℝ :=
  sixNodeUpperRootOfCoefficients
    (sixNodeSignedEndpointReturnedQuadraticCoefficients
      lam base gamma beta pivot p)

/-- The current coefficient curve is `C^∞` at the signed-chart origin. -/
theorem contDiffAt_sixNodeSignedEndpointCurrentQuadraticCoefficients
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0) :
    ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointCurrentQuadraticCoefficients
        lam base gamma beta pivot)
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) := by
  rw [contDiffAt_pi]
  intro j
  have houter := contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff
    hlam hdet henergy j
  have hinner : ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointWeight base gamma beta pivot)
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) :=
    (contDiff_sixNodeSignedEndpointWeight
      base gamma beta pivot).contDiffAt
  have houterAt : ContDiffAt ℝ ⊤
      (fun w : Fin 6 → ℝ ↦
        (sixNodeExplicitRecoveredQuadratic lam w).coeff (j : ℕ))
      (sixNodeSignedEndpointWeight base gamma beta pivot
        (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    simpa using houter
  simpa only [Function.comp_def,
    sixNodeSignedEndpointCurrentQuadraticCoefficients,
    sixNodeExplicitRecoveredQuadraticCoefficients] using
      houterAt.comp (sixNodeSignedEndpointWeightChartOrigin gamma beta) hinner

/-- The returned coefficient curve is `C^∞` at the signed-chart origin. -/
theorem contDiffAt_sixNodeSignedEndpointReturnedQuadraticCoefficients
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointReturnedQuadraticCoefficients
        lam base gamma beta pivot)
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) := by
  rw [contDiffAt_pi]
  intro j
  have hreturn :=
    contDiffAt_threeStepWeightReturn_sixNodeSignedEndpointWeight
      lam base gamma beta pivot hdet henergy hdetNext henergyNext
  have hfixedReturn :=
    threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
      hlam hdet henergy hdetNext henergyNext hfixed
  have houter := contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff
    hlam hdet henergy j
  have houterAt : ContDiffAt ℝ ⊤
      (fun w : Fin 6 → ℝ ↦
        (sixNodeExplicitRecoveredQuadratic lam w).coeff (j : ℕ))
      (threeStepWeightReturn lam
        (sixNodeSignedEndpointWeight base gamma beta pivot
          (sixNodeSignedEndpointWeightChartOrigin gamma beta))) := by
    simpa [hfixedReturn] using houter
  simpa only [Function.comp_def,
    sixNodeSignedEndpointReturnedQuadraticCoefficients,
    sixNodeExplicitRecoveredQuadraticCoefficients] using
      houterAt.comp (sixNodeSignedEndpointWeightChartOrigin gamma beta)
        hreturn

/-! ## Labelled roots at the zero section -/

/-- The current recovered quadratic has the two omitted spectral nodes as
its exact roots at the zero section. -/
theorem sixNodeSignedEndpointCurrentQuadraticCoefficients_origin
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    sixNodeSignedEndpointCurrentQuadraticCoefficients
        lam base gamma beta pivot
        (sixNodeSignedEndpointWeightChartOrigin gamma beta) 0 =
          lam gamma * lam beta ∧
    sixNodeSignedEndpointCurrentQuadraticCoefficients
        lam base gamma beta pivot
        (sixNodeSignedEndpointWeightChartOrigin gamma beta) 1 =
          -(lam gamma + lam beta) := by
  have hK := sixNodeExplicitRecoveredQuadratic_eq_two_zero_nodes_of_regular
    hlam hdet henergy hgb hbaseGamma hbaseBeta
  constructor
  · simp only [sixNodeSignedEndpointCurrentQuadraticCoefficients,
      sixNodeSignedEndpointWeight_origin,
      sixNodeExplicitRecoveredQuadraticCoefficients]
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero _ _
  · simp only [sixNodeSignedEndpointCurrentQuadraticCoefficients,
      sixNodeSignedEndpointWeight_origin,
      sixNodeExplicitRecoveredQuadraticCoefficients]
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one _ _

/-- The returned recovered quadratic is the same factored quadratic
at the fixed zero-section base. -/
theorem sixNodeSignedEndpointReturnedQuadraticCoefficients_origin
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    sixNodeSignedEndpointReturnedQuadraticCoefficients
        lam base gamma beta pivot
        (sixNodeSignedEndpointWeightChartOrigin gamma beta) 0 =
          lam gamma * lam beta ∧
    sixNodeSignedEndpointReturnedQuadraticCoefficients
        lam base gamma beta pivot
        (sixNodeSignedEndpointWeightChartOrigin gamma beta) 1 =
          -(lam gamma + lam beta) := by
  have hreturn := threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
    hlam hdet henergy hdetNext henergyNext hfixed
  simpa only [sixNodeSignedEndpointReturnedQuadraticCoefficients,
    sixNodeSignedEndpointCurrentQuadraticCoefficients,
    sixNodeSignedEndpointWeight_origin, hreturn] using
      sixNodeSignedEndpointCurrentQuadraticCoefficients_origin
        (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta

/-- Exact current discriminant at the zero section. -/
theorem sixNodeSignedEndpointCurrentQuadraticDiscriminant_origin
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    sixNodeQuadraticDiscriminant
        (sixNodeSignedEndpointCurrentQuadraticCoefficients
          lam base gamma beta pivot
          (sixNodeSignedEndpointWeightChartOrigin gamma beta)) =
      (lam beta - lam gamma) ^ 2 := by
  obtain ⟨h0, h1⟩ :=
    sixNodeSignedEndpointCurrentQuadraticCoefficients_origin
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
  simp [sixNodeQuadraticDiscriminant, h0, h1]
  ring

/-- Exact returned discriminant at the zero section. -/
theorem sixNodeSignedEndpointReturnedQuadraticDiscriminant_origin
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    sixNodeQuadraticDiscriminant
        (sixNodeSignedEndpointReturnedQuadraticCoefficients
          lam base gamma beta pivot
          (sixNodeSignedEndpointWeightChartOrigin gamma beta)) =
      (lam beta - lam gamma) ^ 2 := by
  obtain ⟨h0, h1⟩ :=
    sixNodeSignedEndpointReturnedQuadraticCoefficients_origin
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed
      hgb hbaseGamma hbaseBeta
  simp [sixNodeQuadraticDiscriminant, h0, h1]
  ring

/-- Both current labelled roots are smooth at the separated zero section. -/
theorem contDiffAt_sixNodeSignedEndpointCurrentLowerRoot
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointCurrentLowerRoot
        lam base gamma beta pivot)
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) := by
  have hcoeff := contDiffAt_sixNodeSignedEndpointCurrentQuadraticCoefficients
    (gamma := gamma) (beta := beta) (pivot := pivot) hlam hdet henergy
  have hdiscEq :=
    sixNodeSignedEndpointCurrentQuadraticDiscriminant_origin
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hdisc : sixNodeQuadraticDiscriminant
      (sixNodeSignedEndpointCurrentQuadraticCoefficients
        lam base gamma beta pivot
        (sixNodeSignedEndpointWeightChartOrigin gamma beta)) ≠ 0 := by
    rw [hdiscEq]
    exact pow_ne_zero 2 (sub_ne_zero.mpr (hlam.ne hgb).symm)
  change ContDiffAt ℝ ⊤
    (fun p ↦ sixNodeLowerRootOfCoefficients
      (sixNodeSignedEndpointCurrentQuadraticCoefficients
        lam base gamma beta pivot p))
    (sixNodeSignedEndpointWeightChartOrigin gamma beta)
  exact (contDiffAt_sixNodeLowerRootOfCoefficients hdisc).comp
    (sixNodeSignedEndpointWeightChartOrigin gamma beta) hcoeff

theorem contDiffAt_sixNodeSignedEndpointCurrentUpperRoot
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointCurrentUpperRoot
        lam base gamma beta pivot)
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) := by
  have hcoeff := contDiffAt_sixNodeSignedEndpointCurrentQuadraticCoefficients
    (gamma := gamma) (beta := beta) (pivot := pivot) hlam hdet henergy
  have hdiscEq :=
    sixNodeSignedEndpointCurrentQuadraticDiscriminant_origin
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hdisc : sixNodeQuadraticDiscriminant
      (sixNodeSignedEndpointCurrentQuadraticCoefficients
        lam base gamma beta pivot
        (sixNodeSignedEndpointWeightChartOrigin gamma beta)) ≠ 0 := by
    rw [hdiscEq]
    exact pow_ne_zero 2 (sub_ne_zero.mpr (hlam.ne hgb).symm)
  change ContDiffAt ℝ ⊤
    (fun p ↦ sixNodeUpperRootOfCoefficients
      (sixNodeSignedEndpointCurrentQuadraticCoefficients
        lam base gamma beta pivot p))
    (sixNodeSignedEndpointWeightChartOrigin gamma beta)
  exact (contDiffAt_sixNodeUpperRootOfCoefficients hdisc).comp
    (sixNodeSignedEndpointWeightChartOrigin gamma beta) hcoeff

/-- Both returned labelled roots are smooth at the same zero
section. -/
theorem contDiffAt_sixNodeSignedEndpointReturnedLowerRoot
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointReturnedLowerRoot
        lam base gamma beta pivot)
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) := by
  have hcoeff := contDiffAt_sixNodeSignedEndpointReturnedQuadraticCoefficients
    (gamma := gamma) (beta := beta) (pivot := pivot)
    hlam hdet henergy hdetNext henergyNext hfixed
  have hdiscEq :=
    sixNodeSignedEndpointReturnedQuadraticDiscriminant_origin
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed
      hgb hbaseGamma hbaseBeta
  have hdisc : sixNodeQuadraticDiscriminant
      (sixNodeSignedEndpointReturnedQuadraticCoefficients
        lam base gamma beta pivot
        (sixNodeSignedEndpointWeightChartOrigin gamma beta)) ≠ 0 := by
    rw [hdiscEq]
    exact pow_ne_zero 2 (sub_ne_zero.mpr (hlam.ne hgb).symm)
  change ContDiffAt ℝ ⊤
    (fun p ↦ sixNodeLowerRootOfCoefficients
      (sixNodeSignedEndpointReturnedQuadraticCoefficients
        lam base gamma beta pivot p))
    (sixNodeSignedEndpointWeightChartOrigin gamma beta)
  exact (contDiffAt_sixNodeLowerRootOfCoefficients hdisc).comp
    (sixNodeSignedEndpointWeightChartOrigin gamma beta) hcoeff

theorem contDiffAt_sixNodeSignedEndpointReturnedUpperRoot
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointReturnedUpperRoot
        lam base gamma beta pivot)
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) := by
  have hcoeff := contDiffAt_sixNodeSignedEndpointReturnedQuadraticCoefficients
    (gamma := gamma) (beta := beta) (pivot := pivot)
    hlam hdet henergy hdetNext henergyNext hfixed
  have hdiscEq :=
    sixNodeSignedEndpointReturnedQuadraticDiscriminant_origin
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed
      hgb hbaseGamma hbaseBeta
  have hdisc : sixNodeQuadraticDiscriminant
      (sixNodeSignedEndpointReturnedQuadraticCoefficients
        lam base gamma beta pivot
        (sixNodeSignedEndpointWeightChartOrigin gamma beta)) ≠ 0 := by
    rw [hdiscEq]
    exact pow_ne_zero 2 (sub_ne_zero.mpr (hlam.ne hgb).symm)
  change ContDiffAt ℝ ⊤
    (fun p ↦ sixNodeUpperRootOfCoefficients
      (sixNodeSignedEndpointReturnedQuadraticCoefficients
        lam base gamma beta pivot p))
    (sixNodeSignedEndpointWeightChartOrigin gamma beta)
  exact (contDiffAt_sixNodeUpperRootOfCoefficients hdisc).comp
    (sixNodeSignedEndpointWeightChartOrigin gamma beta) hcoeff

/-! ## labelled-root increments -/

def sixNodeSignedEndpointLowerRootIncrement
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : SixNodeSignedEndpointWeightChartSpace gamma beta) : ℝ :=
  sixNodeSignedEndpointReturnedLowerRoot lam base gamma beta pivot p -
    sixNodeSignedEndpointCurrentLowerRoot lam base gamma beta pivot p

def sixNodeSignedEndpointUpperRootIncrement
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : SixNodeSignedEndpointWeightChartSpace gamma beta) : ℝ :=
  sixNodeSignedEndpointReturnedUpperRoot lam base gamma beta pivot p -
    sixNodeSignedEndpointCurrentUpperRoot lam base gamma beta pivot p

theorem contDiffAt_sixNodeSignedEndpointLowerRootIncrement
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointLowerRootIncrement
        lam base gamma beta pivot)
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) :=
  (contDiffAt_sixNodeSignedEndpointReturnedLowerRoot
    hlam hdet henergy hdetNext henergyNext hfixed hgb
    hbaseGamma hbaseBeta).sub
  (contDiffAt_sixNodeSignedEndpointCurrentLowerRoot
    hlam hdet henergy hgb hbaseGamma hbaseBeta)

theorem contDiffAt_sixNodeSignedEndpointUpperRootIncrement
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointUpperRootIncrement
        lam base gamma beta pivot)
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) :=
  (contDiffAt_sixNodeSignedEndpointReturnedUpperRoot
    hlam hdet henergy hdetNext henergyNext hfixed hgb
    hbaseGamma hbaseBeta).sub
  (contDiffAt_sixNodeSignedEndpointCurrentUpperRoot
    hlam hdet henergy hgb hbaseGamma hbaseBeta)

/-- The lower-root increment is globally even in the lower signed
amplitude. -/
theorem sixNodeSignedEndpointLowerRootIncrement_neg_lower
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (v : sixNodeSignedEndpointRetainedTangent gamma beta) (x y : ℝ) :
    sixNodeSignedEndpointLowerRootIncrement lam base gamma beta pivot
        (v, (-x, y)) =
      sixNodeSignedEndpointLowerRootIncrement lam base gamma beta pivot
        (v, (x, y)) := by
  simp only [sixNodeSignedEndpointLowerRootIncrement,
    sixNodeSignedEndpointReturnedLowerRoot,
    sixNodeSignedEndpointCurrentLowerRoot,
    sixNodeSignedEndpointReturnedQuadraticCoefficients,
    sixNodeSignedEndpointCurrentQuadraticCoefficients]
  rw [sixNodeSignedEndpointWeight_neg_lower]

/-- The upper-root increment is globally even in the upper signed
amplitude. -/
theorem sixNodeSignedEndpointUpperRootIncrement_neg_upper
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (v : sixNodeSignedEndpointRetainedTangent gamma beta) (x y : ℝ) :
    sixNodeSignedEndpointUpperRootIncrement lam base gamma beta pivot
        (v, (x, -y)) =
      sixNodeSignedEndpointUpperRootIncrement lam base gamma beta pivot
        (v, (x, y)) := by
  simp only [sixNodeSignedEndpointUpperRootIncrement,
    sixNodeSignedEndpointReturnedUpperRoot,
    sixNodeSignedEndpointCurrentUpperRoot,
    sixNodeSignedEndpointReturnedQuadraticCoefficients,
    sixNodeSignedEndpointCurrentQuadraticCoefficients]
  rw [sixNodeSignedEndpointWeight_neg_upper]

/-! ## Persistence of the face labels -/

/-- On the regular locus, a zero weight is the lower labelled recovered
root whenever the other algebraic root remains above it. -/
theorem sixNodeLowerRootOfExplicitRecoveredQuadratic_eq_of_zero_weight
    {lam w : Fin 6 → ℝ} {gamma : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hzero : w gamma = 0)
    (horder : lam gamma <
      -sixNodeExplicitRecoveredQuadraticCoefficients lam w 1 -
        lam gamma) :
    sixNodeLowerRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam w) =
      lam gamma := by
  let K := sixNodeExplicitRecoveredQuadratic lam w
  have hroot : K.eval (lam gamma) = 0 := by
    have hrec := sixNode_explicit_recovery_identity_of_regular
      hlam hdet henergy gamma
    rw [hzero, zero_mul] at hrec
    have hcoeff : threeStepWeightEnergy lam w *
        sixNodeNodalWeight lam gamma ≠ 0 :=
      mul_ne_zero henergy (sixNode_nodalWeight_ne_zero hlam gamma)
    exact (mul_eq_zero.mp
      (by simpa [K, mul_assoc] using hrec.symm)).resolve_left hcoeff
  have hmonic : Polynomial.IsMonicOfDegree K 2 := by
    exact sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hdet henergy
  have heval := polynomial_eval_eq_sq_add_of_isMonicOfDegree_two
    hmonic (lam gamma)
  rw [hroot] at heval
  have hk0 : sixNodeExplicitRecoveredQuadraticCoefficients lam w 0 =
      lam gamma *
        (-sixNodeExplicitRecoveredQuadraticCoefficients lam w 1 -
          lam gamma) := by
    dsimp [sixNodeExplicitRecoveredQuadraticCoefficients, K] at heval ⊢
    nlinarith
  have hk1 : sixNodeExplicitRecoveredQuadraticCoefficients lam w 1 =
      -(lam gamma +
        (-sixNodeExplicitRecoveredQuadraticCoefficients lam w 1 -
          lam gamma)) := by ring
  exact sixNodeLowerRootOfCoefficients_eq hk0 hk1 horder

/-- Symmetric upper-label recognition at a regular zero-weight face. -/
theorem sixNodeUpperRootOfExplicitRecoveredQuadratic_eq_of_zero_weight
    {lam w : Fin 6 → ℝ} {beta : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hzero : w beta = 0)
    (horder :
      -sixNodeExplicitRecoveredQuadraticCoefficients lam w 1 -
          lam beta < lam beta) :
    sixNodeUpperRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam w) =
      lam beta := by
  let K := sixNodeExplicitRecoveredQuadratic lam w
  have hroot : K.eval (lam beta) = 0 := by
    have hrec := sixNode_explicit_recovery_identity_of_regular
      hlam hdet henergy beta
    rw [hzero, zero_mul] at hrec
    have hcoeff : threeStepWeightEnergy lam w *
        sixNodeNodalWeight lam beta ≠ 0 :=
      mul_ne_zero henergy (sixNode_nodalWeight_ne_zero hlam beta)
    exact (mul_eq_zero.mp
      (by simpa [K, mul_assoc] using hrec.symm)).resolve_left hcoeff
  have hmonic : Polynomial.IsMonicOfDegree K 2 := by
    exact sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hdet henergy
  have heval := polynomial_eval_eq_sq_add_of_isMonicOfDegree_two
    hmonic (lam beta)
  rw [hroot] at heval
  have hk0 : sixNodeExplicitRecoveredQuadraticCoefficients lam w 0 =
      (-sixNodeExplicitRecoveredQuadraticCoefficients lam w 1 -
        lam beta) * lam beta := by
    dsimp [sixNodeExplicitRecoveredQuadraticCoefficients, K] at heval ⊢
    nlinarith
  have hk1 : sixNodeExplicitRecoveredQuadraticCoefficients lam w 1 =
      -((-sixNodeExplicitRecoveredQuadraticCoefficients lam w 1 -
          lam beta) + lam beta) := by ring
  exact sixNodeUpperRootOfCoefficients_eq hk0 hk1 horder

/-- Current and returned weights remain on the regular recovered-
quadratic locus throughout a neighborhood of the signed-chart origin. -/
theorem eventually_sixNodeSignedEndpoint_current_return_regular
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    ∀ᶠ p in nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta),
      (finiteMomentGram 3 lam
        (sixNodeSignedEndpointWeight base gamma beta pivot p)).det ≠ 0 ∧
      threeStepWeightEnergy lam
        (sixNodeSignedEndpointWeight base gamma beta pivot p) ≠ 0 ∧
      (finiteMomentGram 3 lam
        (threeStepWeightReturn lam
          (sixNodeSignedEndpointWeight base gamma beta pivot p))).det ≠ 0 ∧
      threeStepWeightEnergy lam
        (threeStepWeightReturn lam
          (sixNodeSignedEndpointWeight base gamma beta pivot p)) ≠ 0 := by
  let origin := sixNodeSignedEndpointWeightChartOrigin gamma beta
  let W := sixNodeSignedEndpointWeight base gamma beta pivot
  let T := fun p ↦ threeStepWeightReturn lam (W p)
  have hW : ContinuousAt W origin :=
    (contDiff_sixNodeSignedEndpointWeight
      base gamma beta pivot).continuous.continuousAt
  have hT : ContDiffAt ℝ ⊤ T origin :=
    contDiffAt_threeStepWeightReturn_sixNodeSignedEndpointWeight
      lam base gamma beta pivot hdet henergy hdetNext henergyNext
  have hreturn := threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
    hlam hdet henergy hdetNext henergyNext hfixed
  have hW0 : W origin = base := by
    exact sixNodeSignedEndpointWeight_origin base gamma beta pivot
  have hT0 : T origin = base := by
    simpa [T, W, origin] using hreturn
  have hWt : Tendsto W (nhds origin) (nhds base) := by
    simpa only [hW0] using hW.tendsto
  have hTt : Tendsto T (nhds origin) (nhds base) := by
    simpa only [hT0] using hT.continuousAt.tendsto
  have hdetCurrent : Tendsto
      (fun p ↦ (finiteMomentGram 3 lam (W p)).det)
      (nhds origin) (nhds (finiteMomentGram 3 lam base).det) := by
    simpa only [Function.comp_def] using
      (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
        hWt
  have henergyCurrent : Tendsto
      (fun p ↦ threeStepWeightEnergy lam (W p))
      (nhds origin) (nhds (threeStepWeightEnergy lam base)) := by
    simpa only [Function.comp_def] using
      (contDiffAt_threeStepWeightEnergy lam hdet).continuousAt.tendsto.comp
        hWt
  have hdetReturn : Tendsto
      (fun p ↦ (finiteMomentGram 3 lam (T p)).det)
      (nhds origin) (nhds (finiteMomentGram 3 lam base).det) := by
    simpa only [Function.comp_def] using
      (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
        hTt
  have henergyReturn : Tendsto
      (fun p ↦ threeStepWeightEnergy lam (T p))
      (nhds origin) (nhds (threeStepWeightEnergy lam base)) := by
    simpa only [Function.comp_def] using
      (contDiffAt_threeStepWeightEnergy lam hdet).continuousAt.tendsto.comp
        hTt
  filter_upwards
    [hdetCurrent.eventually (eventually_ne_nhds hdet),
      henergyCurrent.eventually (eventually_ne_nhds henergy),
      hdetReturn.eventually (eventually_ne_nhds hdet),
      henergyReturn.eventually (eventually_ne_nhds henergy)] with
      p hpDet hpEnergy hpReturnDet hpReturnEnergy
  exact ⟨hpDet, hpEnergy, hpReturnDet, hpReturnEnergy⟩

/-- Passive variables for lower-face Hadamard division: retained tangent
and upper signed amplitude. -/
abbrev SixNodeSignedEndpointLowerPassive (gamma beta : Fin 6) :=
  sixNodeSignedEndpointRetainedTangent gamma beta × ℝ

/-- Passive variables for upper-face Hadamard division: retained tangent
and lower signed amplitude. -/
abbrev SixNodeSignedEndpointUpperPassive (gamma beta : Fin 6) :=
  sixNodeSignedEndpointRetainedTangent gamma beta × ℝ

/-- Near a separated regular fixed zero section, both the current and the
returned lower labelled roots equal the lower omitted spectral node
on the entire lower-amplitude face. Consequently their increment vanishes
there. -/
theorem eventually_sixNodeSignedEndpointLowerRootIncrement_lowerFace_eq_zero
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (horder : lam gamma < lam beta) :
    ∀ᶠ p : SixNodeSignedEndpointLowerPassive gamma beta in nhds 0,
      sixNodeSignedEndpointLowerRootIncrement
        lam base gamma beta pivot (p.1, (0, p.2)) = 0 := by
  let origin := sixNodeSignedEndpointWeightChartOrigin gamma beta
  let embed : SixNodeSignedEndpointLowerPassive gamma beta →
      SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun p ↦ (p.1, (0, p.2))
  let currentCoeff := sixNodeSignedEndpointCurrentQuadraticCoefficients
    lam base gamma beta pivot
  let returnedCoeff := sixNodeSignedEndpointReturnedQuadraticCoefficients
    lam base gamma beta pivot
  have hembed0 : embed 0 = origin := by
    rfl
  have hembed : ContinuousAt embed 0 := by
    fun_prop
  have hembedT : Tendsto embed (nhds 0) (nhds origin) := by
    simpa only [hembed0] using hembed.tendsto
  have hregular := eventually_sixNodeSignedEndpoint_current_return_regular
    (gamma := gamma) (beta := beta) (pivot := pivot)
    hlam hdet henergy hdetNext henergyNext hfixed
  have hregularFace := hembedT.eventually hregular
  have hcurrentCont : ContinuousAt currentCoeff origin :=
    (contDiffAt_sixNodeSignedEndpointCurrentQuadraticCoefficients
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hdet henergy).continuousAt
  have hreturnedCont : ContinuousAt returnedCoeff origin :=
    (contDiffAt_sixNodeSignedEndpointReturnedQuadraticCoefficients
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hdet henergy hdetNext henergyNext hfixed).continuousAt
  have hcurrentEmbed : ContinuousAt (fun p ↦ currentCoeff (embed p)) 0 := by
    simpa only [Function.comp_def] using
      hcurrentCont.comp_of_eq hembed hembed0
  have hreturnedEmbed : ContinuousAt (fun p ↦ returnedCoeff (embed p)) 0 := by
    simpa only [Function.comp_def] using
      hreturnedCont.comp_of_eq hembed hembed0
  have hcurrentOne : ContinuousAt
      (fun p : SixNodeSignedEndpointLowerPassive gamma beta ↦
        currentCoeff (embed p) 1) 0 := by
    exact (continuous_apply (1 : Fin 2)).continuousAt.comp' hcurrentEmbed
  have hreturnedOne : ContinuousAt
      (fun p : SixNodeSignedEndpointLowerPassive gamma beta ↦
        returnedCoeff (embed p) 1) 0 := by
    exact (continuous_apply (1 : Fin 2)).continuousAt.comp' hreturnedEmbed
  have hcurrentTau : ContinuousAt
      (fun p : SixNodeSignedEndpointLowerPassive gamma beta ↦
        -currentCoeff (embed p) 1 - lam gamma) 0 :=
    hcurrentOne.neg.sub continuousAt_const
  have hreturnedTau : ContinuousAt
      (fun p : SixNodeSignedEndpointLowerPassive gamma beta ↦
        -returnedCoeff (embed p) 1 - lam gamma) 0 :=
    hreturnedOne.neg.sub continuousAt_const
  have hcurrentOrigin :=
    sixNodeSignedEndpointCurrentQuadraticCoefficients_origin
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hreturnedOrigin :=
    sixNodeSignedEndpointReturnedQuadraticCoefficients_origin
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed
      hgb hbaseGamma hbaseBeta
  have hcurrentOrder0 : lam gamma <
      -currentCoeff (embed 0) 1 - lam gamma := by
    rw [hembed0]
    change lam gamma <
      -sixNodeSignedEndpointCurrentQuadraticCoefficients
        lam base gamma beta pivot origin 1 - lam gamma
    rw [hcurrentOrigin.2]
    linarith
  have hreturnedOrder0 : lam gamma <
      -returnedCoeff (embed 0) 1 - lam gamma := by
    rw [hembed0]
    change lam gamma <
      -sixNodeSignedEndpointReturnedQuadraticCoefficients
        lam base gamma beta pivot origin 1 - lam gamma
    rw [hreturnedOrigin.2]
    linarith
  have hcurrentOrder : ∀ᶠ p in nhds
      (0 : SixNodeSignedEndpointLowerPassive gamma beta),
      lam gamma < -currentCoeff (embed p) 1 - lam gamma :=
    hcurrentTau (eventually_gt_nhds hcurrentOrder0)
  have hreturnedOrder : ∀ᶠ p in nhds
      (0 : SixNodeSignedEndpointLowerPassive gamma beta),
      lam gamma < -returnedCoeff (embed p) 1 - lam gamma :=
    hreturnedTau (eventually_gt_nhds hreturnedOrder0)
  filter_upwards [hregularFace, hcurrentOrder, hreturnedOrder] with
      p hpRegular hpCurrentOrder hpReturnedOrder
  let w := sixNodeSignedEndpointWeight base gamma beta pivot (embed p)
  let wReturn := threeStepWeightReturn lam w
  have hwZero : w gamma = 0 := by
    simpa [w, embed] using
      sixNodeSignedEndpointWeight_gamma
        hbaseGamma hgb hgp (p.1, (0, p.2))
  have hwReturnZero : wReturn gamma = 0 := by
    simpa [wReturn, w, embed] using
      threeStepWeightReturn_sixNodeSignedEndpointWeight_gamma_zero
        (lam := lam) hbaseGamma hgb hgp p.1 p.2
  have hcurrentRoot :
      sixNodeSignedEndpointCurrentLowerRoot
        lam base gamma beta pivot (embed p) = lam gamma := by
    simpa [sixNodeSignedEndpointCurrentLowerRoot,
      sixNodeSignedEndpointCurrentQuadraticCoefficients, w] using
        (sixNodeLowerRootOfExplicitRecoveredQuadratic_eq_of_zero_weight
          hlam hpRegular.1 hpRegular.2.1 hwZero
          (by simpa [currentCoeff,
            sixNodeSignedEndpointCurrentQuadraticCoefficients, w] using
              hpCurrentOrder))
  have hreturnedRoot :
      sixNodeSignedEndpointReturnedLowerRoot
        lam base gamma beta pivot (embed p) = lam gamma := by
    simpa [sixNodeSignedEndpointReturnedLowerRoot,
      sixNodeSignedEndpointReturnedQuadraticCoefficients, wReturn, w] using
        (sixNodeLowerRootOfExplicitRecoveredQuadratic_eq_of_zero_weight
          hlam hpRegular.2.2.1 hpRegular.2.2.2 hwReturnZero
          (by simpa [returnedCoeff,
            sixNodeSignedEndpointReturnedQuadraticCoefficients,
            wReturn, w] using hpReturnedOrder))
  change sixNodeSignedEndpointLowerRootIncrement
    lam base gamma beta pivot (embed p) = 0
  simp [sixNodeSignedEndpointLowerRootIncrement,
    hcurrentRoot, hreturnedRoot]

/-- Upper-face counterpart of
`eventually_sixNodeSignedEndpointLowerRootIncrement_lowerFace_eq_zero`. -/
theorem eventually_sixNodeSignedEndpointUpperRootIncrement_upperFace_eq_zero
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (horder : lam gamma < lam beta) :
    ∀ᶠ p : SixNodeSignedEndpointUpperPassive gamma beta in nhds 0,
      sixNodeSignedEndpointUpperRootIncrement
        lam base gamma beta pivot (p.1, (p.2, 0)) = 0 := by
  let origin := sixNodeSignedEndpointWeightChartOrigin gamma beta
  let embed : SixNodeSignedEndpointUpperPassive gamma beta →
      SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun p ↦ (p.1, (p.2, 0))
  let currentCoeff := sixNodeSignedEndpointCurrentQuadraticCoefficients
    lam base gamma beta pivot
  let returnedCoeff := sixNodeSignedEndpointReturnedQuadraticCoefficients
    lam base gamma beta pivot
  have hembed0 : embed 0 = origin := by
    rfl
  have hembed : ContinuousAt embed 0 := by
    fun_prop
  have hembedT : Tendsto embed (nhds 0) (nhds origin) := by
    simpa only [hembed0] using hembed.tendsto
  have hregular := eventually_sixNodeSignedEndpoint_current_return_regular
    (gamma := gamma) (beta := beta) (pivot := pivot)
    hlam hdet henergy hdetNext henergyNext hfixed
  have hregularFace := hembedT.eventually hregular
  have hcurrentCont : ContinuousAt currentCoeff origin :=
    (contDiffAt_sixNodeSignedEndpointCurrentQuadraticCoefficients
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hdet henergy).continuousAt
  have hreturnedCont : ContinuousAt returnedCoeff origin :=
    (contDiffAt_sixNodeSignedEndpointReturnedQuadraticCoefficients
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hdet henergy hdetNext henergyNext hfixed).continuousAt
  have hcurrentEmbed : ContinuousAt (fun p ↦ currentCoeff (embed p)) 0 := by
    simpa only [Function.comp_def] using
      hcurrentCont.comp_of_eq hembed hembed0
  have hreturnedEmbed : ContinuousAt (fun p ↦ returnedCoeff (embed p)) 0 := by
    simpa only [Function.comp_def] using
      hreturnedCont.comp_of_eq hembed hembed0
  have hcurrentOne : ContinuousAt
      (fun p : SixNodeSignedEndpointUpperPassive gamma beta ↦
        currentCoeff (embed p) 1) 0 := by
    exact (continuous_apply (1 : Fin 2)).continuousAt.comp' hcurrentEmbed
  have hreturnedOne : ContinuousAt
      (fun p : SixNodeSignedEndpointUpperPassive gamma beta ↦
        returnedCoeff (embed p) 1) 0 := by
    exact (continuous_apply (1 : Fin 2)).continuousAt.comp' hreturnedEmbed
  have hcurrentTau : ContinuousAt
      (fun p : SixNodeSignedEndpointUpperPassive gamma beta ↦
        -currentCoeff (embed p) 1 - lam beta) 0 :=
    hcurrentOne.neg.sub continuousAt_const
  have hreturnedTau : ContinuousAt
      (fun p : SixNodeSignedEndpointUpperPassive gamma beta ↦
        -returnedCoeff (embed p) 1 - lam beta) 0 :=
    hreturnedOne.neg.sub continuousAt_const
  have hcurrentOrigin :=
    sixNodeSignedEndpointCurrentQuadraticCoefficients_origin
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hreturnedOrigin :=
    sixNodeSignedEndpointReturnedQuadraticCoefficients_origin
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed
      hgb hbaseGamma hbaseBeta
  have hcurrentOrder0 :
      -currentCoeff (embed 0) 1 - lam beta < lam beta := by
    rw [hembed0]
    change -sixNodeSignedEndpointCurrentQuadraticCoefficients
        lam base gamma beta pivot origin 1 - lam beta < lam beta
    rw [hcurrentOrigin.2]
    linarith
  have hreturnedOrder0 :
      -returnedCoeff (embed 0) 1 - lam beta < lam beta := by
    rw [hembed0]
    change -sixNodeSignedEndpointReturnedQuadraticCoefficients
        lam base gamma beta pivot origin 1 - lam beta < lam beta
    rw [hreturnedOrigin.2]
    linarith
  have hcurrentOrder : ∀ᶠ p in nhds
      (0 : SixNodeSignedEndpointUpperPassive gamma beta),
      -currentCoeff (embed p) 1 - lam beta < lam beta :=
    hcurrentTau (eventually_lt_nhds hcurrentOrder0)
  have hreturnedOrder : ∀ᶠ p in nhds
      (0 : SixNodeSignedEndpointUpperPassive gamma beta),
      -returnedCoeff (embed p) 1 - lam beta < lam beta :=
    hreturnedTau (eventually_lt_nhds hreturnedOrder0)
  filter_upwards [hregularFace, hcurrentOrder, hreturnedOrder] with
      p hpRegular hpCurrentOrder hpReturnedOrder
  let w := sixNodeSignedEndpointWeight base gamma beta pivot (embed p)
  let wReturn := threeStepWeightReturn lam w
  have hwZero : w beta = 0 := by
    simpa [w, embed] using
      sixNodeSignedEndpointWeight_beta
        hbaseBeta hgb hbp (p.1, (p.2, 0))
  have hwReturnZero : wReturn beta = 0 := by
    simpa [wReturn, w, embed] using
      threeStepWeightReturn_sixNodeSignedEndpointWeight_beta_zero
        (lam := lam) hbaseBeta hgb hbp p.1 p.2
  have hcurrentRoot :
      sixNodeSignedEndpointCurrentUpperRoot
        lam base gamma beta pivot (embed p) = lam beta := by
    simpa [sixNodeSignedEndpointCurrentUpperRoot,
      sixNodeSignedEndpointCurrentQuadraticCoefficients, w] using
        (sixNodeUpperRootOfExplicitRecoveredQuadratic_eq_of_zero_weight
          hlam hpRegular.1 hpRegular.2.1 hwZero
          (by simpa [currentCoeff,
            sixNodeSignedEndpointCurrentQuadraticCoefficients, w] using
              hpCurrentOrder))
  have hreturnedRoot :
      sixNodeSignedEndpointReturnedUpperRoot
        lam base gamma beta pivot (embed p) = lam beta := by
    simpa [sixNodeSignedEndpointReturnedUpperRoot,
      sixNodeSignedEndpointReturnedQuadraticCoefficients, wReturn, w] using
        (sixNodeUpperRootOfExplicitRecoveredQuadratic_eq_of_zero_weight
          hlam hpRegular.2.2.1 hpRegular.2.2.2 hwReturnZero
          (by simpa [returnedCoeff,
            sixNodeSignedEndpointReturnedQuadraticCoefficients,
            wReturn, w] using hpReturnedOrder))
  change sixNodeSignedEndpointUpperRootIncrement
    lam base gamma beta pivot (embed p) = 0
  simp [sixNodeSignedEndpointUpperRootIncrement,
    hcurrentRoot, hreturnedRoot]

/-! ## Exact outer Hadamard factors -/

/-- Lower-root increment with the lower signed amplitude placed in the last
coordinate, as required by parameterized Hadamard division. -/
def sixNodeSignedEndpointLowerRootIncrementParameterized
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) :
    SixNodeSignedEndpointLowerPassive gamma beta × ℝ → ℝ :=
  fun p ↦ sixNodeSignedEndpointLowerRootIncrement
    lam base gamma beta pivot (p.1.1, (p.2, p.1.2))

/-- Upper-root increment with the upper signed amplitude placed last. -/
def sixNodeSignedEndpointUpperRootIncrementParameterized
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) :
    SixNodeSignedEndpointUpperPassive gamma beta × ℝ → ℝ :=
  fun p ↦ sixNodeSignedEndpointUpperRootIncrement
    lam base gamma beta pivot (p.1.1, (p.1.2, p.2))

theorem contDiffAt_sixNodeSignedEndpointLowerRootIncrementParameterized
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointLowerRootIncrementParameterized
        lam base gamma beta pivot) 0 := by
  let embed : SixNodeSignedEndpointLowerPassive gamma beta × ℝ →
      SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun p ↦ (p.1.1, (p.2, p.1.2))
  have hembed : ContDiffAt ℝ ⊤ embed 0 := by
    fun_prop
  have hembed0 : embed 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by
    rfl
  have houter := contDiffAt_sixNodeSignedEndpointLowerRootIncrement
    (gamma := gamma) (beta := beta) (pivot := pivot)
    hlam hdet henergy hdetNext henergyNext hfixed hgb
    hbaseGamma hbaseBeta
  have houterAt : ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointLowerRootIncrement
        lam base gamma beta pivot) (embed 0) := by
    simpa only [hembed0] using houter
  change ContDiffAt ℝ ⊤
    (fun p : SixNodeSignedEndpointLowerPassive gamma beta × ℝ ↦
      sixNodeSignedEndpointLowerRootIncrement
        lam base gamma beta pivot (p.1.1, (p.2, p.1.2))) 0
  exact houterAt.comp 0 hembed

theorem contDiffAt_sixNodeSignedEndpointUpperRootIncrementParameterized
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointUpperRootIncrementParameterized
        lam base gamma beta pivot) 0 := by
  let embed : SixNodeSignedEndpointUpperPassive gamma beta × ℝ →
      SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun p ↦ (p.1.1, (p.1.2, p.2))
  have hembed : ContDiffAt ℝ ⊤ embed 0 := by
    fun_prop
  have hembed0 : embed 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by
    rfl
  have houter := contDiffAt_sixNodeSignedEndpointUpperRootIncrement
    (gamma := gamma) (beta := beta) (pivot := pivot)
    hlam hdet henergy hdetNext henergyNext hfixed hgb
    hbaseGamma hbaseBeta
  have houterAt : ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointUpperRootIncrement
        lam base gamma beta pivot) (embed 0) := by
    simpa only [hembed0] using houter
  change ContDiffAt ℝ ⊤
    (fun p : SixNodeSignedEndpointUpperPassive gamma beta × ℝ ↦
      sixNodeSignedEndpointUpperRootIncrement
        lam base gamma beta pivot (p.1.1, (p.1.2, p.2))) 0
  exact houterAt.comp 0 hembed

/-- Exact local lower-face division.  The quotient is continuous at the
zero section and the equality is genuine, not just asymptotic:
`rho_return - rho_current = x² q`. -/
theorem exists_sixNodeSignedEndpointLowerRootIncrement_sq_factor
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (horder : lam gamma < lam beta) :
    ∃ q : SixNodeSignedEndpointLowerPassive gamma beta × ℝ → ℝ,
      ContinuousAt q 0 ∧
      ∀ᶠ p in nhds
          (0 : SixNodeSignedEndpointLowerPassive gamma beta × ℝ),
        sixNodeSignedEndpointLowerRootIncrementParameterized
            lam base gamma beta pivot p = p.2 ^ 2 * q p := by
  let f := sixNodeSignedEndpointLowerRootIncrementParameterized
    lam base gamma beta pivot
  have hf : ContDiffAt ℝ 2 f 0 :=
    (contDiffAt_sixNodeSignedEndpointLowerRootIncrementParameterized
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext henergyNext
      hfixed).of_le (by norm_num)
  have hfaceRaw :=
    eventually_sixNodeSignedEndpointLowerRootIncrement_lowerFace_eq_zero
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hgb hgp hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hfixed horder
  have hface : ∀ᶠ p : SixNodeSignedEndpointLowerPassive gamma beta
      in nhds 0, f (p, 0) = 0 := by
    simpa only [f,
      sixNodeSignedEndpointLowerRootIncrementParameterized] using hfaceRaw
  have heven :
      (fun p : SixNodeSignedEndpointLowerPassive gamma beta × ℝ ↦
        f (p.1, -p.2)) =ᶠ[nhds 0] f := by
    filter_upwards [] with p
    exact sixNodeSignedEndpointLowerRootIncrement_neg_lower
      lam base gamma beta pivot p.1.1 p.2 p.1.2
  obtain ⟨q, hqCont, hq⟩ :=
    exists_continuousAt_sq_factor_last_of_even_face hf hface heven
  refine ⟨q, hqCont, ?_⟩
  filter_upwards [hq] with p hp
  simpa only [f, smul_eq_mul] using hp

/-- Exact local upper-face division:
`sigma_return - sigma_current = y² q`. -/
theorem exists_sixNodeSignedEndpointUpperRootIncrement_sq_factor
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (horder : lam gamma < lam beta) :
    ∃ q : SixNodeSignedEndpointUpperPassive gamma beta × ℝ → ℝ,
      ContinuousAt q 0 ∧
      ∀ᶠ p in nhds
          (0 : SixNodeSignedEndpointUpperPassive gamma beta × ℝ),
        sixNodeSignedEndpointUpperRootIncrementParameterized
            lam base gamma beta pivot p = p.2 ^ 2 * q p := by
  let f := sixNodeSignedEndpointUpperRootIncrementParameterized
    lam base gamma beta pivot
  have hf : ContDiffAt ℝ 2 f 0 :=
    (contDiffAt_sixNodeSignedEndpointUpperRootIncrementParameterized
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext henergyNext
      hfixed).of_le (by norm_num)
  have hfaceRaw :=
    eventually_sixNodeSignedEndpointUpperRootIncrement_upperFace_eq_zero
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hgb hbp hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hfixed horder
  have hface : ∀ᶠ p : SixNodeSignedEndpointUpperPassive gamma beta
      in nhds 0, f (p, 0) = 0 := by
    simpa only [f,
      sixNodeSignedEndpointUpperRootIncrementParameterized] using hfaceRaw
  have heven :
      (fun p : SixNodeSignedEndpointUpperPassive gamma beta × ℝ ↦
        f (p.1, -p.2)) =ᶠ[nhds 0] f := by
    filter_upwards [] with p
    exact sixNodeSignedEndpointUpperRootIncrement_neg_upper
      lam base gamma beta pivot p.1.1 p.1.2 p.2
  obtain ⟨q, hqCont, hq⟩ :=
    exists_continuousAt_sq_factor_last_of_even_face hf hface heven
  refine ⟨q, hqCont, ?_⟩
  filter_upwards [hq] with p hp
  simpa only [f, smul_eq_mul] using hp

end

end ProofProject
