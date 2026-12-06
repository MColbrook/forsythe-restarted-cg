module

public import ProofProject.SixNodeQuadraticGcdNormalCrossingCharts
public import ProofProject.SixNodeSignedSourceAnalyticOuterAdapter
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

@[expose] public section


/-!
# Analytic regularity of the quadratic-GCD crossed charts

The normal-crossing construction was originally packaged with finite smooth
regularity. Its defining root branches and restarted-CG coefficient maps are
real analytic, so the same concrete charts and their chosen local inverses are
analytic germs. This module gives that upgrade without changing the existing
geometric data structures.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 8000000

namespace SixNodeQuadraticGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}

@[simp] private theorem crossed_three_linear_factors_coeff_zero
    (x y z : ℝ) :
    ((X - C x) * (X - C y) * (X - C z)).coeff 0 =
      -(x * y * z) := by
  simp [Polynomial.coeff_mul]

@[simp] private theorem crossed_three_linear_factors_coeff_one
    (x y z : ℝ) :
    ((X - C x) * (X - C y) * (X - C z)).coeff 1 =
      x * y + x * z + y * z := by
  rw [show 1 = 0 + 1 by norm_num, Polynomial.coeff_mul_X_sub_C]
  rw [show 1 = 0 + 1 by norm_num, Polynomial.coeff_X_sub_C_mul]
  simp
  ring

@[simp] private theorem crossed_three_linear_factors_coeff_two
    (x y z : ℝ) :
    ((X - C x) * (X - C y) * (X - C z)).coeff 2 =
      -(x + y + z) := by
  have hp₁ : ((X - C x) * (X - C y)).coeff 1 = -(x + y) := by
    rw [show 1 = 0 + 1 by norm_num, Polynomial.coeff_X_sub_C_mul]
    simp
    ring
  have hp₂ : ((X - C x) * (X - C y)).coeff 2 = 1 := by
    rw [show 2 = 1 + 1 by norm_num, Polynomial.coeff_X_sub_C_mul]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X,
      Polynomial.coeff_C]
    norm_num
  rw [show 2 = 1 + 1 by norm_num, Polynomial.coeff_mul_X_sub_C]
  rw [hp₁, hp₂]
  ring

/-- The lower three coefficients of the crossed incoming cubic depend
real-analytically on the crossed Morse parameters. -/
theorem crossedIncomingCoefficients_analyticAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    AnalyticAt ℝ d.crossedIncomingCoefficients 0 := by
  let t₀ : SixNodeQuadraticGcdCrossedCubicParameter → ℝ :=
    fun p ↦ d.root (p.1.1 + p.1.2) 0
  let t₁ : SixNodeQuadraticGcdCrossedCubicParameter → ℝ :=
    fun p ↦ d.root (p.1.1 - p.1.2) 2
  let t₂ : SixNodeQuadraticGcdCrossedCubicParameter → ℝ :=
    fun p ↦ d.root (p.1.1 + p.1.2) 4 + p.2
  have hp₀ : AnalyticAt ℝ
      (fun p : SixNodeQuadraticGcdCrossedCubicParameter ↦ p.1.1) 0 :=
    analyticAt_fst.comp analyticAt_fst
  have hp₁ : AnalyticAt ℝ
      (fun p : SixNodeQuadraticGcdCrossedCubicParameter ↦ p.1.2) 0 :=
    analyticAt_snd.comp analyticAt_fst
  have hadd : AnalyticAt ℝ
      (fun p : SixNodeQuadraticGcdCrossedCubicParameter ↦
        p.1.1 + p.1.2) 0 := hp₀.add hp₁
  have hsub : AnalyticAt ℝ
      (fun p : SixNodeQuadraticGcdCrossedCubicParameter ↦
        p.1.1 - p.1.2) 0 := hp₀.sub hp₁
  have ht₀ : AnalyticAt ℝ t₀ 0 := by
    change AnalyticAt ℝ
      ((fun q ↦ d.root q 0) ∘
        fun p : SixNodeQuadraticGcdCrossedCubicParameter ↦
          p.1.1 + p.1.2) 0
    have houter : AnalyticAt ℝ (fun q : ℝ ↦ d.root q 0)
        (((0 : SixNodeQuadraticGcdCrossedCubicParameter).1.1) +
          (0 : SixNodeQuadraticGcdCrossedCubicParameter).1.2) := by
      simpa using d.root_analyticAt 0
    exact AnalyticAt.comp
      (f := fun p : SixNodeQuadraticGcdCrossedCubicParameter ↦
        p.1.1 + p.1.2)
      (g := fun q : ℝ ↦ d.root q 0) houter hadd
  have ht₁ : AnalyticAt ℝ t₁ 0 := by
    change AnalyticAt ℝ
      ((fun q ↦ d.root q 2) ∘
        fun p : SixNodeQuadraticGcdCrossedCubicParameter ↦
          p.1.1 - p.1.2) 0
    have houter : AnalyticAt ℝ (fun q : ℝ ↦ d.root q 2)
        (((0 : SixNodeQuadraticGcdCrossedCubicParameter).1.1) -
          (0 : SixNodeQuadraticGcdCrossedCubicParameter).1.2) := by
      simpa using d.root_analyticAt 2
    exact AnalyticAt.comp
      (f := fun p : SixNodeQuadraticGcdCrossedCubicParameter ↦
        p.1.1 - p.1.2)
      (g := fun q : ℝ ↦ d.root q 2) houter hsub
  have ht₂ : AnalyticAt ℝ t₂ 0 := by
    have hroot : AnalyticAt ℝ
        (fun p : SixNodeQuadraticGcdCrossedCubicParameter ↦
          d.root (p.1.1 + p.1.2) 4) 0 := by
      change AnalyticAt ℝ
        ((fun q ↦ d.root q 4) ∘
          fun p : SixNodeQuadraticGcdCrossedCubicParameter ↦
            p.1.1 + p.1.2) 0
      have houter : AnalyticAt ℝ (fun q : ℝ ↦ d.root q 4)
          (((0 : SixNodeQuadraticGcdCrossedCubicParameter).1.1) +
            (0 : SixNodeQuadraticGcdCrossedCubicParameter).1.2) := by
        simpa using d.root_analyticAt 4
      exact AnalyticAt.comp
        (f := fun p : SixNodeQuadraticGcdCrossedCubicParameter ↦
          p.1.1 + p.1.2)
        (g := fun q : ℝ ↦ d.root q 4) houter hadd
    exact hroot.add analyticAt_snd
  rw [analyticAt_pi_iff]
  intro j
  fin_cases j
  · change AnalyticAt ℝ
      (fun p ↦ d.crossedIncomingCoefficients p (0 : Fin 3)) 0
    have heq : (fun p ↦ d.crossedIncomingCoefficients p (0 : Fin 3)) =
        fun p ↦ -(t₀ p * t₁ p * t₂ p) := by
      funext p
      simpa [crossedIncomingCoefficients, crossedIncomingCubic, t₀, t₁,
        t₂] using crossed_three_linear_factors_coeff_zero
          (t₀ p) (t₁ p) (t₂ p)
    rw [heq]
    exact ((ht₀.mul ht₁).mul ht₂).neg
  · change AnalyticAt ℝ
      (fun p ↦ d.crossedIncomingCoefficients p (1 : Fin 3)) 0
    have heq : (fun p ↦ d.crossedIncomingCoefficients p (1 : Fin 3)) =
        fun p ↦ t₀ p * t₁ p + t₀ p * t₂ p + t₁ p * t₂ p := by
      funext p
      simpa [crossedIncomingCoefficients, crossedIncomingCubic, t₀, t₁,
        t₂] using crossed_three_linear_factors_coeff_one
          (t₀ p) (t₁ p) (t₂ p)
    rw [heq]
    exact ((ht₀.mul ht₁).add (ht₀.mul ht₂)).add (ht₁.mul ht₂)
  · change AnalyticAt ℝ
      (fun p ↦ d.crossedIncomingCoefficients p (2 : Fin 3)) 0
    have heq : (fun p ↦ d.crossedIncomingCoefficients p (2 : Fin 3)) =
        fun p ↦ -(t₀ p + t₁ p + t₂ p) := by
      funext p
      simpa [crossedIncomingCoefficients, crossedIncomingCubic, t₀, t₁,
        t₂] using crossed_three_linear_factors_coeff_two
          (t₀ p) (t₁ p) (t₂ p)
    rw [heq]
    exact ((ht₀.add ht₁).add ht₂).neg

/-- The centered crossed cubic-state map is analytic at the collision. -/
theorem crossedCubicStateMap_analyticAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    AnalyticAt ℝ d.crossedCubicStateMap 0 := by
  have hamp : AnalyticAt ℝ
      (fun p : SixNodeQuadraticGcdCrossedStateSource ↦ p.1) 0 :=
    analyticAt_fst
  have hsnd : AnalyticAt ℝ
      (fun p : SixNodeQuadraticGcdCrossedStateSource ↦ p.2) 0 :=
    analyticAt_snd
  have hraw : AnalyticAt ℝ
      (fun p : SixNodeQuadraticGcdCrossedStateSource ↦
        d.crossedIncomingCoefficients p.2) 0 :=
    AnalyticAt.comp
      (f := fun p : SixNodeQuadraticGcdCrossedStateSource ↦ p.2)
      (g := d.crossedIncomingCoefficients)
      d.crossedIncomingCoefficients_analyticAt hsnd
  have hcoeff : AnalyticAt ℝ
      (fun p : SixNodeQuadraticGcdCrossedStateSource ↦
        d.crossedIncomingCoefficients p.2 -
          d.crossedIncomingCoefficients 0) 0 :=
    hraw.sub analyticAt_const
  change AnalyticAt ℝ
    (fun p : SixNodeQuadraticGcdCrossedStateSource ↦
      (p.1, d.crossedIncomingCoefficients p.2 -
        d.crossedIncomingCoefficients 0)) 0
  exact hamp.prod hcoeff

/-- The total-function local inverse already chosen for the crossed state
map is an analytic germ. -/
theorem crossedCubicStateInverse_analyticAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a) :
    AnalyticAt ℝ
      (d.crossedCubicStateInverse hr₀r₁ hr₀a hr₁a) 0 := by
  let e := d.crossedCubicStateMap_contDiffAt.toOpenPartialHomeomorph
    d.crossedCubicStateMap
      (d.hasFDerivAt_crossedCubicStateMap hr₀r₁ hr₀a hr₁a) (by simp)
  have hx : (0 : SixNodeQuadraticGcdCrossedStateSource) ∈ e.source :=
    d.crossedCubicStateMap_contDiffAt.mem_toOpenPartialHomeomorph_source
      (d.hasFDerivAt_crossedCubicStateMap hr₀r₁ hr₀a hr₁a) (by simp)
  have hderiv : fderiv ℝ d.crossedCubicStateMap 0 =
      (d.crossedCubicStateLinearEquiv hr₀r₁ hr₀a hr₁a :
        SixNodeQuadraticGcdCrossedStateSource →L[ℝ]
          SixNodeQuadraticGcdCubicStateTarget) :=
    (d.hasFDerivAt_crossedCubicStateMap hr₀r₁ hr₀a hr₁a).fderiv
  have hinv := e.analyticAt_symm' hx d.crossedCubicStateMap_analyticAt hderiv
  have he0 : e (0 : SixNodeQuadraticGcdCrossedStateSource) = 0 := by
    change d.crossedCubicStateMap 0 = 0
    exact d.crossedCubicStateMap_zero
  rw [he0] at hinv
  simpa only [crossedCubicStateInverse, e,
    ContDiffAt.toOpenPartialHomeomorph, ContDiffAt.localInverse,
    HasStrictFDerivAt.localInverse_def] using hinv

/-- The signed-amplitude parameterization of the physical weights is
analytic at the origin. -/
theorem analyticAt_sixNodeSignedEndpointParameterizedWeight
    (base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointParameterizedWeight base gamma beta pivot) 0 := by
  let reorder : SixNodeSignedEndpointParameterizedSource gamma beta →
      SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun p ↦ (p.2, p.1)
  have hreorder : AnalyticAt ℝ reorder 0 := by
    exact analyticAt_snd.prod analyticAt_fst
  have houter := analyticAt_sixNodeSignedEndpointWeight
    base gamma beta pivot (reorder 0)
  change AnalyticAt ℝ
    ((sixNodeSignedEndpointWeight base gamma beta pivot) ∘ reorder) 0
  exact houter.comp hreorder

/-- The collision-safe physical cubic-state map is analytic. -/
theorem analyticAt_sixNodeQuadraticGcdCubicStateMap
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0) :
    AnalyticAt ℝ
      (sixNodeQuadraticGcdCubicStateMap lam base gamma beta pivot) 0 := by
  let Source := SixNodeSignedEndpointParameterizedSource gamma beta
  let W := sixNodeSignedEndpointParameterizedWeight
    base gamma beta pivot
  have hW : AnalyticAt ℝ W 0 :=
    analyticAt_sixNodeSignedEndpointParameterizedWeight
      base gamma beta pivot
  have hW0 : W 0 = base :=
    sixNodeSignedEndpointParameterizedWeight_zero base gamma beta pivot
  have hcoeff : AnalyticAt ℝ
      (fun p : Source ↦ fun j : Fin 3 ↦
        (sixNodeCanonicalCubic lam (W p)).coeff (j : ℕ) -
          (sixNodeCanonicalCubic lam base).coeff (j : ℕ)) 0 := by
    rw [analyticAt_pi_iff]
    intro j
    have houter : AnalyticAt ℝ
        (fun w : Fin 6 → ℝ ↦
          (sixNodeCanonicalCubic lam w).coeff (j : ℕ)) (W 0) := by
      rw [hW0]
      exact analyticAt_sixNodeCanonicalCubic_coeff hdet (j : ℕ)
    exact (houter.comp hW).sub analyticAt_const
  have hamp : AnalyticAt ℝ (fun p : Source ↦ p.1) 0 := analyticAt_fst
  exact hamp.prod hcoeff

/-- The physical source expressed in crossed coordinates is analytic. -/
theorem crossedActualSourceChart_analyticAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0) :
    AnalyticAt ℝ
      (d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
        lam base gamma beta pivot) 0 := by
  have hinner := analyticAt_sixNodeQuadraticGcdCubicStateMap
    (gamma := gamma) (beta := beta) (pivot := pivot) hdet
  have houter : AnalyticAt ℝ
      (d.crossedCubicStateInverse hr₀r₁ hr₀a hr₁a)
      (sixNodeQuadraticGcdCubicStateMap
        lam base gamma beta pivot 0) := by
    simpa only [sixNodeQuadraticGcdCubicStateMap_zero] using
      d.crossedCubicStateInverse_analyticAt hr₀r₁ hr₀a hr₁a
  exact houter.comp hinner

/-- The preliminary lower raw crossing chart is analytic. -/
theorem lowerRawCrossedPreChart_analyticAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0) :
    AnalyticAt ℝ
      (d.lowerRawCrossedPreChart hr₀r₁ hr₀a hr₁a
        lam base gamma beta pivot) 0 := by
  have hraw : AnalyticAt ℝ
      (fun p : SixNodeQuadraticGcdRawSource gamma beta ↦
        sixNodeQuadraticGcdLowerRawSourceLinearEquiv gamma beta p) 0 :=
    (sixNodeQuadraticGcdLowerRawSourceLinearEquiv gamma beta).analyticAt 0
  have houter := d.crossedActualSourceChart_analyticAt
    hr₀r₁ hr₀a hr₁a (gamma := gamma) (beta := beta) (pivot := pivot) hdet
  have hmiddle : AnalyticAt ℝ
      (fun p : SixNodeQuadraticGcdRawSource gamma beta ↦
        d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
          lam base gamma beta pivot
            (sixNodeQuadraticGcdLowerRawSourceLinearEquiv gamma beta p)) 0 := by
    exact AnalyticAt.comp
      (f := fun p : SixNodeQuadraticGcdRawSource gamma beta ↦
        sixNodeQuadraticGcdLowerRawSourceLinearEquiv gamma beta p)
      (g := d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
        lam base gamma beta pivot) houter hraw
  have hout : AnalyticAt ℝ
      (sixNodeQuadraticGcdLowerCrossedCoordLinearEquiv :
        SixNodeQuadraticGcdCrossedStateSource →
          HorizontalNormalCrossingCoord ℝ)
      (d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
        lam base gamma beta pivot
          (sixNodeQuadraticGcdLowerRawSourceLinearEquiv gamma beta 0)) := by
    simpa using
      (sixNodeQuadraticGcdLowerCrossedCoordLinearEquiv.analyticAt 0)
  exact AnalyticAt.comp
    (f := fun p : SixNodeQuadraticGcdRawSource gamma beta ↦
      d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
        lam base gamma beta pivot
          (sixNodeQuadraticGcdLowerRawSourceLinearEquiv gamma beta p))
    (g := sixNodeQuadraticGcdLowerCrossedCoordLinearEquiv) hout hmiddle

/-- The preliminary upper raw crossing chart is analytic. -/
theorem upperRawCrossedPreChart_analyticAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0) :
    AnalyticAt ℝ
      (d.upperRawCrossedPreChart hr₀r₁ hr₀a hr₁a
        lam base gamma beta pivot) 0 := by
  have hraw : AnalyticAt ℝ
      (fun p : SixNodeQuadraticGcdRawSource gamma beta ↦
        sixNodeQuadraticGcdUpperRawSourceLinearEquiv gamma beta p) 0 :=
    (sixNodeQuadraticGcdUpperRawSourceLinearEquiv gamma beta).analyticAt 0
  have houter := d.crossedActualSourceChart_analyticAt
    hr₀r₁ hr₀a hr₁a (gamma := gamma) (beta := beta) (pivot := pivot) hdet
  have hmiddle : AnalyticAt ℝ
      (fun p : SixNodeQuadraticGcdRawSource gamma beta ↦
        d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
          lam base gamma beta pivot
            (sixNodeQuadraticGcdUpperRawSourceLinearEquiv gamma beta p)) 0 := by
    exact AnalyticAt.comp
      (f := fun p : SixNodeQuadraticGcdRawSource gamma beta ↦
        sixNodeQuadraticGcdUpperRawSourceLinearEquiv gamma beta p)
      (g := d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
        lam base gamma beta pivot) houter hraw
  have hout : AnalyticAt ℝ
      (sixNodeQuadraticGcdUpperCrossedCoordLinearEquiv :
        SixNodeQuadraticGcdCrossedStateSource →
          HorizontalNormalCrossingCoord ℝ)
      (d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
        lam base gamma beta pivot
          (sixNodeQuadraticGcdUpperRawSourceLinearEquiv gamma beta 0)) := by
    simpa using
      (sixNodeQuadraticGcdUpperCrossedCoordLinearEquiv.analyticAt 0)
  exact AnalyticAt.comp
    (f := fun p : SixNodeQuadraticGcdRawSource gamma beta ↦
      d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
        lam base gamma beta pivot
          (sixNodeQuadraticGcdUpperRawSourceLinearEquiv gamma beta p))
    (g := sixNodeQuadraticGcdUpperCrossedCoordLinearEquiv) hout hmiddle

end SixNodeQuadraticGcdSplitRootData

/-- Replacing the last chart coordinate by an analytic scalar preserves
analyticity. -/
theorem primaryStraightenedChart_analyticAt
    {E P : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {prechart : E → HorizontalNormalCrossingCoord P}
    {primary : E → ℝ} {x₀ : E}
    (hpre : AnalyticAt ℝ prechart x₀)
    (hprimary : AnalyticAt ℝ primary x₀) :
    AnalyticAt ℝ (primaryStraightenedChart prechart primary) x₀ := by
  exact (analyticAt_fst.comp hpre).prod hprimary

namespace SixNodeQuadraticGcdSplitRootData

/-- Analyticity of the concrete lower primary-straightened chart. -/
theorem lowerPrimaryStraightenedChart_analyticAt
    {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    AnalyticAt ℝ
      (primaryStraightenedChart
        (d.lowerRawCrossedPreChart hr₀r₁ hr₀a hr₁a
          lam base gamma beta pivot)
        (sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot)) 0 := by
  apply primaryStraightenedChart_analyticAt
  · exact d.lowerRawCrossedPreChart_analyticAt hr₀r₁ hr₀a hr₁a hdet
  · exact analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta

/-- Analyticity of the concrete upper primary-straightened chart. -/
theorem upperPrimaryStraightenedChart_analyticAt
    {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    AnalyticAt ℝ
      (primaryStraightenedChart
        (d.upperRawCrossedPreChart hr₀r₁ hr₀a hr₁a
          lam base gamma beta pivot)
        (sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot)) 0 := by
  apply primaryStraightenedChart_analyticAt
  · exact d.upperRawCrossedPreChart_analyticAt hr₀r₁ hr₀a hr₁a hdet
  · exact analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta

end SixNodeQuadraticGcdSplitRootData

end

end ProofProject
