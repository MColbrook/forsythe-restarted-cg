module

public import ProofProject.SixNodeSignedSourceReturnedNormalPositiveColon
public import ProofProject.SixNodeSignedSourceColonBasePromotion

@[expose] public section


/-!
# Actual returned-normal germ skeleton

This module gives the parts of the collision-local calculation
which already follow from the signed source, without a factor-chart
inverse. In the raw lower and upper collision orderings we prove:

* exact vanishing of the returned normal on the deleted-support component;
* vanishing of the complete first derivative of `returned - current`.

The remaining passage from these pointwise/symbolic facts to ordinary
membership in the square of the two intrinsic normal generators, followed
by the reduced horizontal colon calculation, is exposed by
`SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairData` below. No assertion of
that still-missing local algebra is made here.
-/

namespace ProofProject

noncomputable section

open Filter Set

set_option maxHeartbeats 5000000

/-! ## Actual deleted-component incidence in raw collision order -/

/-- Lower ordering: on `y = 0`, vanishing of the current lower normal
forces vanishing of the returned lower normal. -/
theorem
    eventually_sixNodeSignedEndpointLowerRawReturnedNormal_eq_zero_on_reducedFace
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    ∀ᶠ p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ
        in nhds 0,
      sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot (p, 0) = 0 →
        sixNodeSignedEndpointLowerRawReturnedNormal
            lam base gamma beta pivot (p, 0) = 0 := by
  have hface :=
    eventually_sixNodeSignedEndpointReturnedLowerMovingNormal_eq_zero_on_upperFace
      (pivot := pivot) hlam hgb hbp horder hbaseGamma hbaseBeta
        hdet henergy hdetNext henergyNext hsum hfixed
  simpa only [sixNodeSignedEndpointLowerRawPrimaryNormal,
    sixNodeSignedEndpointLowerRawReturnedNormal,
    sixNodeSignedEndpointLowerRawColonPack] using hface

/-- Reflected upper ordering: on `x = 0`, vanishing of the current upper
normal forces vanishing of the returned upper normal. -/
theorem
    eventually_sixNodeSignedEndpointUpperRawReturnedNormal_eq_zero_on_reducedFace
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    ∀ᶠ p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ
        in nhds 0,
      sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot (p, 0) = 0 →
        sixNodeSignedEndpointUpperRawReturnedNormal
            lam base gamma beta pivot (p, 0) = 0 := by
  have hface :=
    eventually_sixNodeSignedEndpointReturnedUpperMovingNormal_eq_zero_on_lowerFace
      (pivot := pivot) hlam hgb hgp horder hbaseGamma hbaseBeta
        hdet henergy hdetNext henergyNext hsum hfixed
  simpa only [sixNodeSignedEndpointUpperRawPrimaryNormal,
    sixNodeSignedEndpointUpperRawReturnedNormal,
    sixNodeSignedEndpointUpperRawColonPack] using hface

/-! ## Actual complete first jet in raw collision order -/

/-- The lower and upper raw returned-minus-current germs have zero complete
first derivative. This is boundary estimates before promotion from the ambient maximal
ideal square to the ordinary square of the two intrinsic normals. -/
theorem
    fderiv_sixNodeSignedEndpointRawReturnedNormalIncrements_eq_zero
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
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
    fderiv ℝ
          (fun p :
              (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
            sixNodeSignedEndpointLowerRawReturnedNormal
                lam base gamma beta pivot p -
              sixNodeSignedEndpointLowerRawPrimaryNormal
                lam base gamma beta pivot p) 0 = 0 ∧
      fderiv ℝ
          (fun p :
              (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
            sixNodeSignedEndpointUpperRawReturnedNormal
                lam base gamma beta pivot p -
              sixNodeSignedEndpointUpperRawPrimaryNormal
                lam base gamma beta pivot p) 0 = 0 := by
  let Raw := (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
  let Source := SixNodeSignedEndpointParameterizedSource gamma beta
  let lowerReorder : Raw → Source := fun p ↦ ((p.1.2, p.2), p.1.1)
  let upperReorder : Raw → Source := fun p ↦ ((p.2, p.1.2), p.1.1)
  let lower : Source → ℝ := fun p ↦
    sixNodeSignedEndpointReturnedLowerMovingNormal
          lam base gamma beta pivot (p.2, p.1) -
      sixNodeSignedEndpointCurrentLowerMovingNormal
          lam base gamma beta pivot (p.2, p.1)
  let upper : Source → ℝ := fun p ↦
    sixNodeSignedEndpointReturnedUpperMovingNormal
          lam base gamma beta pivot (p.2, p.1) -
      sixNodeSignedEndpointCurrentUpperMovingNormal
          lam base gamma beta pivot (p.2, p.1)
  have hsource :=
    fderiv_sixNodeSignedEndpointParameterizedReturnedMovingNormalIncrements_eq_zero
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hbaseRetained hsum
        hdet henergy hdetNext henergyNext hfixed
  have hlowerReorder : DifferentiableAt ℝ lowerReorder 0 := by
    dsimp only [lowerReorder]
    fun_prop
  have hupperReorder : DifferentiableAt ℝ upperReorder 0 := by
    dsimp only [upperReorder]
    fun_prop
  have hlower : DifferentiableAt ℝ lower 0 := by
    have ha :=
      analyticAt_sixNodeSignedEndpointParameterizedReturnedMovingNormalIncrements
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
          hbaseGamma hbaseBeta
    exact ha.1.differentiableAt
  have hupper : DifferentiableAt ℝ upper 0 := by
    have ha :=
      analyticAt_sixNodeSignedEndpointParameterizedReturnedMovingNormalIncrements
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
          hbaseGamma hbaseBeta
    exact ha.2.differentiableAt
  have hlowerZero : lowerReorder 0 = 0 := rfl
  have hupperZero : upperReorder 0 = 0 := rfl
  constructor
  · have hcomp := fderiv_comp (0 : Raw) hlower hlowerReorder
    have hsourceLower : fderiv ℝ lower 0 = 0 := by
      simpa only [lower] using hsource.1
    rw [hlowerZero, hsourceLower] at hcomp
    have hcompZero : fderiv ℝ (lower ∘ lowerReorder) 0 = 0 :=
      hcomp.trans (ContinuousLinearMap.zero_comp _)
    have hfun :
        (fun p : Raw ↦
          sixNodeSignedEndpointLowerRawReturnedNormal
                lam base gamma beta pivot p -
            sixNodeSignedEndpointLowerRawPrimaryNormal
                lam base gamma beta pivot p) = lower ∘ lowerReorder := by
      funext p
      rfl
    rw [hfun]
    exact hcompZero
  · have hcomp := fderiv_comp (0 : Raw) hupper hupperReorder
    have hsourceUpper : fderiv ℝ upper 0 = 0 := by
      simpa only [upper] using hsource.2
    rw [hupperZero, hsourceUpper] at hcomp
    have hcompZero : fderiv ℝ (upper ∘ upperReorder) 0 = 0 :=
      hcomp.trans (ContinuousLinearMap.zero_comp _)
    have hfun :
        (fun p : Raw ↦
          sixNodeSignedEndpointUpperRawReturnedNormal
                lam base gamma beta pivot p -
            sixNodeSignedEndpointUpperRawPrimaryNormal
                lam base gamma beta pivot p) = upper ∘ upperReorder := by
      funext p
      rfl
    rw [hfun]
    exact hcompZero

/-! ## Hypotheses for the transverse product identities -/

/-- The ordinary intrinsic-square and reduced-colon witnesses for both
reflected endpoint orderings, including the exact base coefficient.

This is a data structure rather than an asserted theorem: constructing it
from the actual source is exactly the remaining collision-stratum algebra.
All regularity, incidence, symmetry, and ambient first-jet facts needed
before that algebra are proved above or in the imported source modules. -/
structure SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairData
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (rho sigma : ℝ) where
  lowerQuad :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  lowerCross :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  lowerB :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  lowerColonAmp :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  lowerColonPrimary :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  lowerQuad_continuousAt : ContinuousAt lowerQuad 0
  lowerCross_continuousAt : ContinuousAt lowerCross 0
  lowerColonAmp_contDiffAt : ContDiffAt ℝ 2 lowerColonAmp 0
  lowerColonPrimary_continuousAt : ContinuousAt lowerColonPrimary 0
  lower_intrinsicSquare : ∀ᶠ p in nhds 0,
    sixNodeSignedEndpointLowerRawReturnedNormal
          lam base gamma beta pivot p -
        sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot p =
      sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot p ^ 2 * lowerQuad p +
        sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot p *
          sixNodeSignedEndpointLowerRawOppositeNormal
            lam base gamma beta pivot p * lowerCross p +
        sixNodeSignedEndpointLowerRawOppositeNormal
            lam base gamma beta pivot p ^ 2 * lowerB p
  lower_reducedColon : ∀ᶠ p in nhds 0,
    lowerB p = p.2 * lowerColonAmp p +
      sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot p * lowerColonPrimary p
  lower_transverseBase : fderiv ℝ lowerColonAmp 0 (0, 1) =
    sixNodeLowerReturnedNormalRegularizedTransverseCoefficient
      lam (sixNodeCanonicalCubic lam base)
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
        (threeStepWeightEnergy lam base) rho sigma
  upperQuad :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  upperCross :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  upperB :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  upperColonAmp :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  upperColonPrimary :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  upperQuad_continuousAt : ContinuousAt upperQuad 0
  upperCross_continuousAt : ContinuousAt upperCross 0
  upperColonAmp_contDiffAt : ContDiffAt ℝ 2 upperColonAmp 0
  upperColonPrimary_continuousAt : ContinuousAt upperColonPrimary 0
  upper_intrinsicSquare : ∀ᶠ p in nhds 0,
    sixNodeSignedEndpointUpperRawReturnedNormal
          lam base gamma beta pivot p -
        sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot p =
      sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot p ^ 2 * upperQuad p +
        sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot p *
          sixNodeSignedEndpointUpperRawOppositeNormal
            lam base gamma beta pivot p * upperCross p +
        sixNodeSignedEndpointUpperRawOppositeNormal
            lam base gamma beta pivot p ^ 2 * upperB p
  upper_reducedColon : ∀ᶠ p in nhds 0,
    upperB p = p.2 * upperColonAmp p +
      sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot p * upperColonPrimary p
  upper_transverseBase : fderiv ℝ upperColonAmp 0 (0, 1) =
    sixNodeUpperReturnedNormalRegularizedTransverseCoefficient
      lam (sixNodeCanonicalCubic lam base)
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
        (threeStepWeightEnergy lam base) rho sigma

/-- Simultaneous canonical endpoint-colon output. -/
structure SixNodeSignedEndpointCanonicalReturnedNormalPair
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (rho sigma : ℝ) where
  lowerR :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  lowerQ :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  upperR :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  upperQ :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  lowerR_continuousAt : ContinuousAt lowerR 0
  lowerQ_continuousAt : ContinuousAt lowerQ 0
  lowerR_zero : lowerR 0 = 1
  lowerQ_zero : lowerQ 0 =
    sixNodeLowerReturnedNormalRegularizedTransverseCoefficient
      lam (sixNodeCanonicalCubic lam base)
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
        (threeStepWeightEnergy lam base) rho sigma
  lower_identity : ∀ᶠ p in nhds 0,
    sixNodeSignedEndpointLowerRawReturnedNormal
          lam base gamma beta pivot p =
      sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot p * lowerR p +
        p.2 ^ 2 *
          sixNodeSignedEndpointLowerRawOppositeNormal
            lam base gamma beta pivot p ^ 2 * lowerQ p
  upperR_continuousAt : ContinuousAt upperR 0
  upperQ_continuousAt : ContinuousAt upperQ 0
  upperR_zero : upperR 0 = 1
  upperQ_zero : upperQ 0 =
    sixNodeUpperReturnedNormalRegularizedTransverseCoefficient
      lam (sixNodeCanonicalCubic lam base)
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
        (threeStepWeightEnergy lam base) rho sigma
  upper_identity : ∀ᶠ p in nhds 0,
    sixNodeSignedEndpointUpperRawReturnedNormal
          lam base gamma beta pivot p =
      sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot p * upperR p +
        p.2 ^ 2 *
          sixNodeSignedEndpointUpperRawOppositeNormal
            lam base gamma beta pivot p ^ 2 * upperQ p

/-- The paired data determine both canonical endpoint-colon germs and their base values. -/
theorem
    nonempty_sixNodeSignedEndpointCanonicalReturnedNormalPair_of_twoFaceReturnPairData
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
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    {rho sigma : ℝ}
    (d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairData
      lam base gamma beta pivot rho sigma) :
    Nonempty (SixNodeSignedEndpointCanonicalReturnedNormalPair
      lam base gamma beta pivot rho sigma) := by
  let lowerF := sixNodeSignedEndpointLowerRawReturnedNormal
    lam base gamma beta pivot
  let lowerZ := sixNodeSignedEndpointLowerRawPrimaryNormal
    lam base gamma beta pivot
  let lowerS := sixNodeSignedEndpointLowerRawOppositeNormal
    lam base gamma beta pivot
  let upperF := sixNodeSignedEndpointUpperRawReturnedNormal
    lam base gamma beta pivot
  let upperZ := sixNodeSignedEndpointUpperRawPrimaryNormal
    lam base gamma beta pivot
  let upperS := sixNodeSignedEndpointUpperRawOppositeNormal
    lam base gamma beta pivot
  have hlowerZ : ContinuousAt lowerZ 0 :=
    (analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).continuousAt
  have hlowerS : ContinuousAt lowerS 0 :=
    (analyticAt_sixNodeSignedEndpointLowerRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).continuousAt
  have hupperZ : ContinuousAt upperZ 0 :=
    (analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).continuousAt
  have hupperS : ContinuousAt upperS 0 :=
    (analyticAt_sixNodeSignedEndpointUpperRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).continuousAt
  have hnormZero := sixNodeSignedEndpointRawMovingNormals_origin_eq_zero
    (pivot := pivot) hlam hdet henergy hfixed hgb hbaseGamma hbaseBeta
  have hlowerFEven :
      (fun p :
          (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        lowerF (p.1, -p.2)) =ᶠ[nhds 0] lowerF := by
    filter_upwards [] with p
    exact (sixNodeSignedEndpointReturnedMovingNormals_neg_upper
      lam base gamma beta pivot p.1.1 p.1.2 p.2).1
  have hlowerZEven :
      (fun p :
          (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        lowerZ (p.1, -p.2)) =ᶠ[nhds 0] lowerZ := by
    filter_upwards [] with p
    exact sixNodeSignedEndpointLowerRawPrimaryNormal_neg_opposite
      lam base gamma beta pivot p
  have hlowerSEven :
      (fun p :
          (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        lowerS (p.1, -p.2)) =ᶠ[nhds 0] lowerS := by
    filter_upwards [] with p
    exact (sixNodeSignedEndpointCurrentMovingNormals_neg_upper
      lam base gamma beta pivot p.1.1 p.1.2 p.2).2
  have hupperFEven :
      (fun p :
          (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        upperF (p.1, -p.2)) =ᶠ[nhds 0] upperF := by
    filter_upwards [] with p
    exact (sixNodeSignedEndpointReturnedMovingNormals_neg_lower
      lam base gamma beta pivot p.1.1 p.2 p.1.2).2
  have hupperZEven :
      (fun p :
          (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        upperZ (p.1, -p.2)) =ᶠ[nhds 0] upperZ := by
    filter_upwards [] with p
    exact sixNodeSignedEndpointUpperRawPrimaryNormal_neg_opposite
      lam base gamma beta pivot p
  have hupperSEven :
      (fun p :
          (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        upperS (p.1, -p.2)) =ᶠ[nhds 0] upperS := by
    filter_upwards [] with p
    exact (sixNodeSignedEndpointCurrentMovingNormals_neg_lower
      lam base gamma beta pivot p.1.1 p.2 p.1.2).1
  have hcenter :
      ((0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ),
          (0 : ℝ)) =
        (0 : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) :=
    rfl
  obtain ⟨lowerR, lowerQ, hlowerR, hlowerQ, hlowerRZero,
      hlowerQZero, hlowerIdentity⟩ :=
    exists_continuousAt_even_quadratic_sq_colon_with_transverse_base
      (p₀ := (0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ))
      (by simpa only [hcenter] using hlowerZ)
      (by simpa only [hcenter] using hlowerS)
      (by simpa only [hcenter] using d.lowerQuad_continuousAt)
      (by simpa only [hcenter] using d.lowerCross_continuousAt)
      (by simpa only [hcenter] using d.lowerColonAmp_contDiffAt)
      (by simpa only [hcenter] using d.lowerColonPrimary_continuousAt)
      (by simpa only [hcenter, lowerZ] using hnormZero.1)
      (by simpa only [hcenter, lowerS] using hnormZero.2.1)
      (by simpa only [hcenter, lowerF, lowerZ, lowerS] using
        d.lower_intrinsicSquare)
      (by simpa only [hcenter, lowerZ] using d.lower_reducedColon)
      (by simpa only [hcenter] using hlowerFEven)
      (by simpa only [hcenter] using hlowerZEven)
      (by simpa only [hcenter] using hlowerSEven)
  simp only [hcenter] at hlowerR hlowerQ hlowerRZero hlowerQZero hlowerIdentity
  obtain ⟨upperR, upperQ, hupperR, hupperQ, hupperRZero,
      hupperQZero, hupperIdentity⟩ :=
    exists_continuousAt_even_quadratic_sq_colon_with_transverse_base
      (p₀ := (0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ))
      (by simpa only [hcenter] using hupperZ)
      (by simpa only [hcenter] using hupperS)
      (by simpa only [hcenter] using d.upperQuad_continuousAt)
      (by simpa only [hcenter] using d.upperCross_continuousAt)
      (by simpa only [hcenter] using d.upperColonAmp_contDiffAt)
      (by simpa only [hcenter] using d.upperColonPrimary_continuousAt)
      (by simpa only [hcenter, upperZ] using hnormZero.2.2.1)
      (by simpa only [hcenter, upperS] using hnormZero.2.2.2)
      (by simpa only [hcenter, upperF, upperZ, upperS] using
        d.upper_intrinsicSquare)
      (by simpa only [hcenter, upperZ] using d.upper_reducedColon)
      (by simpa only [hcenter] using hupperFEven)
      (by simpa only [hcenter] using hupperZEven)
      (by simpa only [hcenter] using hupperSEven)
  simp only [hcenter] at hupperR hupperQ hupperRZero hupperQZero hupperIdentity
  refine ⟨{
    lowerR := lowerR
    lowerQ := lowerQ
    upperR := upperR
    upperQ := upperQ
    lowerR_continuousAt := hlowerR
    lowerQ_continuousAt := hlowerQ.continuousAt
    lowerR_zero := hlowerRZero
    lowerQ_zero := hlowerQZero.trans d.lower_transverseBase
    lower_identity := by
      simpa only [lowerF, lowerZ, lowerS] using hlowerIdentity
    upperR_continuousAt := hupperR
    upperQ_continuousAt := hupperQ.continuousAt
    upperR_zero := hupperRZero
    upperQ_zero := hupperQZero.trans d.upper_transverseBase
    upper_identity := by
      simpa only [upperF, upperZ, upperS] using hupperIdentity }⟩
end

end ProofProject
