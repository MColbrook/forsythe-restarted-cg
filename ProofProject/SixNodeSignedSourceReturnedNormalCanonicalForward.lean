module

public import ProofProject.SixNodeSignedSourceColonBasePromotion
public import ProofProject.SixNodeSignedSourceReturnedNormalFixedExpansion

@[expose] public section


/-!
# Fixed returned-normal expansion from the concrete witnesses

This file is the final source-local adapter for the collision case. Its
inputs are precisely the ordinary intrinsic-square expansion and the
horizontal reduced-colon representative. The base-preserving promotion
constructs the canonical endpoint colon coefficient, and the endpoint-safe
sign calculation immediately gives the fixed-m forward inequality.

No coprimality hypothesis is used: the two witness identities are exactly
the hypothesis at a proper common-factor collision.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 4000000

/-- The actual lower returned normal expands by every fixed multiplier
`m < 1` once the concrete intrinsic-square and reduced-colon witnesses,
including their transverse base derivative, have been supplied. -/
theorem
    eventually_sixNodeSignedEndpointLowerRawReturnedNormal_fixedMultiplier_of_intrinsicSquare_and_reducedColon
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
    {quad cross b colonAmp colonPrimary :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ}
    (hquad : ContinuousAt quad 0)
    (hcross : ContinuousAt cross 0)
    (hcolonAmp : ContDiffAt ℝ 2 colonAmp 0)
    (hcolonPrimary : ContinuousAt colonPrimary 0)
    (hsquare : ∀ᶠ p in nhds 0,
      sixNodeSignedEndpointLowerRawReturnedNormal
            lam base gamma beta pivot p -
          sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot p =
        sixNodeSignedEndpointLowerRawPrimaryNormal
              lam base gamma beta pivot p ^ 2 * quad p +
          sixNodeSignedEndpointLowerRawPrimaryNormal
              lam base gamma beta pivot p *
            sixNodeSignedEndpointLowerRawOppositeNormal
              lam base gamma beta pivot p * cross p +
          sixNodeSignedEndpointLowerRawOppositeNormal
              lam base gamma beta pivot p ^ 2 * b p)
    (hcolon : ∀ᶠ p in nhds 0,
      b p = p.2 * colonAmp p +
        sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot p * colonPrimary p)
    (htransverse : 0 < fderiv ℝ colonAmp 0 (0, 1))
    {m : ℝ} (hm : m < 1) :
    ∀ᶠ p in nhds 0,
      0 ≤ sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot p →
        m * sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot p ≤
          sixNodeSignedEndpointLowerRawReturnedNormal
            lam base gamma beta pivot p := by
  let F := sixNodeSignedEndpointLowerRawReturnedNormal
    lam base gamma beta pivot
  let z := sixNodeSignedEndpointLowerRawPrimaryNormal
    lam base gamma beta pivot
  let s := sixNodeSignedEndpointLowerRawOppositeNormal
    lam base gamma beta pivot
  have hz :=
    (analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext
        henergyNext hgb hbaseGamma hbaseBeta).continuousAt
  have hs :=
    (analyticAt_sixNodeSignedEndpointLowerRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext
        henergyNext hgb hbaseGamma hbaseBeta).continuousAt
  have hnorm₀ := sixNodeSignedEndpointRawMovingNormals_origin_eq_zero
    (pivot := pivot) hlam hdet henergy hfixed hgb
      hbaseGamma hbaseBeta
  have hFEven :
      (fun p :
          (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        F (p.1, -p.2)) =ᶠ[nhds 0] F := by
    filter_upwards [] with p
    exact (sixNodeSignedEndpointReturnedMovingNormals_neg_upper
      lam base gamma beta pivot p.1.1 p.1.2 p.2).1
  have hzEven :
      (fun p :
          (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        z (p.1, -p.2)) =ᶠ[nhds 0] z := by
    filter_upwards [] with p
    exact sixNodeSignedEndpointLowerRawPrimaryNormal_neg_opposite
      lam base gamma beta pivot p
  have hsEven :
      (fun p :
          (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        s (p.1, -p.2)) =ᶠ[nhds 0] s := by
    filter_upwards [] with p
    exact (sixNodeSignedEndpointCurrentMovingNormals_neg_upper
      lam base gamma beta pivot p.1.1 p.1.2 p.2).2
  have hcenter :
      ((0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ),
          (0 : ℝ)) =
        (0 : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) :=
    rfl
  obtain ⟨R, q, hR, hq, hR₀, hq₀, hform⟩ :=
    exists_continuousAt_even_quadratic_sq_colon_with_transverse_base
      (p₀ := (0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ))
      (by simpa only [hcenter] using hz)
      (by simpa only [hcenter] using hs)
      (by simpa only [hcenter] using hquad)
      (by simpa only [hcenter] using hcross)
      (by simpa only [hcenter] using hcolonAmp)
      (by simpa only [hcenter] using hcolonPrimary)
      (by simpa only [hcenter, z] using hnorm₀.1)
      (by simpa only [hcenter, s] using hnorm₀.2.1)
      (by simpa only [hcenter, F, z, s] using hsquare)
      (by simpa only [hcenter, z] using hcolon)
      (by simpa only [hcenter] using hFEven)
      (by simpa only [hcenter] using hzEven)
      (by simpa only [hcenter] using hsEven)
  simp only [hcenter] at hR hq hR₀ hq₀ hform
  have hqPos : 0 < q 0 := by
    rw [hq₀]
    exact htransverse
  exact
    eventually_sixNodeSignedEndpointLowerRawReturnedNormal_fixedMultiplier_of_positiveEndpointColon
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed
        hgb hbaseGamma hbaseBeta hR hR₀ hq.continuousAt hqPos
        (by simpa only [F, z, s] using hform) hm

/-- Reflected upper returned-normal expansion from the same concrete
ordinary-square and reduced-colon data. -/
theorem
    eventually_sixNodeSignedEndpointUpperRawReturnedNormal_fixedMultiplier_of_intrinsicSquare_and_reducedColon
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
    {quad cross b colonAmp colonPrimary :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ}
    (hquad : ContinuousAt quad 0)
    (hcross : ContinuousAt cross 0)
    (hcolonAmp : ContDiffAt ℝ 2 colonAmp 0)
    (hcolonPrimary : ContinuousAt colonPrimary 0)
    (hsquare : ∀ᶠ p in nhds 0,
      sixNodeSignedEndpointUpperRawReturnedNormal
            lam base gamma beta pivot p -
          sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot p =
        sixNodeSignedEndpointUpperRawPrimaryNormal
              lam base gamma beta pivot p ^ 2 * quad p +
          sixNodeSignedEndpointUpperRawPrimaryNormal
              lam base gamma beta pivot p *
            sixNodeSignedEndpointUpperRawOppositeNormal
              lam base gamma beta pivot p * cross p +
          sixNodeSignedEndpointUpperRawOppositeNormal
              lam base gamma beta pivot p ^ 2 * b p)
    (hcolon : ∀ᶠ p in nhds 0,
      b p = p.2 * colonAmp p +
        sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot p * colonPrimary p)
    (htransverse : 0 < fderiv ℝ colonAmp 0 (0, 1))
    {m : ℝ} (hm : m < 1) :
    ∀ᶠ p in nhds 0,
      0 ≤ sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot p →
        m * sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot p ≤
          sixNodeSignedEndpointUpperRawReturnedNormal
            lam base gamma beta pivot p := by
  let F := sixNodeSignedEndpointUpperRawReturnedNormal
    lam base gamma beta pivot
  let z := sixNodeSignedEndpointUpperRawPrimaryNormal
    lam base gamma beta pivot
  let s := sixNodeSignedEndpointUpperRawOppositeNormal
    lam base gamma beta pivot
  have hz :=
    (analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext
        henergyNext hgb hbaseGamma hbaseBeta).continuousAt
  have hs :=
    (analyticAt_sixNodeSignedEndpointUpperRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext
        henergyNext hgb hbaseGamma hbaseBeta).continuousAt
  have hnorm₀ := sixNodeSignedEndpointRawMovingNormals_origin_eq_zero
    (pivot := pivot) hlam hdet henergy hfixed hgb
      hbaseGamma hbaseBeta
  have hFEven :
      (fun p :
          (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        F (p.1, -p.2)) =ᶠ[nhds 0] F := by
    filter_upwards [] with p
    exact (sixNodeSignedEndpointReturnedMovingNormals_neg_lower
      lam base gamma beta pivot p.1.1 p.2 p.1.2).2
  have hzEven :
      (fun p :
          (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        z (p.1, -p.2)) =ᶠ[nhds 0] z := by
    filter_upwards [] with p
    exact sixNodeSignedEndpointUpperRawPrimaryNormal_neg_opposite
      lam base gamma beta pivot p
  have hsEven :
      (fun p :
          (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        s (p.1, -p.2)) =ᶠ[nhds 0] s := by
    filter_upwards [] with p
    exact (sixNodeSignedEndpointCurrentMovingNormals_neg_lower
      lam base gamma beta pivot p.1.1 p.2 p.1.2).1
  have hcenter :
      ((0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ),
          (0 : ℝ)) =
        (0 : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) :=
    rfl
  obtain ⟨R, q, hR, hq, hR₀, hq₀, hform⟩ :=
    exists_continuousAt_even_quadratic_sq_colon_with_transverse_base
      (p₀ := (0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ))
      (by simpa only [hcenter] using hz)
      (by simpa only [hcenter] using hs)
      (by simpa only [hcenter] using hquad)
      (by simpa only [hcenter] using hcross)
      (by simpa only [hcenter] using hcolonAmp)
      (by simpa only [hcenter] using hcolonPrimary)
      (by simpa only [hcenter, z] using hnorm₀.2.2.1)
      (by simpa only [hcenter, s] using hnorm₀.2.2.2)
      (by simpa only [hcenter, F, z, s] using hsquare)
      (by simpa only [hcenter, z] using hcolon)
      (by simpa only [hcenter] using hFEven)
      (by simpa only [hcenter] using hzEven)
      (by simpa only [hcenter] using hsEven)
  simp only [hcenter] at hR hq hR₀ hq₀ hform
  have hqPos : 0 < q 0 := by
    rw [hq₀]
    exact htransverse
  exact
    eventually_sixNodeSignedEndpointUpperRawReturnedNormal_fixedMultiplier_of_positiveEndpointColon
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed
        hgb hbaseGamma hbaseBeta hR hR₀ hq.continuousAt hqPos
        (by simpa only [F, z, s] using hform) hm

end

end ProofProject
