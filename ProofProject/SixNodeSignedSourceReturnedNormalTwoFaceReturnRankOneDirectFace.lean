module

public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnRankOneConormal

@[expose] public section


/-!
# Quadratic-gcd direct-face adapter

The degree-two common-factor calculation proves that both scalar primary
endpoint normals remain submersions, although their pair has rank one.
This file feeds that fact into the direct smooth-colon constructor.

Consequently the only rank-one inputs retained here are the actual
ordinary-square coefficients and vanishing of their opposite-square
coefficients on the corresponding primary faces. No conormal or division
hypothesis remains in this interface, and remains
separate.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

/-- The exact ordinary-square/face-incidence data needed on the
quadratic-gcd stratum after both scalar primary conormals have been proved
nonzero. -/
structure SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairRankOneSquareFaceData
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) where
  lowerQuad :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  lowerCross :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  lowerB :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  lowerQuad_continuousAt : ContinuousAt lowerQuad 0
  lowerCross_continuousAt : ContinuousAt lowerCross 0
  lowerB_contDiffAt : ContDiffAt ℝ 4 lowerB 0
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
  lowerB_zero_on_primaryFace :
    ∀ᶠ p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ
        in nhds 0,
      sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot (p, 0) = 0 →
        lowerB (p, 0) = 0
  upperQuad :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  upperCross :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  upperB :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  upperQuad_continuousAt : ContinuousAt upperQuad 0
  upperCross_continuousAt : ContinuousAt upperCross 0
  upperB_contDiffAt : ContDiffAt ℝ 4 upperB 0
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
  upperB_zero_on_primaryFace :
    ∀ᶠ p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ
        in nhds 0,
      sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot (p, 0) = 0 →
        upperB (p, 0) = 0

/-- On the quadratic-gcd stratum, ordinary-square membership and the two
coefficient face vanishings construct every field except the
two exact identifications. The scalar reduced-colon divisions are
fully automatic. -/
theorem
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_quadratic_gcd_squareFaceData
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {G A B : Polynomial ℝ}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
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
          Polynomial.C (threeStepWeightEnergy lam base))
    (hG : Polynomial.IsMonicOfDegree G 2)
    (hA : Polynomial.IsMonicOfDegree A 1)
    (hB : Polynomial.IsMonicOfDegree B 1)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B)
    (d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairRankOneSquareFaceData
      lam base gamma beta pivot) :
    Nonempty (SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot) := by
  obtain ⟨hlowerSubmersion, hupperSubmersion⟩ :=
    sixNodeSignedEndpointRawPrimaryHorizontal_fderiv_ne_of_quadratic_gcd
      hlam hgb hgp hbp horder hbaseGamma hbaseBeta hbaseRetained hsum
        hdet henergy hdetNext henergyNext hfixed hG hA hB hPA hQB hcoprime
  apply
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_directFaceData
      hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta
  exact {
    lowerQuad := d.lowerQuad
    lowerCross := d.lowerCross
    lowerB := d.lowerB
    lowerQuad_continuousAt := d.lowerQuad_continuousAt
    lowerCross_continuousAt := d.lowerCross_continuousAt
    lowerB_contDiffAt := d.lowerB_contDiffAt
    lower_intrinsicSquare := d.lower_intrinsicSquare
    lowerPrimaryFace_fderiv_ne := hlowerSubmersion
    lowerB_zero_on_primaryFace := d.lowerB_zero_on_primaryFace
    upperQuad := d.upperQuad
    upperCross := d.upperCross
    upperB := d.upperB
    upperQuad_continuousAt := d.upperQuad_continuousAt
    upperCross_continuousAt := d.upperCross_continuousAt
    upperB_contDiffAt := d.upperB_contDiffAt
    upper_intrinsicSquare := d.upper_intrinsicSquare
    upperPrimaryFace_fderiv_ne := hupperSubmersion
    upperB_zero_on_primaryFace := d.upperB_zero_on_primaryFace }

end

end ProofProject
