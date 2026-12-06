module

public import ProofProject.SixNodeUpperFaceCoefficientEndpointCoefficient
public import ProofProject.SixNodeUpperFaceCoefficientAllGcdFixedUnionSquare

@[expose] public section


/-!
# Actual signed source on all non-self-dual corner strata

The fixed-union square, endpoint recovery, and five-node sign transfer
are combined here. Neither a square-ideal premise nor a leading-sign
premise remains in the theorem.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 8000000

theorem exists_sixNodeUpperFaceCoefficient_signed_recovered_decomposition_of_nonSelfDual
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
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
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hself : sixNodeCanonicalCubic lam base ≠
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    ∃ coeffA coeffMixed f₂ : SixNodeUpperFaceCoefficientConcreteChart gamma beta → ℝ,
      AnalyticAt ℝ coeffA 0 ∧ coeffA 0 < 0 ∧
      AnalyticAt ℝ coeffMixed 0 ∧ AnalyticAt ℝ f₂ 0 ∧
      ∀ᶠ x in nhds 0,
        sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot x =
          sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot x *
              sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot x ^ 2 * coeffA x +
            sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot x * x.2 ^ 2 *
              sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot x *
              sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot x * coeffMixed x +
            x.2 ^ 2 * sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot x ^ 2 * f₂ x := by
  have hgap : lam 2 < lam beta := by
    rcases hbeta with rfl | rfl
    · exact hord.2.2.1
    · exact hord.2.2.1.trans hord.2.2.2.1
  have horder : lam gamma < lam beta := by
    rcases hgamma with rfl | rfl
    · exact hord.2.1.trans hgap
    · exact hgap
  have hH := sixNode_twoFace_base_energy_pos
    hbaseGamma hbaseBeta hbaseRetained henergy
  have hP := sixNode_twoFace_base_cubicSigns hord
    hbaseGamma hbaseBeta hbaseRetained hdet henergy hfixed
  have hsquare :=
    analyticPairSquareMembershipAt_sixNodeUpperFaceCoefficientRawSourceDifference_fixedUnion_of_nonSelfDual
      hord hgb hgp hbp horder hbaseGamma hbaseBeta hbaseRetained
        hsum hdet henergy hdetNext henergyNext hfixed hself
  obtain ⟨coeffA, coeffMixed, f₂, hA, hM, hF, hdecomp⟩ :=
    exists_sixNodeUpperFaceCoefficient_recovered_decomposition_of_fixedUnionSquare_and_endpoint_data
      hord hgamma hbeta hgb hgp hbaseGamma hbaseBeta
        hdet henergy hdetNext henergyNext horder hH hP hsquare
  refine ⟨coeffA, coeffMixed, f₂, hA, ?_, hM, hF, hdecomp⟩
  exact sixNodeUpperFaceCoefficient_recoveredCoefficient_neg_at_twoFace
    hord hgamma hbeta hgb hgp hbp hbaseGamma hbaseBeta
      hbaseRetained hsum hdet henergy hdetNext henergyNext hfixed hself hA hdecomp

end

end ProofProject
