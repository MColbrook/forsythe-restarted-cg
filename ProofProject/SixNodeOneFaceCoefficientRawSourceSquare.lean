module

public import ProofProject.SixNodeOneFaceCoefficientRawSource
public import ProofProject.SixNodeOneFaceRegularSquare
public import ProofProject.AnalyticOneFaceFixedUnionSquare

@[expose] public section


/-!
# Ordinary moving-normal squares for the actual edge sources

The complete normalized-return jets give analytic square membership, both
at a rank-two point and through a horizontal normal-crossing chart. These
are statements about the exact normalized weight return, not a formal jet.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 6000000

section RegularBase

variable {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {rho sigma : ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext : (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext : threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma)
    (hfixed : sixNodeCanonicalCubic lam base *
        sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hap : alpha ≠ pivot) (hbaseAlpha : base alpha = 0)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)

include hlam hdet henergy hdetNext henergyNext hK hrs hfixed
  hap hbaseAlpha hbaseRetained hsum

theorem analyticPairSquare_sixNodeOneFaceCoefficientRawSources_of_pairSubmersion
    (rankTwo : SixNodeOneFaceMovingNormalPairSubmersionData lam base alpha pivot) :
    AnalyticPairSquareMembershipAt (sixNodeOneFaceLowerFaceCoefficientRawSource lam base alpha pivot)
        (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
        (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot) 0 ∧
      AnalyticPairSquareMembershipAt (sixNodeOneFaceUpperFaceCoefficientRawSource lam base alpha pivot)
        (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
        (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot) 0 := by
  obtain ⟨hl, hu⟩ := analyticAt_sixNodeOneFaceCurrentMovingNormals
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext henergyNext hK hrs
  obtain ⟨hfl, hfu⟩ := analyticAt_sixNodeOneFaceCoefficientRawSources
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext henergyNext hK hrs hfixed
  have hz := sixNodeOneFace_movingNormals_origin_eq_zero
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hK hrs
  have hjets := eventually_sixNodeOneFaceCoefficientRawSources_zeroJets
    hlam hdet henergy hdetNext henergyNext hK hrs hfixed
      hap hbaseAlpha hbaseRetained hsum
  have hsurj : Function.Surjective
      ((fderiv ℝ (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot) 0).prod
        (fderiv ℝ (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot) 0)) := by
    rintro ⟨s, z⟩
    refine ⟨s • (rankTwo.upperVector, 0) + z • (rankTwo.lowerVector, 0), ?_⟩
    apply Prod.ext
    · change fderiv ℝ (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
        (sixNodeOneFaceWeightChartOrigin alpha)
        (s • (rankTwo.upperVector, 0) + z • (rankTwo.lowerVector, 0)) = s
      rw [map_add, map_smul, map_smul, rankTwo.upper_upper, rankTwo.upper_lower]
      simp
    · change fderiv ℝ (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
        (sixNodeOneFaceWeightChartOrigin alpha)
        (s • (rankTwo.upperVector, 0) + z • (rankTwo.lowerVector, 0)) = z
      rw [map_add, map_smul, map_smul, rankTwo.lower_upper, rankTwo.lower_lower]
      simp
  exact ⟨analyticPairSquareMembershipAt_of_pair_submersion hu hl hz.2.1 hz.1 hsurj hfl
      (hjets.mono fun x hx hux hlx ↦ (hx hlx hux).1),
    analyticPairSquareMembershipAt_of_pair_submersion hu hl hz.2.1 hz.1 hsurj hfu
      (hjets.mono fun x hx hux hlx ↦ (hx hlx hux).2)⟩

theorem analyticPairSquare_sixNodeOneFaceCoefficientRawSources_of_horizontalNormalCrossing
    (d : HorizontalNormalCrossingChartData (P := ℝ)
      (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
      (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.2) 0)
    (hchart : AnalyticAt ℝ d.chart 0) :
    AnalyticPairSquareMembershipAt (sixNodeOneFaceLowerFaceCoefficientRawSource lam base alpha pivot)
        (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
        (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot) 0 ∧
      AnalyticPairSquareMembershipAt (sixNodeOneFaceUpperFaceCoefficientRawSource lam base alpha pivot)
        (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
        (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot) 0 := by
  obtain ⟨hl, hu⟩ := analyticAt_sixNodeOneFaceCurrentMovingNormals
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext henergyNext hK hrs
  obtain ⟨hfl, hfu⟩ := analyticAt_sixNodeOneFaceCoefficientRawSources
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext henergyNext hK hrs hfixed
  have hjets := eventually_sixNodeOneFaceCoefficientRawSources_zeroJets
    hlam hdet henergy hdetNext henergyNext hK hrs hfixed
      hap hbaseAlpha hbaseRetained hsum
  exact ⟨analyticPairSquareMembershipAt_of_horizontalNormalCrossingChart d hchart hfl hl hu
      (hjets.mono fun x hx hlx hux ↦ (hx hlx hux).1),
    analyticPairSquareMembershipAt_of_horizontalNormalCrossingChart d hchart hfu hl hu
      (hjets.mono fun x hx hlx hux ↦ (hx hlx hux).2)⟩

end RegularBase

end

end ProofProject
