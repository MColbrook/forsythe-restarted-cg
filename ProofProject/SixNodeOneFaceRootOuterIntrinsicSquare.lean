module

public import ProofProject.SixNodeOneFaceRootOuterCornerJet
public import ProofProject.SixNodeSignedSourceRootOuterRankTwoSquare

@[expose] public section


/-!
# Intrinsic squares for the one-face actual root-outer quotients

The regularized one-face corner jets remove the apparent endpoint
singularity in the actual labelled-root quotient. Ordinary rank two of the
two moving normals then gives a pair-square expansion, with the
diagonal first-order term equal to the recovered primary coefficient.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set

set_option maxHeartbeats 10000000

/-- At a lower deleted endpoint, the lower root-outer quotient has
the complete intrinsic pair-square expansion. -/
theorem
    exists_sixNodeOneFaceLowerRootIncrementAnalyticOuterQuotient_intrinsicSquare_of_pairSubmersion
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {sigma₀ : ℝ}
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 1 ∨ alpha = 2)
    (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergyPos : 0 < threeStepWeightEnergy lam base)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C (lam alpha)) * (X - C sigma₀))
    (horder : lam alpha < sigma₀)
    (hsigma : sigma₀ ∈ Ioo (lam 3) (lam 4))
    (rankTwo : SixNodeOneFaceMovingNormalPairSubmersionData
      lam base alpha pivot) :
    ∃ a cross b : SixNodeOneFaceWeightChartSpace alpha → ℝ,
      ContDiffAt ℝ 4 a (sixNodeOneFaceWeightChartOrigin alpha) ∧
      ContDiffAt ℝ 4 cross (sixNodeOneFaceWeightChartOrigin alpha) ∧
      ContDiffAt ℝ 4 b (sixNodeOneFaceWeightChartOrigin alpha) ∧
      ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
        sixNodeOneFaceLowerRootIncrementAnalyticOuterQuotient
              lam base alpha pivot p =
          sixNodeOneFaceCurrentLowerMovingNormal
                lam base alpha pivot p *
              sixNodeOneFaceLowerRootRecoveredPrimary
                lam base alpha pivot p +
            sixNodeOneFaceCurrentLowerMovingNormal
                lam base alpha pivot p ^ 2 * a p +
            sixNodeOneFaceCurrentLowerMovingNormal
                lam base alpha pivot p *
              sixNodeOneFaceCurrentUpperMovingNormal
                lam base alpha pivot p * cross p +
            sixNodeOneFaceCurrentUpperMovingNormal
                lam base alpha pivot p ^ 2 * b p := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let q := sixNodeOneFaceLowerRootIncrementAnalyticOuterQuotient
    lam base alpha pivot
  let z := sixNodeOneFaceCurrentLowerMovingNormal
    lam base alpha pivot
  let s := sixNodeOneFaceCurrentUpperMovingNormal
    lam base alpha pivot
  let L := sixNodeOneFaceLowerRootRecoveredPrimary
    lam base alpha pivot
  let vS : SixNodeOneFaceWeightChartSpace alpha :=
    (rankTwo.upperVector, 0)
  let vZ : SixNodeOneFaceWeightChartSpace alpha :=
    (rankTwo.lowerVector, 0)
  have hq : ContDiffAt ℝ 6 q origin :=
    (analyticAt_sixNodeOneFaceLowerRootIncrementAnalyticOuterQuotient
      (alpha := alpha) (pivot := pivot) hord.injective hdet
        henergyPos.ne' hdetNext henergyNext hfixed hK horder).contDiffAt
  obtain ⟨hz, hs⟩ := analyticAt_sixNodeOneFaceCurrentMovingNormals
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergyPos.ne'
      hdetNext henergyNext hK horder
  have hL : ContDiffAt ℝ 6 L origin :=
    (contDiffAt_sixNodeOneFaceLowerRootRecoveredPrimary
      (alpha := alpha) (pivot := pivot) hord halpha hdet henergyPos.ne'
        henergyPos hP hK horder hsigma).1.of_le (by norm_num)
  have hzero := sixNodeOneFace_movingNormals_origin_eq_zero
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergyPos.ne'
      hdetNext henergyNext hfixed hK horder
  have hcorner :=
    eventually_sixNodeOneFaceLowerRootRegularizedRemainder_corner_jet
      (alpha := alpha) (pivot := pivot) hord halpha hap hbaseAlpha
        hbaseRetained hsum hdet henergyPos hdetNext henergyNext hfixed hP
        hK horder hsigma rankTwo
  have hcorner' : ∀ᶠ p in nhds origin, z p = 0 → s p = 0 →
      q p - z p * L p = 0 ∧
        fderiv ℝ (fun x ↦ q x - z x * L x) p = 0 := by
    filter_upwards [hcorner] with p hp
    intro hzp hsp
    obtain ⟨hv, hd⟩ := hp hzp hsp
    refine ⟨hv, ?_⟩
    change fderiv ℝ
      (sixNodeOneFaceLowerRootRegularizedRemainder
        lam base alpha pivot) p = 0
    exact hd
  exact exists_contDiffAt_intrinsicSquare_of_pair_submersion_corner_jet
    (q := q) (z := z) (s := s) (L := L) (x₀ := origin)
      (vS := vS) (vZ := vZ)
      hq hz.contDiffAt hs.contDiffAt hL
      (by simpa only [z] using hzero.1)
      (by simpa only [s] using hzero.2.1)
      (by simpa only [s, vS] using rankTwo.upper_upper)
      (by simpa only [s, vZ] using rankTwo.upper_lower)
      (by simpa only [z, vS] using rankTwo.lower_upper)
      (by simpa only [z, vZ] using rankTwo.lower_lower)
      hcorner'

/-- At an upper deleted endpoint, the upper root-outer quotient has
the reflected complete intrinsic pair-square expansion. -/
theorem
    exists_sixNodeOneFaceUpperRootIncrementAnalyticOuterQuotient_intrinsicSquare_of_pairSubmersion
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {rho₀ : ℝ}
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 3 ∨ alpha = 4)
    (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergyPos : 0 < threeStepWeightEnergy lam base)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho₀) * (X - C (lam alpha)))
    (horder : rho₀ < lam alpha)
    (hrho : rho₀ ∈ Ioo (lam 1) (lam 2))
    (rankTwo : SixNodeOneFaceMovingNormalPairSubmersionData
      lam base alpha pivot) :
    ∃ a cross b : SixNodeOneFaceWeightChartSpace alpha → ℝ,
      ContDiffAt ℝ 4 a (sixNodeOneFaceWeightChartOrigin alpha) ∧
      ContDiffAt ℝ 4 cross (sixNodeOneFaceWeightChartOrigin alpha) ∧
      ContDiffAt ℝ 4 b (sixNodeOneFaceWeightChartOrigin alpha) ∧
      ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
        sixNodeOneFaceUpperRootIncrementAnalyticOuterQuotient
              lam base alpha pivot p =
          sixNodeOneFaceCurrentUpperMovingNormal
                lam base alpha pivot p *
              sixNodeOneFaceUpperRootRecoveredPrimary
                lam base alpha pivot p +
            sixNodeOneFaceCurrentUpperMovingNormal
                lam base alpha pivot p ^ 2 * a p +
            sixNodeOneFaceCurrentUpperMovingNormal
                lam base alpha pivot p *
              sixNodeOneFaceCurrentLowerMovingNormal
                lam base alpha pivot p * cross p +
            sixNodeOneFaceCurrentLowerMovingNormal
                lam base alpha pivot p ^ 2 * b p := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let q := sixNodeOneFaceUpperRootIncrementAnalyticOuterQuotient
    lam base alpha pivot
  let z := sixNodeOneFaceCurrentUpperMovingNormal
    lam base alpha pivot
  let s := sixNodeOneFaceCurrentLowerMovingNormal
    lam base alpha pivot
  let L := sixNodeOneFaceUpperRootRecoveredPrimary
    lam base alpha pivot
  let vS : SixNodeOneFaceWeightChartSpace alpha :=
    (rankTwo.lowerVector, 0)
  let vZ : SixNodeOneFaceWeightChartSpace alpha :=
    (rankTwo.upperVector, 0)
  have hq : ContDiffAt ℝ 6 q origin :=
    (analyticAt_sixNodeOneFaceUpperRootIncrementAnalyticOuterQuotient
      (alpha := alpha) (pivot := pivot) hord.injective hdet
        henergyPos.ne' hdetNext henergyNext hfixed hK horder).contDiffAt
  obtain ⟨hs, hz⟩ := analyticAt_sixNodeOneFaceCurrentMovingNormals
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergyPos.ne'
      hdetNext henergyNext hK horder
  have hL : ContDiffAt ℝ 6 L origin :=
    (contDiffAt_sixNodeOneFaceUpperRootRecoveredPrimary
      (alpha := alpha) (pivot := pivot) hord halpha hdet henergyPos.ne'
        henergyPos hP hK horder hrho).1.of_le (by norm_num)
  have hzero := sixNodeOneFace_movingNormals_origin_eq_zero
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergyPos.ne'
      hdetNext henergyNext hfixed hK horder
  have hcorner :=
    eventually_sixNodeOneFaceUpperRootRegularizedRemainder_corner_jet
      (alpha := alpha) (pivot := pivot) hord halpha hap hbaseAlpha
        hbaseRetained hsum hdet henergyPos hdetNext henergyNext hfixed hP
        hK horder hrho rankTwo
  have hcorner' : ∀ᶠ p in nhds origin, z p = 0 → s p = 0 →
      q p - z p * L p = 0 ∧
        fderiv ℝ (fun x ↦ q x - z x * L x) p = 0 := by
    filter_upwards [hcorner] with p hp
    intro hzp hsp
    obtain ⟨hv, hd⟩ := hp hzp hsp
    refine ⟨hv, ?_⟩
    change fderiv ℝ
      (sixNodeOneFaceUpperRootRegularizedRemainder
        lam base alpha pivot) p = 0
    exact hd
  exact exists_contDiffAt_intrinsicSquare_of_pair_submersion_corner_jet
    (q := q) (z := z) (s := s) (L := L) (x₀ := origin)
      (vS := vS) (vZ := vZ)
      hq hz.contDiffAt hs.contDiffAt hL
      (by simpa only [z] using hzero.2.1)
      (by simpa only [s] using hzero.1)
      (by simpa only [s, vS] using rankTwo.lower_lower)
      (by simpa only [s, vZ] using rankTwo.lower_upper)
      (by simpa only [z, vS] using rankTwo.upper_lower)
      (by simpa only [z, vZ] using rankTwo.upper_upper)
      hcorner'

end

end ProofProject
