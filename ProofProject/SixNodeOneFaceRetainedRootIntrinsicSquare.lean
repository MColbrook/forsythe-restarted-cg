module

public import ProofProject.SixNodeOneFaceRetainedRootNormalizedJet

@[expose] public section


/-!
# Intrinsic squares for retained one-face root motion

The labelled root whose endpoint gap does not vanish is normalized by its
current gap. On a rank-two moving-normal stratum, the complete corner jet
proved in `SixNodeOneFaceRetainedRootNormalizedJet` therefore gives an
ordinary intrinsic square for this normalized increment.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 8000000

/-- Intrinsic square for the normalized upper retained root. -/
theorem
    exists_sixNodeOneFaceUpperRootGapNormalizedIncrement_intrinsicSquare_of_pairSubmersion
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {rho₀ sigma₀ : ℝ}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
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
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho₀) * (X - C sigma₀))
    (horder : rho₀ < sigma₀)
    (hgap : sixNodeUpperRootGapWeight lam sigma₀ ≠ 0)
    (rankTwo : SixNodeOneFaceMovingNormalPairSubmersionData
      lam base alpha pivot) :
    ∃ a cross b : SixNodeOneFaceWeightChartSpace alpha → ℝ,
      ContDiffAt ℝ 4 a (sixNodeOneFaceWeightChartOrigin alpha) ∧
      ContDiffAt ℝ 4 cross (sixNodeOneFaceWeightChartOrigin alpha) ∧
      ContDiffAt ℝ 4 b (sixNodeOneFaceWeightChartOrigin alpha) ∧
      ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
        sixNodeOneFaceUpperRootGapNormalizedIncrement
              lam base alpha pivot p =
          sixNodeOneFaceCurrentUpperMovingNormal
                lam base alpha pivot p *
              sixNodeOneFaceUpperRootRegularizedPrincipal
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
  let q := sixNodeOneFaceUpperRootGapNormalizedIncrement
    lam base alpha pivot
  let z := sixNodeOneFaceCurrentUpperMovingNormal
    lam base alpha pivot
  let s := sixNodeOneFaceCurrentLowerMovingNormal
    lam base alpha pivot
  let L := sixNodeOneFaceUpperRootRegularizedPrincipal
    lam base alpha pivot
  let vS : SixNodeOneFaceWeightChartSpace alpha :=
    (rankTwo.lowerVector, 0)
  let vZ : SixNodeOneFaceWeightChartSpace alpha :=
    (rankTwo.upperVector, 0)
  have hq : ContDiffAt ℝ 6 q origin :=
    (analyticAt_sixNodeOneFaceUpperRootGapNormalizedIncrement
      (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
        henergyNext hfixed hK horder hgap).contDiffAt
  obtain ⟨hs, hz⟩ := analyticAt_sixNodeOneFaceCurrentMovingNormals
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
      henergyNext hK horder
  have hW : ContDiffAt ℝ ⊤
      (sixNodeOneFaceWeight base alpha pivot) origin :=
    (contDiff_sixNodeOneFaceWeight base alpha pivot).contDiffAt
  obtain ⟨hrho, hsigma⟩ := analyticAt_sixNodeOneFaceCurrentRoots
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hK horder
  have hroots := sixNodeOneFace_currentRoots_origin_eq
    (alpha := alpha) (pivot := pivot) hK horder
  have hstate : ContDiffAt ℝ ⊤
      (fun p ↦
        (sixNodeOneFaceWeight base alpha pivot p,
          (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p,
            sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p)))
      origin := hW.prodMk (hrho.contDiffAt.prodMk hsigma.contDiffAt)
  have hstate₀ :
      (sixNodeOneFaceWeight base alpha pivot origin,
        (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot origin,
          sixNodeOneFaceCurrentUpperRoot lam base alpha pivot origin)) =
        (base, (rho₀, sigma₀)) := by
    apply Prod.ext
    · exact sixNodeOneFaceWeight_origin base alpha pivot
    · exact Prod.ext hroots.1 hroots.2
  have hL : ContDiffAt ℝ 6 L origin := by
    have hout := contDiffAt_sixNodeUpperRootRegularizedPrincipalCoefficient
      hdet henergy horder.ne
    rw [← hstate₀] at hout
    change ContDiffAt ℝ 6
      (fun p ↦ sixNodeUpperRootRegularizedPrincipalCoefficient lam
        (sixNodeOneFaceWeight base alpha pivot p)
        (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p)
        (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p)) origin
    exact (hout.comp origin hstate).of_le (by norm_num)
  have hzero := sixNodeOneFace_movingNormals_origin_eq_zero
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
      henergyNext hfixed hK horder
  have hcorner :=
    eventually_sixNodeOneFaceUpperRootGapNormalizedRemainder_corner_jet
      (alpha := alpha) (pivot := pivot) hlam hap hbaseAlpha hsum hdet
        henergy hdetNext henergyNext hfixed hK horder hgap
  exact exists_contDiffAt_intrinsicSquare_of_pair_submersion_corner_jet
    (q := q) (z := z) (s := s) (L := L) (x₀ := origin)
      (vS := vS) (vZ := vZ) hq hz.contDiffAt hs.contDiffAt hL
      (by simpa only [z] using hzero.2.1)
      (by simpa only [s] using hzero.1)
      (by simpa only [s, vS] using rankTwo.lower_lower)
      (by simpa only [s, vZ] using rankTwo.lower_upper)
      (by simpa only [z, vS] using rankTwo.upper_lower)
      (by simpa only [z, vZ] using rankTwo.upper_upper)
      (by simpa only [q, z, s, L] using hcorner)

/-- Reflected intrinsic square for the normalized lower retained root. -/
theorem
    exists_sixNodeOneFaceLowerRootGapNormalizedIncrement_intrinsicSquare_of_pairSubmersion
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {rho₀ sigma₀ : ℝ}
    (hlam : Function.Injective lam)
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
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho₀) * (X - C sigma₀))
    (horder : rho₀ < sigma₀)
    (hgap : sixNodeLowerRootGapWeight lam rho₀ ≠ 0)
    (rankTwo : SixNodeOneFaceMovingNormalPairSubmersionData
      lam base alpha pivot) :
    ∃ a cross b : SixNodeOneFaceWeightChartSpace alpha → ℝ,
      ContDiffAt ℝ 4 a (sixNodeOneFaceWeightChartOrigin alpha) ∧
      ContDiffAt ℝ 4 cross (sixNodeOneFaceWeightChartOrigin alpha) ∧
      ContDiffAt ℝ 4 b (sixNodeOneFaceWeightChartOrigin alpha) ∧
      ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
        sixNodeOneFaceLowerRootGapNormalizedIncrement
              lam base alpha pivot p =
          sixNodeOneFaceCurrentLowerMovingNormal
                lam base alpha pivot p *
              sixNodeOneFaceLowerRootRegularizedPrincipal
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
  let q := sixNodeOneFaceLowerRootGapNormalizedIncrement
    lam base alpha pivot
  let z := sixNodeOneFaceCurrentLowerMovingNormal
    lam base alpha pivot
  let s := sixNodeOneFaceCurrentUpperMovingNormal
    lam base alpha pivot
  let L := sixNodeOneFaceLowerRootRegularizedPrincipal
    lam base alpha pivot
  let vS : SixNodeOneFaceWeightChartSpace alpha :=
    (rankTwo.upperVector, 0)
  let vZ : SixNodeOneFaceWeightChartSpace alpha :=
    (rankTwo.lowerVector, 0)
  have hq : ContDiffAt ℝ 6 q origin :=
    (analyticAt_sixNodeOneFaceLowerRootGapNormalizedIncrement
      (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
        henergyNext hfixed hK horder hgap).contDiffAt
  obtain ⟨hz, hs⟩ := analyticAt_sixNodeOneFaceCurrentMovingNormals
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
      henergyNext hK horder
  have hW : ContDiffAt ℝ ⊤
      (sixNodeOneFaceWeight base alpha pivot) origin :=
    (contDiff_sixNodeOneFaceWeight base alpha pivot).contDiffAt
  obtain ⟨hrho, hsigma⟩ := analyticAt_sixNodeOneFaceCurrentRoots
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hK horder
  have hroots := sixNodeOneFace_currentRoots_origin_eq
    (alpha := alpha) (pivot := pivot) hK horder
  have hstate : ContDiffAt ℝ ⊤
      (fun p ↦
        (sixNodeOneFaceWeight base alpha pivot p,
          (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p,
            sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p)))
      origin := hW.prodMk (hrho.contDiffAt.prodMk hsigma.contDiffAt)
  have hstate₀ :
      (sixNodeOneFaceWeight base alpha pivot origin,
        (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot origin,
          sixNodeOneFaceCurrentUpperRoot lam base alpha pivot origin)) =
        (base, (rho₀, sigma₀)) := by
    apply Prod.ext
    · exact sixNodeOneFaceWeight_origin base alpha pivot
    · exact Prod.ext hroots.1 hroots.2
  have hL : ContDiffAt ℝ 6 L origin := by
    have hout := contDiffAt_sixNodeLowerRootRegularizedPrincipalCoefficient
      hdet henergy horder.ne
    rw [← hstate₀] at hout
    change ContDiffAt ℝ 6
      (fun p ↦ sixNodeLowerRootRegularizedPrincipalCoefficient lam
        (sixNodeOneFaceWeight base alpha pivot p)
        (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p)
        (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p)) origin
    exact (hout.comp origin hstate).of_le (by norm_num)
  have hzero := sixNodeOneFace_movingNormals_origin_eq_zero
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
      henergyNext hfixed hK horder
  have hcorner :=
    eventually_sixNodeOneFaceLowerRootGapNormalizedRemainder_corner_jet
      (alpha := alpha) (pivot := pivot) hlam hsum hdet henergy hdetNext
        henergyNext hfixed hK horder hgap
  exact exists_contDiffAt_intrinsicSquare_of_pair_submersion_corner_jet
    (q := q) (z := z) (s := s) (L := L) (x₀ := origin)
      (vS := vS) (vZ := vZ) hq hz.contDiffAt hs.contDiffAt hL
      (by simpa only [z] using hzero.1)
      (by simpa only [s] using hzero.2.1)
      (by simpa only [s, vS] using rankTwo.upper_upper)
      (by simpa only [s, vZ] using rankTwo.upper_lower)
      (by simpa only [z, vS] using rankTwo.lower_upper)
      (by simpa only [z, vZ] using rankTwo.lower_lower)
      (by simpa only [q, z, s, L] using hcorner)

end

end ProofProject
