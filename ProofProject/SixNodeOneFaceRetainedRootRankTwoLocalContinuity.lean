module

public import ProofProject.SixNodeOneFaceEndpointRecoveryNeighborhood

@[expose] public section


/-!
# Locally continuous retained-root colons on one-face endpoints

The retained labelled-root increment is divided by its nonvanishing
current retained gap. Its intrinsic pair-square, exact vanishing on the
primary face, even signed-amplitude symmetry, and the full-neighbourhood
endpoint recovery identity promote the opposite-normal square by the
deleted-root gap with locally continuous coefficients.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set

set_option maxHeartbeats 12000000

/-- If the lower root is deleted at an endpoint, the normalized upper retained-root increment has a locally continuous rank-two colon. -/
theorem
    exists_sixNodeOneFaceUpperRootGapNormalizedIncrement_colon_locallyContinuous_of_pairSubmersion
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {sigma₀ : ℝ}
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 1 ∨ alpha = 2)
    (hap : alpha ≠ pivot)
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
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C (lam alpha)) * (X - C sigma₀))
    (horder : lam alpha < sigma₀)
    (hsigma : sigma₀ ∈ Ioo (lam 3) (lam 4))
    (rankTwo : SixNodeOneFaceMovingNormalPairSubmersionData
      lam base alpha pivot) :
    ∃ A B : SixNodeOneFaceWeightChartSpace alpha → ℝ,
      (∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
        ContinuousAt A p) ∧
      (∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
        ContinuousAt B p) ∧
      A (sixNodeOneFaceWeightChartOrigin alpha) =
        sixNodeOneFaceUpperRootRegularizedPrincipal
          lam base alpha pivot (sixNodeOneFaceWeightChartOrigin alpha) ∧
      (∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
        sixNodeOneFaceCurrentUpperMovingNormal
              lam base alpha pivot p = 0 →
          sixNodeOneFaceCurrentLowerMovingNormal
              lam base alpha pivot p = 0 →
          A p = sixNodeOneFaceUpperRootRegularizedPrincipal
            lam base alpha pivot p) ∧
      ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
        sixNodeOneFaceUpperRootGapNormalizedIncrement
              lam base alpha pivot p =
          sixNodeOneFaceCurrentUpperMovingNormal
                lam base alpha pivot p * A p +
            sixNodeLowerRootGapWeight lam
                (sixNodeOneFaceCurrentLowerRoot
                  lam base alpha pivot p) *
              sixNodeOneFaceCurrentLowerMovingNormal
                lam base alpha pivot p ^ 2 * B p := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let q : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceUpperRootGapNormalizedIncrement lam base alpha pivot
  let z : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
  let s : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
  let L : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceUpperRootRegularizedPrincipal lam base alpha pivot
  let gap : SixNodeOneFaceWeightChartSpace alpha → ℝ := fun p ↦
    sixNodeLowerRootGapWeight lam
      (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p)
  let unit : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceLowerRootRecoveryUnit lam base alpha pivot
  have hgap₀ : sixNodeUpperRootGapWeight lam sigma₀ ≠ 0 :=
    (sixNodeUpperRootGapWeight_pos hsigma).ne'
  have hqA : AnalyticAt ℝ q origin := by
    exact analyticAt_sixNodeOneFaceUpperRootGapNormalizedIncrement
      (alpha := alpha) (pivot := pivot) hord.injective hdet henergy
        hdetNext henergyNext hfixed hK horder hgap₀
  obtain ⟨hsA, hzA⟩ := analyticAt_sixNodeOneFaceCurrentMovingNormals
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergy
      hdetNext henergyNext hK horder
  have hsA' : AnalyticAt ℝ s origin := by
    simpa only [s, origin] using hsA
  have hzA' : AnalyticAt ℝ z origin := by
    simpa only [z, origin] using hzA
  let W : SixNodeOneFaceWeightChartSpace alpha → Fin 6 → ℝ :=
    sixNodeOneFaceWeight base alpha pivot
  let rho : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceCurrentLowerRoot lam base alpha pivot
  let sigma : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceCurrentUpperRoot lam base alpha pivot
  have hW : ContDiffAt ℝ ⊤ W origin :=
    (contDiff_sixNodeOneFaceWeight base alpha pivot).contDiffAt
  obtain ⟨hrhoA, hsigmaA⟩ := analyticAt_sixNodeOneFaceCurrentRoots
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergy hK horder
  have hrho : ContDiffAt ℝ ⊤ rho origin := by
    simpa only [rho, origin] using hrhoA.contDiffAt
  have hsigmaF : ContDiffAt ℝ ⊤ sigma origin := by
    simpa only [sigma, origin] using hsigmaA.contDiffAt
  obtain ⟨hrho₀, hsigma₀⟩ := sixNodeOneFace_currentRoots_origin_eq
    (alpha := alpha) (pivot := pivot) hK horder
  have hstate : ContDiffAt ℝ ⊤
      (fun p ↦ (W p, (rho p, sigma p))) origin :=
    hW.prodMk (hrho.prodMk hsigmaF)
  have hstate₀ : (W origin, (rho origin, sigma origin)) =
      (base, (lam alpha, sigma₀)) := by
    apply Prod.ext
    · simpa only [W, origin] using
        sixNodeOneFaceWeight_origin base alpha pivot
    · apply Prod.ext
      · simpa only [rho, origin] using hrho₀
      · simpa only [sigma, origin] using hsigma₀
  have hL : ContDiffAt ℝ 4 L origin := by
    have hout := contDiffAt_sixNodeUpperRootRegularizedPrincipalCoefficient
      hdet henergy horder.ne
    rw [← hstate₀] at hout
    change ContDiffAt ℝ 4 (fun p ↦
      sixNodeUpperRootRegularizedPrincipalCoefficient lam
        (W p) (rho p) (sigma p)) origin
    exact (hout.comp origin hstate).of_le (by norm_num)
  have hunit : ContDiffAt ℝ 1 unit origin := by
    have hout := contDiffAt_sixNodeExplicitLowerEndpointRecoveryUnit_base
      hord halpha hdet hP (sigma := sigma₀)
    rw [← hstate₀] at hout
    change ContDiffAt ℝ 1 (fun p ↦
      sixNodeExplicitLowerEndpointRecoveryUnit alpha lam
        (W p) (rho p) (sigma p)) origin
    exact (hout.comp origin hstate).of_le (by norm_num)
  obtain ⟨a, cross, b, ha, hcross, hb, hsquare⟩ :=
    exists_sixNodeOneFaceUpperRootGapNormalizedIncrement_intrinsicSquare_of_pairSubmersion
      (alpha := alpha) (pivot := pivot) hord.injective hap hbaseAlpha hsum
        hdet henergy hdetNext henergyNext hfixed hK horder hgap₀ rankTwo
  have hzero := sixNodeOneFace_movingNormals_origin_eq_zero
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergy
      hdetNext henergyNext hfixed hK horder
  have hz₀ : z origin = 0 := by
    simpa only [z, origin] using hzero.2.1
  have hs₀ : s origin = 0 := by
    simpa only [s, origin] using hzero.1
  have hSS : fderiv ℝ
      (fun p : sixNodeOneFaceRetainedTangent alpha ↦ s (p, 0)) 0
      rankTwo.lowerVector = 1 := by
    rw [fderiv_horizontalFace_apply]
    · simpa only [s, origin, sixNodeOneFaceWeightChartOrigin] using
        rankTwo.lower_lower
    · exact hsA'.differentiableAt
  have hSZ : fderiv ℝ
      (fun p : sixNodeOneFaceRetainedTangent alpha ↦ s (p, 0)) 0
      rankTwo.upperVector = 0 := by
    rw [fderiv_horizontalFace_apply]
    · simpa only [s, origin, sixNodeOneFaceWeightChartOrigin] using
        rankTwo.lower_upper
    · exact hsA'.differentiableAt
  have hZS : fderiv ℝ
      (fun p : sixNodeOneFaceRetainedTangent alpha ↦ z (p, 0)) 0
      rankTwo.lowerVector = 0 := by
    rw [fderiv_horizontalFace_apply]
    · simpa only [z, origin, sixNodeOneFaceWeightChartOrigin] using
        rankTwo.upper_lower
    · exact hzA'.differentiableAt
  have hZZ : fderiv ℝ
      (fun p : sixNodeOneFaceRetainedTangent alpha ↦ z (p, 0)) 0
      rankTwo.upperVector = 1 := by
    rw [fderiv_horizontalFace_apply]
    · simpa only [z, origin, sixNodeOneFaceWeightChartOrigin] using
        rankTwo.upper_upper
    · exact hzA'.differentiableAt
  have hface : ∀ᶠ p : sixNodeOneFaceRetainedTangent alpha in nhds 0,
      z (p, 0) = 0 → q (p, 0) = 0 := by
    simpa only [z, q] using
      eventually_sixNodeOneFaceUpperRootGapNormalizedIncrement_eq_zero_on_zeroAmplitude
        (alpha := alpha) (pivot := pivot) hord.injective hap hbaseAlpha
          hsum hdet henergy hdetNext henergyNext hK horder rfl
  have hqEven : (fun p : SixNodeOneFaceWeightChartSpace alpha ↦
      q (p.1, -p.2))
      =ᶠ[nhds origin] q := by
    filter_upwards [] with p
    exact sixNodeOneFaceUpperRootGapNormalizedIncrement_neg
      lam base alpha pivot p.1 p.2
  have hzEven : (fun p : SixNodeOneFaceWeightChartSpace alpha ↦
      z (p.1, -p.2))
      =ᶠ[nhds origin] z := by
    filter_upwards [] with p
    exact (sixNodeOneFace_movingNormals_neg
      lam base alpha pivot p.1 p.2).2.1
  have hsEven : (fun p : SixNodeOneFaceWeightChartSpace alpha ↦
      s (p.1, -p.2))
      =ᶠ[nhds origin] s := by
    filter_upwards [] with p
    exact (sixNodeOneFace_movingNormals_neg
      lam base alpha pivot p.1 p.2).1
  have hLEven : (fun p : SixNodeOneFaceWeightChartSpace alpha ↦
      L (p.1, -p.2)) =ᶠ[nhds origin] L := by
    filter_upwards [] with p
    dsimp only [L, sixNodeOneFaceUpperRootRegularizedPrincipal]
    simp only [sixNodeOneFaceCurrentLowerRoot,
      sixNodeOneFaceCurrentUpperRoot,
      sixNodeOneFaceCurrentQuadraticCoefficients]
    rw [sixNodeOneFaceWeight_neg]
  have hrecovery : ∀ᶠ p in nhds origin, p.2 ^ 2 = unit p * gap p := by
    simpa only [origin, unit, gap] using
      eventually_sixNodeOneFaceLower_endpoint_recovery_full_neighborhood
        (alpha := alpha) (pivot := pivot) hord halpha hap hbaseAlpha hdet
          henergy hdetNext henergyNext hP hK horder
  obtain ⟨A, B, hA, hB, hAbase, hAfixed, hcolon⟩ :=
    exists_locallyContinuous_primary_promotion_of_rankTwo_faceVanishing_even_intrinsicSquare
      (p₀ := (0 : sixNodeOneFaceRetainedTangent alpha))
      (vS := rankTwo.lowerVector)
      (vZ := rankTwo.upperVector)
      (show ContDiffAt ℝ 4 q origin from hqA.contDiffAt)
      (show ContDiffAt ℝ 4 z origin from hzA'.contDiffAt)
      (show ContDiffAt ℝ 4 s origin from hsA'.contDiffAt)
      hL ha hcross hb hz₀ hs₀ hSS hSZ hZS hZZ
      (by simpa only [q, z, s, L, origin,
        sixNodeOneFaceWeightChartOrigin] using hsquare)
      hface hqEven hzEven hsEven hLEven hunit hrecovery
  exact ⟨A, B, by simpa only [origin,
      sixNodeOneFaceWeightChartOrigin] using hA,
    by simpa only [origin, sixNodeOneFaceWeightChartOrigin] using hB,
    by simpa only [origin, L, sixNodeOneFaceWeightChartOrigin] using hAbase,
    by simpa only [origin, z, s, L,
      sixNodeOneFaceWeightChartOrigin] using hAfixed,
    by simpa only [origin, q, z, gap, s,
      sixNodeOneFaceWeightChartOrigin] using hcolon⟩

/-- If the upper root is deleted at an endpoint, the normalized lower retained-root increment has the reflected locally continuous
rank-two colon. -/
theorem
    exists_sixNodeOneFaceLowerRootGapNormalizedIncrement_colon_locallyContinuous_of_pairSubmersion
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {rho₀ : ℝ}
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 3 ∨ alpha = 4)
    (hap : alpha ≠ pivot)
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
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho₀) * (X - C (lam alpha)))
    (horder : rho₀ < lam alpha)
    (hrho : rho₀ ∈ Ioo (lam 1) (lam 2))
    (rankTwo : SixNodeOneFaceMovingNormalPairSubmersionData
      lam base alpha pivot) :
    ∃ A B : SixNodeOneFaceWeightChartSpace alpha → ℝ,
      (∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
        ContinuousAt A p) ∧
      (∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
        ContinuousAt B p) ∧
      A (sixNodeOneFaceWeightChartOrigin alpha) =
        sixNodeOneFaceLowerRootRegularizedPrincipal
          lam base alpha pivot (sixNodeOneFaceWeightChartOrigin alpha) ∧
      (∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
        sixNodeOneFaceCurrentLowerMovingNormal
              lam base alpha pivot p = 0 →
          sixNodeOneFaceCurrentUpperMovingNormal
              lam base alpha pivot p = 0 →
          A p = sixNodeOneFaceLowerRootRegularizedPrincipal
            lam base alpha pivot p) ∧
      ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
        sixNodeOneFaceLowerRootGapNormalizedIncrement
              lam base alpha pivot p =
          sixNodeOneFaceCurrentLowerMovingNormal
                lam base alpha pivot p * A p +
            sixNodeUpperRootGapWeight lam
                (sixNodeOneFaceCurrentUpperRoot
                  lam base alpha pivot p) *
              sixNodeOneFaceCurrentUpperMovingNormal
                lam base alpha pivot p ^ 2 * B p := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let q : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceLowerRootGapNormalizedIncrement lam base alpha pivot
  let z : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
  let s : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
  let L : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceLowerRootRegularizedPrincipal lam base alpha pivot
  let gap : SixNodeOneFaceWeightChartSpace alpha → ℝ := fun p ↦
    sixNodeUpperRootGapWeight lam
      (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p)
  let unit : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceUpperRootRecoveryUnit lam base alpha pivot
  have hgap₀ : sixNodeLowerRootGapWeight lam rho₀ ≠ 0 :=
    (sixNodeLowerRootGapWeight_pos hrho).ne'
  have hqA : AnalyticAt ℝ q origin := by
    exact analyticAt_sixNodeOneFaceLowerRootGapNormalizedIncrement
      (alpha := alpha) (pivot := pivot) hord.injective hdet henergy
        hdetNext henergyNext hfixed hK horder hgap₀
  obtain ⟨hzA, hsA⟩ := analyticAt_sixNodeOneFaceCurrentMovingNormals
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergy
      hdetNext henergyNext hK horder
  have hzA' : AnalyticAt ℝ z origin := by
    simpa only [z, origin] using hzA
  have hsA' : AnalyticAt ℝ s origin := by
    simpa only [s, origin] using hsA
  let W : SixNodeOneFaceWeightChartSpace alpha → Fin 6 → ℝ :=
    sixNodeOneFaceWeight base alpha pivot
  let rho : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceCurrentLowerRoot lam base alpha pivot
  let sigma : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceCurrentUpperRoot lam base alpha pivot
  have hW : ContDiffAt ℝ ⊤ W origin :=
    (contDiff_sixNodeOneFaceWeight base alpha pivot).contDiffAt
  obtain ⟨hrhoA, hsigmaA⟩ := analyticAt_sixNodeOneFaceCurrentRoots
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergy hK horder
  have hrhoF : ContDiffAt ℝ ⊤ rho origin := by
    simpa only [rho, origin] using hrhoA.contDiffAt
  have hsigmaF : ContDiffAt ℝ ⊤ sigma origin := by
    simpa only [sigma, origin] using hsigmaA.contDiffAt
  obtain ⟨hrho₀, hsigma₀⟩ := sixNodeOneFace_currentRoots_origin_eq
    (alpha := alpha) (pivot := pivot) hK horder
  have hstate : ContDiffAt ℝ ⊤
      (fun p ↦ (W p, (rho p, sigma p))) origin :=
    hW.prodMk (hrhoF.prodMk hsigmaF)
  have hstate₀ : (W origin, (rho origin, sigma origin)) =
      (base, (rho₀, lam alpha)) := by
    apply Prod.ext
    · simpa only [W, origin] using
        sixNodeOneFaceWeight_origin base alpha pivot
    · apply Prod.ext
      · simpa only [rho, origin] using hrho₀
      · simpa only [sigma, origin] using hsigma₀
  have hL : ContDiffAt ℝ 4 L origin := by
    have hout := contDiffAt_sixNodeLowerRootRegularizedPrincipalCoefficient
      hdet henergy horder.ne
    rw [← hstate₀] at hout
    change ContDiffAt ℝ 4 (fun p ↦
      sixNodeLowerRootRegularizedPrincipalCoefficient lam
        (W p) (rho p) (sigma p)) origin
    exact (hout.comp origin hstate).of_le (by norm_num)
  have hunit : ContDiffAt ℝ 1 unit origin := by
    have hout := contDiffAt_sixNodeExplicitUpperEndpointRecoveryUnit_base
      hord halpha hdet hP (rho := rho₀)
    rw [← hstate₀] at hout
    change ContDiffAt ℝ 1 (fun p ↦
      sixNodeExplicitUpperEndpointRecoveryUnit alpha lam
        (W p) (rho p) (sigma p)) origin
    exact (hout.comp origin hstate).of_le (by norm_num)
  obtain ⟨a, cross, b, ha, hcross, hb, hsquare⟩ :=
    exists_sixNodeOneFaceLowerRootGapNormalizedIncrement_intrinsicSquare_of_pairSubmersion
      (alpha := alpha) (pivot := pivot) hord.injective hsum hdet henergy
        hdetNext henergyNext hfixed hK horder hgap₀ rankTwo
  have hzero := sixNodeOneFace_movingNormals_origin_eq_zero
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergy
      hdetNext henergyNext hfixed hK horder
  have hz₀ : z origin = 0 := by
    simpa only [z, origin] using hzero.1
  have hs₀ : s origin = 0 := by
    simpa only [s, origin] using hzero.2.1
  have hSS : fderiv ℝ
      (fun p : sixNodeOneFaceRetainedTangent alpha ↦ s (p, 0)) 0
      rankTwo.upperVector = 1 := by
    rw [fderiv_horizontalFace_apply]
    · simpa only [s, origin, sixNodeOneFaceWeightChartOrigin] using
        rankTwo.upper_upper
    · exact hsA'.differentiableAt
  have hSZ : fderiv ℝ
      (fun p : sixNodeOneFaceRetainedTangent alpha ↦ s (p, 0)) 0
      rankTwo.lowerVector = 0 := by
    rw [fderiv_horizontalFace_apply]
    · simpa only [s, origin, sixNodeOneFaceWeightChartOrigin] using
        rankTwo.upper_lower
    · exact hsA'.differentiableAt
  have hZS : fderiv ℝ
      (fun p : sixNodeOneFaceRetainedTangent alpha ↦ z (p, 0)) 0
      rankTwo.upperVector = 0 := by
    rw [fderiv_horizontalFace_apply]
    · simpa only [z, origin, sixNodeOneFaceWeightChartOrigin] using
        rankTwo.lower_upper
    · exact hzA'.differentiableAt
  have hZZ : fderiv ℝ
      (fun p : sixNodeOneFaceRetainedTangent alpha ↦ z (p, 0)) 0
      rankTwo.lowerVector = 1 := by
    rw [fderiv_horizontalFace_apply]
    · simpa only [z, origin, sixNodeOneFaceWeightChartOrigin] using
        rankTwo.lower_lower
    · exact hzA'.differentiableAt
  have hface : ∀ᶠ p : sixNodeOneFaceRetainedTangent alpha in nhds 0,
      z (p, 0) = 0 → q (p, 0) = 0 := by
    simpa only [z, q] using
      eventually_sixNodeOneFaceLowerRootGapNormalizedIncrement_eq_zero_on_zeroAmplitude
        (alpha := alpha) (pivot := pivot) hord.injective hap hbaseAlpha
          hsum hdet henergy hdetNext henergyNext hK horder rfl
  have hqEven : (fun p : SixNodeOneFaceWeightChartSpace alpha ↦
      q (p.1, -p.2)) =ᶠ[nhds origin] q := by
    filter_upwards [] with p
    exact sixNodeOneFaceLowerRootGapNormalizedIncrement_neg
      lam base alpha pivot p.1 p.2
  have hzEven : (fun p : SixNodeOneFaceWeightChartSpace alpha ↦
      z (p.1, -p.2)) =ᶠ[nhds origin] z := by
    filter_upwards [] with p
    exact (sixNodeOneFace_movingNormals_neg
      lam base alpha pivot p.1 p.2).1
  have hsEven : (fun p : SixNodeOneFaceWeightChartSpace alpha ↦
      s (p.1, -p.2)) =ᶠ[nhds origin] s := by
    filter_upwards [] with p
    exact (sixNodeOneFace_movingNormals_neg
      lam base alpha pivot p.1 p.2).2.1
  have hLEven : (fun p : SixNodeOneFaceWeightChartSpace alpha ↦
      L (p.1, -p.2)) =ᶠ[nhds origin] L := by
    filter_upwards [] with p
    dsimp only [L, sixNodeOneFaceLowerRootRegularizedPrincipal]
    simp only [sixNodeOneFaceCurrentLowerRoot,
      sixNodeOneFaceCurrentUpperRoot,
      sixNodeOneFaceCurrentQuadraticCoefficients]
    rw [sixNodeOneFaceWeight_neg]
  have hrecovery : ∀ᶠ p in nhds origin, p.2 ^ 2 = unit p * gap p := by
    simpa only [origin, unit, gap] using
      eventually_sixNodeOneFaceUpper_endpoint_recovery_full_neighborhood
        (alpha := alpha) (pivot := pivot) hord halpha hap hbaseAlpha hdet
          henergy hdetNext henergyNext hP hK horder
  obtain ⟨A, B, hA, hB, hAbase, hAfixed, hcolon⟩ :=
    exists_locallyContinuous_primary_promotion_of_rankTwo_faceVanishing_even_intrinsicSquare
      (p₀ := (0 : sixNodeOneFaceRetainedTangent alpha))
      (vS := rankTwo.upperVector) (vZ := rankTwo.lowerVector)
      (show ContDiffAt ℝ 4 q origin from hqA.contDiffAt)
      (show ContDiffAt ℝ 4 z origin from hzA'.contDiffAt)
      (show ContDiffAt ℝ 4 s origin from hsA'.contDiffAt)
      hL ha hcross hb hz₀ hs₀ hSS hSZ hZS hZZ
      (by simpa only [q, z, s, L, origin,
        sixNodeOneFaceWeightChartOrigin] using hsquare)
      hface hqEven hzEven hsEven hLEven hunit hrecovery
  exact ⟨A, B, by simpa only [origin,
      sixNodeOneFaceWeightChartOrigin] using hA,
    by simpa only [origin, sixNodeOneFaceWeightChartOrigin] using hB,
    by simpa only [origin, L, sixNodeOneFaceWeightChartOrigin] using hAbase,
    by simpa only [origin, z, s, L,
      sixNodeOneFaceWeightChartOrigin] using hAfixed,
    by simpa only [origin, q, z, gap, s,
      sixNodeOneFaceWeightChartOrigin] using hcolon⟩

end

end ProofProject
