module

public import ProofProject.SixNodeOneFaceQuadraticGcdNormalCrossingCharts
public import ProofProject.SixNodeOneFaceRootOuterRegularizedJet
public import ProofProject.SixNodeOneFaceRetainedRootFaceIncidence
public import ProofProject.SixNodeOneFaceEndpointRecoveryNeighborhood
public import ProofProject.SixNodeSignedSourceRootOuterNormalCrossingPunctured
public import ProofProject.SixNodeSignedSourceRootOuterNormalCrossingPromotion
public import ProofProject.SixNodeSignedSourceRootOuterNormalCrossingLocalContinuity
public import ProofProject.SixNodePositiveRootIncrementNormalCrossingColon

@[expose] public section


/-!
# One-face actual-primary root colons at a normal crossing

The one-face quadratic-gcd charts replace the rank-two normal-pair chart.
For the deleted root, the punctured regularized jet extends across the two
crossing axes and gives an intrinsic square.  For the retained root, the
full corner jet and the exact zero-amplitude incidence give the square with
face vanishing needed to promote the signed amplitude square to the
physical endpoint gap.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set

set_option maxHeartbeats 16000000

/-- Lower-deleted endpoint: a lower-primary normal-crossing chart supplies
the deleted lower-root amplitude colon. -/
theorem
    exists_sixNodeOneFaceLowerRootIncrement_amplitudeColon_locallyContinuous_of_normalCrossingChart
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
    (chart : HorizontalNormalCrossingChartData (P := ℝ)
      (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
      (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.2)
      (sixNodeOneFaceWeightChartOrigin alpha)) :
    ∃ A B : SixNodeOneFaceWeightChartSpace alpha → ℝ,
      (∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
        ContinuousAt A p) ∧
      (∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
        ContinuousAt B p) ∧
      A (sixNodeOneFaceWeightChartOrigin alpha) =
        sixNodeOneFaceLowerRootRecoveredPrimary
          lam base alpha pivot (sixNodeOneFaceWeightChartOrigin alpha) ∧
      (∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
        sixNodeOneFaceCurrentLowerMovingNormal
              lam base alpha pivot p = 0 →
          sixNodeOneFaceCurrentUpperMovingNormal
              lam base alpha pivot p = 0 →
          A p = sixNodeOneFaceLowerRootRecoveredPrimary
            lam base alpha pivot p) ∧
      ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
        sixNodeOneFaceLowerRootIncrement lam base alpha pivot p =
          p.2 ^ 2 *
            (sixNodeOneFaceCurrentLowerMovingNormal
                  lam base alpha pivot p * A p +
              sixNodeUpperRootGapWeight lam
                    (sixNodeOneFaceCurrentUpperRoot
                      lam base alpha pivot p) *
                sixNodeOneFaceCurrentUpperMovingNormal
                    lam base alpha pivot p ^ 2 * B p) := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let q := sixNodeOneFaceLowerRootIncrementAnalyticOuterQuotient
    lam base alpha pivot
  let z := sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
  let s := sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
  let L := sixNodeOneFaceLowerRootRecoveredPrimary lam base alpha pivot
  let f := sixNodeOneFaceLowerRootRegularizedRemainder
    lam base alpha pivot
  let gap : SixNodeOneFaceWeightChartSpace alpha → ℝ := fun p ↦
    sixNodeUpperRootGapWeight lam
      (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p)
  have hf : ContDiffAt ℝ 2 f origin := by
    simpa only [f, origin] using
      (contDiffAt_sixNodeOneFaceLowerRootRegularizedRemainder
        (alpha := alpha) (pivot := pivot) hord halpha hdet
          henergyPos hdetNext henergyNext hfixed hP hK horder hsigma).of_le
            (by norm_num)
  have hpuncturedRaw : ∀ᶠ p in nhds origin,
      z p = 0 → s p = 0 → p.2 ≠ 0 →
        f p = 0 ∧ fderiv ℝ f p = 0 := by
    simpa only [origin, z, s, f] using
      eventually_sixNodeOneFaceLowerRootRegularizedRemainder_punctured_jet
        (alpha := alpha) (pivot := pivot) hord halpha hap hbaseAlpha
          hbaseRetained hsum hdet henergyPos hdetNext henergyNext hfixed
            hP hK horder hsigma
  have hpunctured : ∀ᶠ p in nhds origin,
      z p = 0 → s p = 0 →
      (chart.chart p).1.1.1.1 ≠ 0 →
      (chart.chart p).1.1.1.2 ≠ 0 →
        f p = 0 ∧ fderiv ℝ f p = 0 := by
    filter_upwards [hpuncturedRaw, chart.horizontal_eq] with p hp hh
    intro hz hs _hfirst hsecond
    exact hp hz hs (hh.trans_ne hsecond)
  have hcorner : ∀ᶠ p in nhds origin,
      z p = 0 → s p = 0 →
        f p = 0 ∧ fderiv ℝ f p = 0 :=
    chart.eventually_corner_jet_of_punctured_amplitudes hf hpunctured
  have hq : ContDiffAt ℝ 8 q origin := by
    simpa only [q, origin] using
      (analyticAt_sixNodeOneFaceLowerRootIncrementAnalyticOuterQuotient
        (alpha := alpha) (pivot := pivot) hord.injective hdet
          henergyPos.ne' hdetNext henergyNext hfixed hK horder).contDiffAt
  obtain ⟨hzA, hsA⟩ := analyticAt_sixNodeOneFaceCurrentMovingNormals
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergyPos.ne'
      hdetNext henergyNext hK horder
  have hz8 : ContDiffAt ℝ 8 z origin := by
    simpa only [z, origin] using hzA.contDiffAt
  have hs8 : ContDiffAt ℝ 8 s origin := by
    simpa only [s, origin] using hsA.contDiffAt
  have hL : ContDiffAt ℝ 8 L origin := by
    simpa only [L, origin] using
      (contDiffAt_sixNodeOneFaceLowerRootRecoveredPrimary
        (alpha := alpha) (pivot := pivot) hord halpha hdet
          henergyPos.ne' henergyPos hP hK horder hsigma).1.of_le
            (by norm_num)
  have hcorner' : ∀ᶠ p in nhds origin,
      z p = 0 → s p = 0 →
        q p - z p * L p = 0 ∧
          fderiv ℝ (fun y ↦ q y - z y * L y) p = 0 := by
    filter_upwards [hcorner] with p hp
    intro hz hs
    obtain ⟨hvalue, hderiv⟩ := hp hz hs
    refine ⟨?_, ?_⟩
    · simpa only [f, q, z, L,
        sixNodeOneFaceLowerRootRegularizedRemainder] using hvalue
    · change fderiv ℝ
        (sixNodeOneFaceLowerRootRegularizedRemainder
          lam base alpha pivot) p = 0
      exact hderiv
  obtain ⟨a, cross, b, ha, hcross, hb, hsquare⟩ :=
    exists_contDiffAt_intrinsicSquare_of_normalCrossing_corner_jet
      chart hq hz8 hs8 hL hcorner'
  obtain ⟨_currentLower, hcurrentUpper⟩ :=
    analyticAt_sixNodeOneFaceCurrentRoots
      (alpha := alpha) (pivot := pivot) hord.injective hdet
        henergyPos.ne' hK horder
  have hcurrentUpper4 : ContDiffAt ℝ 4
      (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot) origin :=
    hcurrentUpper.contDiffAt
  have hgap : ContDiffAt ℝ 4 gap origin := by
    change ContDiffAt ℝ 4 (fun p ↦
      (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p - lam 3) *
        (lam 4 - sixNodeOneFaceCurrentUpperRoot
          lam base alpha pivot p)) origin
    exact (hcurrentUpper4.sub contDiffAt_const).mul
      (contDiffAt_const.sub hcurrentUpper4)
  have hroots₀ := sixNodeOneFace_currentRoots_origin_eq
    (alpha := alpha) (pivot := pivot) hK horder
  have hgap₀ : gap origin ≠ 0 := by
    have hpos : 0 < gap origin := by
      change 0 <
        (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot origin - lam 3) *
          (lam 4 - sixNodeOneFaceCurrentUpperRoot
            lam base alpha pivot origin)
      rw [hroots₀.2]
      exact mul_pos (sub_pos.mpr hsigma.1) (sub_pos.mpr hsigma.2)
    exact hpos.ne'
  let A : SixNodeOneFaceWeightChartSpace alpha → ℝ := fun p ↦
    L p + z p * a p + s p * cross p
  let B : SixNodeOneFaceWeightChartSpace alpha → ℝ := fun p ↦
    b p / gap p
  have hA : ContDiffAt ℝ 4 A origin :=
    ((hL.of_le (by norm_num)).add ((hz8.of_le (by norm_num)).mul ha)).add
      ((hs8.of_le (by norm_num)).mul hcross)
  have hB : ContDiffAt ℝ 4 B origin := hb.div hgap hgap₀
  have hzero := sixNodeOneFace_movingNormals_origin_eq_zero
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergyPos.ne'
      hdetNext henergyNext hfixed hK horder
  have hz₀ : z origin = 0 := by simpa only [z, origin] using hzero.1
  have hs₀ : s origin = 0 := by simpa only [s, origin] using hzero.2.1
  have hA₀ : A origin = L origin := by simp [A, hz₀, hs₀]
  have hgapNe : ∀ᶠ p in nhds origin, gap p ≠ 0 :=
    hgap.continuousAt (eventually_ne_nhds hgap₀)
  have houter :=
    eventually_sixNodeOneFaceLowerRootIncrement_eq_sq_mul_analyticOuterQuotient
      (alpha := alpha) (pivot := pivot) hord.injective hap hbaseAlpha
        hdet henergyPos.ne' hdetNext henergyNext hfixed hK horder
  refine ⟨A, B, ?_, ?_, hA₀, ?_, ?_⟩
  · filter_upwards [hA.eventually (by norm_num)] with p hp
    exact hp.continuousAt
  · filter_upwards [hB.eventually (by norm_num)] with p hp
    exact hp.continuousAt
  · filter_upwards [] with p hzP hsP
    simp [A, L, z, s, hzP, hsP]
  · filter_upwards [hsquare, houter, hgapNe] with p hsquareP houterP hgapP
    rw [houterP]
    change p.2 ^ 2 * q p =
      p.2 ^ 2 * (z p * A p + gap p * s p ^ 2 * B p)
    rw [hsquareP]
    change p.2 ^ 2 *
        (z p * L p + z p ^ 2 * a p + z p * s p * cross p +
          s p ^ 2 * b p) =
      p.2 ^ 2 * (z p * A p + gap p * s p ^ 2 * B p)
    dsimp only [A, B]
    field_simp [hgapP]

/-- Upper-deleted endpoint: an upper-primary normal-crossing chart supplies
the deleted upper-root amplitude colon. -/
theorem
    exists_sixNodeOneFaceUpperRootIncrement_amplitudeColon_locallyContinuous_of_normalCrossingChart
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
    (chart : HorizontalNormalCrossingChartData (P := ℝ)
      (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
      (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.2)
      (sixNodeOneFaceWeightChartOrigin alpha)) :
    ∃ A B : SixNodeOneFaceWeightChartSpace alpha → ℝ,
      (∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
        ContinuousAt A p) ∧
      (∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
        ContinuousAt B p) ∧
      A (sixNodeOneFaceWeightChartOrigin alpha) =
        sixNodeOneFaceUpperRootRecoveredPrimary
          lam base alpha pivot (sixNodeOneFaceWeightChartOrigin alpha) ∧
      (∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
        sixNodeOneFaceCurrentUpperMovingNormal
              lam base alpha pivot p = 0 →
          sixNodeOneFaceCurrentLowerMovingNormal
              lam base alpha pivot p = 0 →
          A p = sixNodeOneFaceUpperRootRecoveredPrimary
            lam base alpha pivot p) ∧
      ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
        sixNodeOneFaceUpperRootIncrement lam base alpha pivot p =
          p.2 ^ 2 *
            (sixNodeOneFaceCurrentUpperMovingNormal
                  lam base alpha pivot p * A p +
              sixNodeLowerRootGapWeight lam
                    (sixNodeOneFaceCurrentLowerRoot
                      lam base alpha pivot p) *
                sixNodeOneFaceCurrentLowerMovingNormal
                    lam base alpha pivot p ^ 2 * B p) := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let q := sixNodeOneFaceUpperRootIncrementAnalyticOuterQuotient
    lam base alpha pivot
  let z := sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
  let s := sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
  let L := sixNodeOneFaceUpperRootRecoveredPrimary lam base alpha pivot
  let f := sixNodeOneFaceUpperRootRegularizedRemainder
    lam base alpha pivot
  let gap : SixNodeOneFaceWeightChartSpace alpha → ℝ := fun p ↦
    sixNodeLowerRootGapWeight lam
      (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p)
  have hf : ContDiffAt ℝ 2 f origin := by
    simpa only [f, origin] using
      (contDiffAt_sixNodeOneFaceUpperRootRegularizedRemainder
        (alpha := alpha) (pivot := pivot) hord halpha hdet
          henergyPos hdetNext henergyNext hfixed hP hK horder hrho).of_le
            (by norm_num)
  have hpuncturedRaw : ∀ᶠ p in nhds origin,
      z p = 0 → s p = 0 → p.2 ≠ 0 →
        f p = 0 ∧ fderiv ℝ f p = 0 := by
    simpa only [origin, z, s, f] using
      eventually_sixNodeOneFaceUpperRootRegularizedRemainder_punctured_jet
        (alpha := alpha) (pivot := pivot) hord halpha hap hbaseAlpha
          hbaseRetained hsum hdet henergyPos hdetNext henergyNext hfixed
            hP hK horder hrho
  have hpunctured : ∀ᶠ p in nhds origin,
      z p = 0 → s p = 0 →
      (chart.chart p).1.1.1.1 ≠ 0 →
      (chart.chart p).1.1.1.2 ≠ 0 →
        f p = 0 ∧ fderiv ℝ f p = 0 := by
    filter_upwards [hpuncturedRaw, chart.horizontal_eq] with p hp hh
    intro hz hs _hfirst hsecond
    exact hp hz hs (hh.trans_ne hsecond)
  have hcorner : ∀ᶠ p in nhds origin,
      z p = 0 → s p = 0 →
        f p = 0 ∧ fderiv ℝ f p = 0 :=
    chart.eventually_corner_jet_of_punctured_amplitudes hf hpunctured
  have hq : ContDiffAt ℝ 8 q origin := by
    simpa only [q, origin] using
      (analyticAt_sixNodeOneFaceUpperRootIncrementAnalyticOuterQuotient
        (alpha := alpha) (pivot := pivot) hord.injective hdet
          henergyPos.ne' hdetNext henergyNext hfixed hK horder).contDiffAt
  obtain ⟨hsA, hzA⟩ := analyticAt_sixNodeOneFaceCurrentMovingNormals
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergyPos.ne'
      hdetNext henergyNext hK horder
  have hz8 : ContDiffAt ℝ 8 z origin := by
    simpa only [z, origin] using hzA.contDiffAt
  have hs8 : ContDiffAt ℝ 8 s origin := by
    simpa only [s, origin] using hsA.contDiffAt
  have hL : ContDiffAt ℝ 8 L origin := by
    simpa only [L, origin] using
      (contDiffAt_sixNodeOneFaceUpperRootRecoveredPrimary
        (alpha := alpha) (pivot := pivot) hord halpha hdet
          henergyPos.ne' henergyPos hP hK horder hrho).1.of_le
            (by norm_num)
  have hcorner' : ∀ᶠ p in nhds origin,
      z p = 0 → s p = 0 →
        q p - z p * L p = 0 ∧
          fderiv ℝ (fun y ↦ q y - z y * L y) p = 0 := by
    filter_upwards [hcorner] with p hp
    intro hz hs
    obtain ⟨hvalue, hderiv⟩ := hp hz hs
    refine ⟨?_, ?_⟩
    · simpa only [f, q, z, L,
        sixNodeOneFaceUpperRootRegularizedRemainder] using hvalue
    · change fderiv ℝ
        (sixNodeOneFaceUpperRootRegularizedRemainder
          lam base alpha pivot) p = 0
      exact hderiv
  obtain ⟨a, cross, b, ha, hcross, hb, hsquare⟩ :=
    exists_contDiffAt_intrinsicSquare_of_normalCrossing_corner_jet
      chart hq hz8 hs8 hL hcorner'
  obtain ⟨hcurrentLower, _currentUpper⟩ :=
    analyticAt_sixNodeOneFaceCurrentRoots
      (alpha := alpha) (pivot := pivot) hord.injective hdet
        henergyPos.ne' hK horder
  have hcurrentLower4 : ContDiffAt ℝ 4
      (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot) origin :=
    hcurrentLower.contDiffAt
  have hgap : ContDiffAt ℝ 4 gap origin := by
    change ContDiffAt ℝ 4 (fun p ↦
      (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p - lam 1) *
        (lam 2 - sixNodeOneFaceCurrentLowerRoot
          lam base alpha pivot p)) origin
    exact (hcurrentLower4.sub contDiffAt_const).mul
      (contDiffAt_const.sub hcurrentLower4)
  have hroots₀ := sixNodeOneFace_currentRoots_origin_eq
    (alpha := alpha) (pivot := pivot) hK horder
  have hgap₀ : gap origin ≠ 0 := by
    have hpos : 0 < gap origin := by
      change 0 <
        (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot origin - lam 1) *
          (lam 2 - sixNodeOneFaceCurrentLowerRoot
            lam base alpha pivot origin)
      rw [hroots₀.1]
      exact mul_pos (sub_pos.mpr hrho.1) (sub_pos.mpr hrho.2)
    exact hpos.ne'
  let A : SixNodeOneFaceWeightChartSpace alpha → ℝ := fun p ↦
    L p + z p * a p + s p * cross p
  let B : SixNodeOneFaceWeightChartSpace alpha → ℝ := fun p ↦
    b p / gap p
  have hA : ContDiffAt ℝ 4 A origin :=
    ((hL.of_le (by norm_num)).add ((hz8.of_le (by norm_num)).mul ha)).add
      ((hs8.of_le (by norm_num)).mul hcross)
  have hB : ContDiffAt ℝ 4 B origin := hb.div hgap hgap₀
  have hzero := sixNodeOneFace_movingNormals_origin_eq_zero
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergyPos.ne'
      hdetNext henergyNext hfixed hK horder
  have hz₀ : z origin = 0 := by simpa only [z, origin] using hzero.2.1
  have hs₀ : s origin = 0 := by simpa only [s, origin] using hzero.1
  have hA₀ : A origin = L origin := by simp [A, hz₀, hs₀]
  have hgapNe : ∀ᶠ p in nhds origin, gap p ≠ 0 :=
    hgap.continuousAt (eventually_ne_nhds hgap₀)
  have houter :=
    eventually_sixNodeOneFaceUpperRootIncrement_eq_sq_mul_analyticOuterQuotient
      (alpha := alpha) (pivot := pivot) hord.injective hap hbaseAlpha
        hdet henergyPos.ne' hdetNext henergyNext hfixed hK horder
  refine ⟨A, B, ?_, ?_, hA₀, ?_, ?_⟩
  · filter_upwards [hA.eventually (by norm_num)] with p hp
    exact hp.continuousAt
  · filter_upwards [hB.eventually (by norm_num)] with p hp
    exact hp.continuousAt
  · filter_upwards [] with p hzP hsP
    simp [A, L, z, s, hzP, hsP]
  · filter_upwards [hsquare, houter, hgapNe] with p hsquareP houterP hgapP
    rw [houterP]
    change p.2 ^ 2 * q p =
      p.2 ^ 2 * (z p * A p + gap p * s p ^ 2 * B p)
    rw [hsquareP]
    change p.2 ^ 2 *
        (z p * L p + z p ^ 2 * a p + z p * s p * cross p +
          s p ^ 2 * b p) =
      p.2 ^ 2 * (z p * A p + gap p * s p ^ 2 * B p)
    dsimp only [A, B]
    field_simp [hgapP]

/-- Lower-deleted endpoint: an upper-primary normal-crossing chart supplies
the normalized retained upper-root colon. -/
theorem
    exists_sixNodeOneFaceUpperRootGapNormalizedIncrement_colon_continuousAt_of_normalCrossingChart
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
    (chart : HorizontalNormalCrossingChartData (P := ℝ)
      (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
      (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.2)
      (sixNodeOneFaceWeightChartOrigin alpha)) :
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
  have hupperGap : sixNodeUpperRootGapWeight lam sigma₀ ≠ 0 :=
    (sixNodeUpperRootGapWeight_pos hsigma).ne'
  have hq : ContDiffAt ℝ 8 q origin := by
    simpa only [q, origin] using
      (analyticAt_sixNodeOneFaceUpperRootGapNormalizedIncrement
        (alpha := alpha) (pivot := pivot) hord.injective hdet henergy
          hdetNext henergyNext hfixed hK horder hupperGap).contDiffAt
  obtain ⟨hsA, hzA⟩ := analyticAt_sixNodeOneFaceCurrentMovingNormals
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergy
      hdetNext henergyNext hK horder
  have hz8 : ContDiffAt ℝ 8 z origin := by
    simpa only [z, origin] using hzA.contDiffAt
  have hs8 : ContDiffAt ℝ 8 s origin := by
    simpa only [s, origin] using hsA.contDiffAt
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
    · exact Prod.ext (by simpa only [rho, origin] using hrho₀)
        (by simpa only [sigma, origin] using hsigma₀)
  have hL : ContDiffAt ℝ 8 L origin := by
    have hout := contDiffAt_sixNodeUpperRootRegularizedPrincipalCoefficient
      hdet henergy horder.ne
    rw [← hstate₀] at hout
    change ContDiffAt ℝ 8 (fun p ↦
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
  have hcorner : ∀ᶠ p in nhds origin,
      z p = 0 → s p = 0 →
        q p - z p * L p = 0 ∧
          fderiv ℝ (fun x ↦ q x - z x * L x) p = 0 := by
    simpa only [q, z, s, L, origin] using
      eventually_sixNodeOneFaceUpperRootGapNormalizedRemainder_corner_jet
        (alpha := alpha) (pivot := pivot) hord.injective hap hbaseAlpha
          hsum hdet henergy hdetNext henergyNext hfixed hK horder
            hupperGap
  have hfaceRet : ∀ᶠ v : sixNodeOneFaceRetainedTangent alpha in nhds 0,
      z (v, 0) = 0 → q (v, 0) = 0 := by
    simpa only [z, q] using
      eventually_sixNodeOneFaceUpperRootGapNormalizedIncrement_eq_zero_on_zeroAmplitude
        (alpha := alpha) (pivot := pivot) hord.injective hap hbaseAlpha
          hsum hdet henergy hdetNext henergyNext hK horder rfl
  have hfstT : Tendsto
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.1)
      (nhds origin) (nhds 0) := by
    have hc : ContinuousAt
        (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.1) origin := by
      fun_prop
    simpa [origin, sixNodeOneFaceWeightChartOrigin] using hc.tendsto
  have hfaceRaw := hfstT.eventually hfaceRet
  have hface : ∀ᶠ p in nhds origin,
      p.2 = 0 → z p = 0 → q p - z p * L p = 0 := by
    filter_upwards [hfaceRaw] with p hp
    intro hamp hz0
    have hpEq : p = (p.1, 0) := Prod.ext rfl hamp
    rw [hpEq] at hz0 ⊢
    have hq0 := hp (by simpa only [z] using hz0)
    rw [hq0, show z (p.1, 0) = 0 by simpa only using hz0]
    ring
  obtain ⟨quad, cross, residual, hquad, hcross, hresidual,
      hdecomp, hresidualFace⟩ :=
    chart.exists_pair_sq_decomposition_and_face
      (hq.sub (hz8.mul hL)) hcorner hface
  have hsquare : ∀ᶠ p in nhds origin,
      q p = z p * L p + z p ^ 2 * quad p +
        z p * s p * cross p + s p ^ 2 * residual p := by
    filter_upwards [hdecomp] with p hp
    change q p - z p * L p =
      z p ^ 2 * quad p + z p * s p * cross p +
        s p ^ 2 * residual p at hp
    linarith
  have hqEven : (fun p : SixNodeOneFaceWeightChartSpace alpha ↦
      q (p.1, -p.2)) =ᶠ[nhds origin] q := by
    filter_upwards [] with p
    exact sixNodeOneFaceUpperRootGapNormalizedIncrement_neg
      lam base alpha pivot p.1 p.2
  have hzEven : (fun p : SixNodeOneFaceWeightChartSpace alpha ↦
      z (p.1, -p.2)) =ᶠ[nhds origin] z := by
    filter_upwards [] with p
    exact (sixNodeOneFace_movingNormals_neg
      lam base alpha pivot p.1 p.2).2.1
  have hsEven : (fun p : SixNodeOneFaceWeightChartSpace alpha ↦
      s (p.1, -p.2)) =ᶠ[nhds origin] s := by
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
    exists_locallyContinuous_primary_endpointGap_promotion_of_normalCrossing_decomposition
      chart (hL.of_le (by norm_num)) (hz8.of_le (by norm_num))
        (hs8.of_le (by norm_num)) (hquad.of_le (by norm_num))
          (hcross.of_le (by norm_num)) hresidual
          hsquare hresidualFace hqEven hzEven hsEven hLEven
            (hunit.of_le (by norm_num)) hrecovery
  have horigin : origin =
      (0 : SixNodeOneFaceWeightChartSpace alpha) := rfl
  have horigin' : sixNodeOneFaceWeightChartOrigin alpha =
      (0 : SixNodeOneFaceWeightChartSpace alpha) := rfl
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [horigin'] using hA
  · simpa only [horigin'] using hB
  · simpa only [horigin', L] using hAbase
  · simpa only [horigin', z, s, L] using hAfixed
  · change ∀ᶠ p : SixNodeOneFaceWeightChartSpace alpha in nhds 0,
      q p = z p * A p + gap p * s p ^ 2 * B p
    simpa only [q, z, gap, s] using hcolon

/-- Upper-deleted endpoint: a lower-primary normal-crossing chart supplies
the normalized retained lower-root colon. -/
theorem
    exists_sixNodeOneFaceLowerRootGapNormalizedIncrement_colon_continuousAt_of_normalCrossingChart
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
    (chart : HorizontalNormalCrossingChartData (P := ℝ)
      (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
      (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.2)
      (sixNodeOneFaceWeightChartOrigin alpha)) :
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
  have hlowerGap : sixNodeLowerRootGapWeight lam rho₀ ≠ 0 :=
    (sixNodeLowerRootGapWeight_pos hrho).ne'
  have hq : ContDiffAt ℝ 8 q origin := by
    simpa only [q, origin] using
      (analyticAt_sixNodeOneFaceLowerRootGapNormalizedIncrement
        (alpha := alpha) (pivot := pivot) hord.injective hdet henergy
          hdetNext henergyNext hfixed hK horder hlowerGap).contDiffAt
  obtain ⟨hzA, hsA⟩ := analyticAt_sixNodeOneFaceCurrentMovingNormals
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergy
      hdetNext henergyNext hK horder
  have hz8 : ContDiffAt ℝ 8 z origin := by
    simpa only [z, origin] using hzA.contDiffAt
  have hs8 : ContDiffAt ℝ 8 s origin := by
    simpa only [s, origin] using hsA.contDiffAt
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
    · exact Prod.ext (by simpa only [rho, origin] using hrho₀)
        (by simpa only [sigma, origin] using hsigma₀)
  have hL : ContDiffAt ℝ 8 L origin := by
    have hout := contDiffAt_sixNodeLowerRootRegularizedPrincipalCoefficient
      hdet henergy horder.ne
    rw [← hstate₀] at hout
    change ContDiffAt ℝ 8 (fun p ↦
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
  have hcorner : ∀ᶠ p in nhds origin,
      z p = 0 → s p = 0 →
        q p - z p * L p = 0 ∧
          fderiv ℝ (fun x ↦ q x - z x * L x) p = 0 := by
    simpa only [q, z, s, L, origin] using
      eventually_sixNodeOneFaceLowerRootGapNormalizedRemainder_corner_jet
        (alpha := alpha) (pivot := pivot) hord.injective hsum hdet
          henergy hdetNext henergyNext hfixed hK horder hlowerGap
  have hfaceRet : ∀ᶠ v : sixNodeOneFaceRetainedTangent alpha in nhds 0,
      z (v, 0) = 0 → q (v, 0) = 0 := by
    simpa only [z, q] using
      eventually_sixNodeOneFaceLowerRootGapNormalizedIncrement_eq_zero_on_zeroAmplitude
        (alpha := alpha) (pivot := pivot) hord.injective hap hbaseAlpha
          hsum hdet henergy hdetNext henergyNext hK horder rfl
  have hfstT : Tendsto
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.1)
      (nhds origin) (nhds 0) := by
    have hc : ContinuousAt
        (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.1) origin := by
      fun_prop
    simpa [origin, sixNodeOneFaceWeightChartOrigin] using hc.tendsto
  have hfaceRaw := hfstT.eventually hfaceRet
  have hface : ∀ᶠ p in nhds origin,
      p.2 = 0 → z p = 0 → q p - z p * L p = 0 := by
    filter_upwards [hfaceRaw] with p hp
    intro hamp hz0
    have hpEq : p = (p.1, 0) := Prod.ext rfl hamp
    rw [hpEq] at hz0 ⊢
    have hq0 := hp (by simpa only [z] using hz0)
    rw [hq0, show z (p.1, 0) = 0 by simpa only using hz0]
    ring
  obtain ⟨quad, cross, residual, hquad, hcross, hresidual,
      hdecomp, hresidualFace⟩ :=
    chart.exists_pair_sq_decomposition_and_face
      (hq.sub (hz8.mul hL)) hcorner hface
  have hsquare : ∀ᶠ p in nhds origin,
      q p = z p * L p + z p ^ 2 * quad p +
        z p * s p * cross p + s p ^ 2 * residual p := by
    filter_upwards [hdecomp] with p hp
    change q p - z p * L p =
      z p ^ 2 * quad p + z p * s p * cross p +
        s p ^ 2 * residual p at hp
    linarith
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
    exists_locallyContinuous_primary_endpointGap_promotion_of_normalCrossing_decomposition
      chart (hL.of_le (by norm_num)) (hz8.of_le (by norm_num))
        (hs8.of_le (by norm_num)) (hquad.of_le (by norm_num))
          (hcross.of_le (by norm_num)) hresidual
          hsquare hresidualFace hqEven hzEven hsEven hLEven
            (hunit.of_le (by norm_num)) hrecovery
  have horigin' : sixNodeOneFaceWeightChartOrigin alpha =
      (0 : SixNodeOneFaceWeightChartSpace alpha) := rfl
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [horigin'] using hA
  · simpa only [horigin'] using hB
  · simpa only [horigin', L] using hAbase
  · simpa only [horigin', z, s, L] using hAfixed
  · change ∀ᶠ p : SixNodeOneFaceWeightChartSpace alpha in nhds 0,
      q p = z p * A p + gap p * s p ^ 2 * B p
    simpa only [q, z, gap, s] using hcolon

end

end ProofProject
