module

public import ProofProject.SixNodeOneFaceRootOuterIntrinsicSquare

@[expose] public section


/-!
# Locally continuous one-face endpoint root colons

At a one-face endpoint the opposite labelled root remains strictly inside
its root interval. The intrinsic pair-square for the singular root-outer
quotient can therefore absorb its opposite-gap factor by ordinary smooth
division. Multiplication by the signed missing-weight square gives
the exact root-increment colon used by a source-coordinate adapter.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set

set_option maxHeartbeats 10000000

/-- Lower deleted endpoint: the lower root increment has a locally
continuous signed-amplitude colon. The opposite upper gap is kept literal,
so this statement already has the inner form required by the root increment estimates. -/
theorem
    exists_sixNodeOneFaceLowerRootIncrement_amplitudeColon_locallyContinuous_of_pairSubmersion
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
  let z := sixNodeOneFaceCurrentLowerMovingNormal
    lam base alpha pivot
  let s := sixNodeOneFaceCurrentUpperMovingNormal
    lam base alpha pivot
  let L := sixNodeOneFaceLowerRootRecoveredPrimary
    lam base alpha pivot
  let gap : SixNodeOneFaceWeightChartSpace alpha → ℝ := fun p ↦
    sixNodeUpperRootGapWeight lam
      (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p)
  obtain ⟨a, cross, b, ha, hcross, hb, hsquare⟩ :=
    exists_sixNodeOneFaceLowerRootIncrementAnalyticOuterQuotient_intrinsicSquare_of_pairSubmersion
      (alpha := alpha) (pivot := pivot) hord halpha hap hbaseAlpha
        hbaseRetained hsum hdet henergyPos hdetNext henergyNext hfixed hP
        hK horder hsigma rankTwo
  obtain ⟨_currentLower, hcurrentUpper⟩ :=
    analyticAt_sixNodeOneFaceCurrentRoots
      (alpha := alpha) (pivot := pivot) hord.injective hdet
        henergyPos.ne' hK horder
  have hcurrentUpper4 : ContDiffAt ℝ 4
      (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot) origin :=
    hcurrentUpper.contDiffAt
  have hconst3 : ContDiffAt ℝ 4
      (fun _ : SixNodeOneFaceWeightChartSpace alpha ↦ lam 3) origin :=
    contDiffAt_const
  have hconst4 : ContDiffAt ℝ 4
      (fun _ : SixNodeOneFaceWeightChartSpace alpha ↦ lam 4) origin :=
    contDiffAt_const
  have hgap : ContDiffAt ℝ 4 gap origin := by
    change ContDiffAt ℝ 4 (fun p ↦
      (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p - lam 3) *
        (lam 4 - sixNodeOneFaceCurrentUpperRoot
          lam base alpha pivot p)) origin
    exact (hcurrentUpper4.sub hconst3).mul
      (hconst4.sub hcurrentUpper4)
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
  have hL : ContDiffAt ℝ 4 L origin :=
    (contDiffAt_sixNodeOneFaceLowerRootRecoveredPrimary
      (alpha := alpha) (pivot := pivot) hord halpha hdet henergyPos.ne'
        henergyPos hP hK horder hsigma).1.of_le (by norm_num)
  obtain ⟨hz, hs⟩ := analyticAt_sixNodeOneFaceCurrentMovingNormals
      (alpha := alpha) (pivot := pivot) hord.injective hdet henergyPos.ne'
      hdetNext henergyNext hK horder
  have hz4 : ContDiffAt ℝ 4 z origin := hz.contDiffAt
  have hs4 : ContDiffAt ℝ 4 s origin := hs.contDiffAt
  have hA : ContDiffAt ℝ 4 A origin :=
    (hL.add (hz4.mul ha)).add (hs4.mul hcross)
  have hB : ContDiffAt ℝ 4 B origin := hb.div hgap hgap₀
  have hzero := sixNodeOneFace_movingNormals_origin_eq_zero
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergyPos.ne'
      hdetNext henergyNext hfixed hK horder
  have hz₀ : z origin = 0 := by
    simpa only [z, origin] using hzero.1
  have hs₀ : s origin = 0 := by
    simpa only [s, origin] using hzero.2.1
  have hA₀ : A origin = L origin := by
    simp [A, hz₀, hs₀]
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
    rw [houterP, hsquareP]
    change p.2 ^ 2 *
        (z p * L p + z p ^ 2 * a p + z p * s p * cross p +
          s p ^ 2 * b p) =
      p.2 ^ 2 * (z p * A p + gap p * s p ^ 2 * B p)
    dsimp only [A, B]
    field_simp [hgapP]

/-- Upper deleted endpoint: the reflected upper root increment has
the locally continuous signed-amplitude colon. -/
theorem
    exists_sixNodeOneFaceUpperRootIncrement_amplitudeColon_locallyContinuous_of_pairSubmersion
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
  let z := sixNodeOneFaceCurrentUpperMovingNormal
    lam base alpha pivot
  let s := sixNodeOneFaceCurrentLowerMovingNormal
    lam base alpha pivot
  let L := sixNodeOneFaceUpperRootRecoveredPrimary
    lam base alpha pivot
  let gap : SixNodeOneFaceWeightChartSpace alpha → ℝ := fun p ↦
    sixNodeLowerRootGapWeight lam
      (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p)
  obtain ⟨a, cross, b, ha, hcross, hb, hsquare⟩ :=
    exists_sixNodeOneFaceUpperRootIncrementAnalyticOuterQuotient_intrinsicSquare_of_pairSubmersion
      (alpha := alpha) (pivot := pivot) hord halpha hap hbaseAlpha
        hbaseRetained hsum hdet henergyPos hdetNext henergyNext hfixed hP
        hK horder hrho rankTwo
  obtain ⟨hcurrentLower, _currentUpper⟩ :=
    analyticAt_sixNodeOneFaceCurrentRoots
      (alpha := alpha) (pivot := pivot) hord.injective hdet
        henergyPos.ne' hK horder
  have hcurrentLower4 : ContDiffAt ℝ 4
      (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot) origin :=
    hcurrentLower.contDiffAt
  have hconst1 : ContDiffAt ℝ 4
      (fun _ : SixNodeOneFaceWeightChartSpace alpha ↦ lam 1) origin :=
    contDiffAt_const
  have hconst2 : ContDiffAt ℝ 4
      (fun _ : SixNodeOneFaceWeightChartSpace alpha ↦ lam 2) origin :=
    contDiffAt_const
  have hgap : ContDiffAt ℝ 4 gap origin := by
    change ContDiffAt ℝ 4 (fun p ↦
      (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p - lam 1) *
        (lam 2 - sixNodeOneFaceCurrentLowerRoot
          lam base alpha pivot p)) origin
    exact (hcurrentLower4.sub hconst1).mul
      (hconst2.sub hcurrentLower4)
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
  have hL : ContDiffAt ℝ 4 L origin :=
    (contDiffAt_sixNodeOneFaceUpperRootRecoveredPrimary
      (alpha := alpha) (pivot := pivot) hord halpha hdet henergyPos.ne'
        henergyPos hP hK horder hrho).1.of_le (by norm_num)
  obtain ⟨hs, hz⟩ := analyticAt_sixNodeOneFaceCurrentMovingNormals
      (alpha := alpha) (pivot := pivot) hord.injective hdet henergyPos.ne'
      hdetNext henergyNext hK horder
  have hz4 : ContDiffAt ℝ 4 z origin := hz.contDiffAt
  have hs4 : ContDiffAt ℝ 4 s origin := hs.contDiffAt
  have hA : ContDiffAt ℝ 4 A origin :=
    (hL.add (hz4.mul ha)).add (hs4.mul hcross)
  have hB : ContDiffAt ℝ 4 B origin := hb.div hgap hgap₀
  have hzero := sixNodeOneFace_movingNormals_origin_eq_zero
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergyPos.ne'
      hdetNext henergyNext hfixed hK horder
  have hz₀ : z origin = 0 := by
    simpa only [z, origin] using hzero.2.1
  have hs₀ : s origin = 0 := by
    simpa only [s, origin] using hzero.1
  have hA₀ : A origin = L origin := by
    simp [A, hz₀, hs₀]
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
    rw [houterP, hsquareP]
    change p.2 ^ 2 *
        (z p * L p + z p ^ 2 * a p + z p * s p * cross p +
          s p ^ 2 * b p) =
      p.2 ^ 2 * (z p * A p + gap p * s p ^ 2 * B p)
    dsimp only [A, B]
    field_simp [hgapP]

end

end ProofProject
