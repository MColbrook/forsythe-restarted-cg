module

public import ProofProject.AnalyticFixedUnionHorizontalNormalCrossingSquare
public import ProofProject.SixNodeFaceCoefficientAllGcdRawSourceSquare
public import ProofProject.SixNodeQuadraticGcdNormalCrossingCharts
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnRankOneConormal
public import ProofProject.SixNodeUpperFaceCoefficientRawSourceFaceJets
public import ProofProject.SixNodeUpperFaceCoefficientCubicRankTwoSquare

@[expose] public section


/-!
# The upper fixed-union square on the quadratic-GCD stratum

The factorisation normal has rank one on the proper quadratic-GCD
stratum, so the rank-two four-normal chart is unavailable. The split-root
normal-crossing chart, the three one-face/two-face source jets, and the exact
moving-normal square instead satisfy the hypotheses of the generic
horizontal-normal-crossing fixed-union theorem.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 16000000
set_option maxRecDepth 12000

theorem SixNodeQuadraticGcdSplitRootData.analyticPairSquareMembershipAt_sixNodeUpperFaceCoefficientRawSourceDifference_fixedUnion
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {G A B : Polynomial ℝ}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (hord : SixNodeStrictOrder lam)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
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
    (hG : G.IsMonicOfDegree 2) (hA : A.IsMonicOfDegree 1)
    (hB : B.IsMonicOfDegree 1)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B)
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    AnalyticPairSquareMembershipAt
      (sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot)
      (sixNodeUpperFaceCoefficientFixedLowerGenerator lam base gamma beta pivot)
      (sixNodeUpperFaceCoefficientFixedUpperGenerator lam base gamma beta pivot) 0 := by
  let V := sixNodeSignedEndpointRetainedTangent gamma beta
  let Raw := (V × ℝ) × ℝ
  let source : Raw → ℝ :=
    sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot
  let s : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawPrimaryNormal
      lam base gamma beta pivot
  let z : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawOppositeNormal
      lam base gamma beta pivot

  obtain ⟨lowerData, _upperData⟩ := d.nonempty_primaryStraightenedCharts
    hr₀r₁ hr₀a hr₁a hord.injective hgb hgp hbp horder
      hbaseGamma hbaseBeta hbaseRetained hsum hdet henergy hdetNext
        henergyNext hfixed hG hA hB hPA hQB hcoprime hPzero hQzero
  obtain ⟨lowerChart, hlowerChart⟩ :=
    d.exists_lower_horizontalNormalCrossingChartData_with_chart_eq
      hr₀r₁ hr₀a hr₁a hord.injective hgb hgp hbp horder
        hbaseGamma hbaseBeta hsum hdet henergy hdetNext henergyNext hfixed
          hPzero hQzero lowerData
  have hlowerChartA : AnalyticAt ℝ lowerChart.chart 0 := by
    rw [hlowerChart]
    exact d.lowerPrimaryStraightenedChart_analyticAt
      hr₀r₁ hr₀a hr₁a hord.injective hdet henergy hdetNext
        henergyNext hgb hbaseGamma hbaseBeta
  have hpCoordinate : ∀ᶠ x : Raw in nhds 0,
      (lowerChart.chart x).1.1.1.1 = x.1.2 := by
    have hslots := d.eventually_lower_primaryStraightenedChart_amplitude_slots
      hr₀r₁ hr₀a hr₁a (gamma := gamma) (beta := beta)
        (pivot := pivot) hord.injective hdet
    filter_upwards [hslots] with x hx
    simpa only [hlowerChart] using hx.1

  have hs : AnalyticAt ℝ s 0 := by
    simpa only [s] using
      (analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
        (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
          hgb hbaseGamma hbaseBeta)
  have hz : AnalyticAt ℝ z 0 := by
    simpa only [z] using
      (analyticAt_sixNodeSignedEndpointLowerRawOppositeNormal
        (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
          hgb hbaseGamma hbaseBeta)
  have hnormal0 := sixNodeSignedEndpointRawMovingNormals_origin_eq_zero
    (pivot := pivot) hord.injective hdet henergy hfixed hgb
      hbaseGamma hbaseBeta
  have hs0 : s 0 = 0 := by simpa only [s] using hnormal0.1
  have hz0 : z 0 = 0 := by simpa only [z] using hnormal0.2.1

  have hsourceFirst :
      (fun x ↦ source (analyticPairSquareReflectFirst x))
        =ᶠ[nhds 0] source :=
    Filter.Eventually.of_forall fun x ↦ by
      simpa only [source] using
        sixNodeUpperFaceCoefficientRawSourceDifference_reflectFirst
          lam base gamma beta pivot x
  have hsourceSecond :
      (fun x ↦ source (analyticPairSquareReflectSecond x))
        =ᶠ[nhds 0] source :=
    Filter.Eventually.of_forall fun x ↦ by
      simpa only [source] using
        sixNodeUpperFaceCoefficientRawSourceDifference_reflectSecond
          lam base gamma beta pivot x
  have hsSecond :
      (fun x ↦ s (analyticPairSquareReflectSecond x))
        =ᶠ[nhds 0] s :=
    Filter.Eventually.of_forall fun x ↦ by
      simpa [s, analyticPairSquareReflectSecond] using
        sixNodeSignedEndpointLowerRawPrimaryNormal_neg_opposite
          lam base gamma beta pivot x
  have hzFirst :
      (fun x ↦ z (analyticPairSquareReflectFirst x))
        =ᶠ[nhds 0] z :=
    Filter.Eventually.of_forall fun x ↦ by
      simpa [z, analyticPairSquareReflectFirst,
        sixNodeSignedEndpointLowerRawOppositeNormal,
        sixNodeSignedEndpointLowerRawColonPack] using
          (sixNodeSignedEndpointCurrentMovingNormals_neg_lower
            lam base gamma beta pivot x.1.1 x.1.2 x.2).2

  have hrawPair := sixNode_twoFaceFaceCoefficientRawSourceSquares_actual
    hord hgb hgp hbp horder hbaseGamma hbaseBeta hbaseRetained hsum
      hdet henergy hdetNext henergyNext hfixed
  have hraw : AnalyticPairSquareMembershipAt source s z 0 := by
    have h := hrawPair.1.swap_generators
    have hUpperPrimary :
        (fun x : Raw ↦ sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot (sixNodeUpperFaceCoefficientUpperRawPoint x)) = z := by
      funext x
      rfl
    have hUpperOpposite :
        (fun x : Raw ↦ sixNodeSignedEndpointUpperRawOppositeNormal
          lam base gamma beta pivot (sixNodeUpperFaceCoefficientUpperRawPoint x)) = s := by
      funext x
      rfl
    rw [hUpperOpposite, hUpperPrimary] at h
    simpa only [source] using h
  have hsource : AnalyticAt ℝ source 0 := hraw.1

  have hPY :=
    eventually_sixNodeUpperFaceCoefficientRawSourceDifference_zeroJets_on_pY
      (pivot := pivot) hord.injective hsum hdet henergy hdetNext
        henergyNext hgb hgp hbp hbaseGamma hbaseBeta horder hsource
  have hfacePY : ∀ᶠ v : V in nhds 0, source ((v, 0), 0) = 0 := by
    have hinsert : Tendsto (fun v : V ↦ ((v, (0 : ℝ)), (0 : ℝ)))
        (nhds 0) (nhds (0 : Raw)) := by
      have hc : ContinuousAt
          (fun v : V ↦ ((v, (0 : ℝ)), (0 : ℝ))) 0 := by
        fun_prop
      exact hc.tendsto
    have hpull := hinsert.eventually hPY
    filter_upwards [hpull] with v hv
    exact (hv rfl rfl).1
  have hAY :=
    eventually_sixNodeUpperFaceCoefficientRawSourceDifference_zeroJets_on_physicalAY
      (pivot := pivot) hord.injective hsum hdet henergy hdetNext
        henergyNext hfixed hgb hgp hbp hbaseGamma hbaseBeta
          hbaseRetained horder hsource
  have hfaceSY : ∀ᶠ x in nhds (0 : Raw),
      s x = 0 → x.2 = 0 →
        source x = 0 ∧ fderiv ℝ source x = 0 := by
    filter_upwards [hAY] with x hx
    intro hsx hyx
    apply hx
    · simpa [s, sixNodeUpperFaceCoefficientPhysicalA,
        sixNodeUpperFaceCoefficientLowerRawPoint, hsx]
    · exact hyx
  have hPQ :=
    eventually_sixNodeUpperFaceCoefficientRawSourceDifference_zeroJets_on_pPhysicalQ
      (pivot := pivot) hord.injective hsum hdet henergy hdetNext
        henergyNext hfixed hgb hgp hbp hbaseGamma hbaseBeta
          hbaseRetained horder hsource
  have hfacePZ : ∀ᶠ x in nhds (0 : Raw),
      x.1.2 = 0 → z x = 0 →
        source x = 0 ∧ fderiv ℝ source x = 0 := by
    filter_upwards [hPQ] with x hx
    intro hpx hzx
    apply hx hpx
    have hnum :
        sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot
              (sixNodeUpperFaceCoefficientUpperRawPoint x) = z x := by
      rfl
    rw [sixNodeUpperFaceCoefficientPhysicalQ, hnum, hzx]
    simp

  obtain ⟨lowerVector, upperVector, hlowerVector, hupperVector⟩ :=
    exists_sixNodeBoundaryRetainedNormalEvaluationMap_normalized_vectors_of_quadratic_gcd
      hord.injective hgb hgp hbp hbaseGamma hbaseBeta hbaseRetained hsum
        hdet henergy hdetNext henergyNext hfixed hG hA hB hPA hQB hcoprime
  let vS : Raw := (((lowerVector, (0 : ℝ)), (0 : ℝ)))
  let vZ : Raw := (((upperVector, (0 : ℝ)), (0 : ℝ)))
  have hderivLower := fderiv_sixNodeSignedEndpointRawNormals_apply_retained
    (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
      hfixed hgb hbaseGamma hbaseBeta horder lowerVector
  have hderivUpper := fderiv_sixNodeSignedEndpointRawNormals_apply_retained
    (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
      hfixed hgb hbaseGamma hbaseBeta horder upperVector
  have hs_vS : fderiv ℝ s 0 vS = 1 := by
    dsimp only [s, vS]
    rw [hderivLower.1, hlowerVector]
  have hz_vZ : fderiv ℝ z 0 vZ = 1 := by
    dsimp only [z, vZ]
    rw [hderivUpper.2.1, hupperVector]
  have hs_eY : fderiv ℝ s 0 (((0 : V), 0), 1) = 0 := by
    have h := eventually_fderiv_last_eq_zero_of_eventually_even
      hs.contDiffAt hsSecond
    change fderiv ℝ s ((0 : V × ℝ), 0) ((0 : V × ℝ), 1) = 0
    exact h.self_of_nhds

  let swap : Raw ≃L[ℝ] Raw :=
    (sixNodeQuadraticGcdUpperRawSourceLinearEquiv gamma beta).trans
      (sixNodeQuadraticGcdLowerRawSourceLinearEquiv gamma beta).symm
  let zSwap : Raw → ℝ := fun x ↦ z (swap x)
  have hzSwap : AnalyticAt ℝ zSwap 0 := by
    have hout : AnalyticAt ℝ z (swap (0 : Raw)) := by
      rw [map_zero]
      exact hz
    exact hout.comp (swap.analyticAt 0)
  have hzSwapEven :
      (fun x ↦ zSwap (analyticPairSquareReflectSecond x))
        =ᶠ[nhds 0] zSwap :=
    by
      have hswap : Tendsto swap (nhds (0 : Raw)) (nhds (0 : Raw)) := by
        convert swap.continuousAt.tendsto using 1 <;> simp
      have hpull := hswap.eventually hzFirst
      filter_upwards [hpull] with x hx
      change z (swap (analyticPairSquareReflectSecond x)) = z (swap x)
      have hreflect :
          swap (analyticPairSquareReflectSecond x) =
            analyticPairSquareReflectFirst (swap x) := by
        rfl
      rw [hreflect]
      exact hx
  have hzSwap_eY :
      fderiv ℝ zSwap 0 (((0 : V), 0), 1) = 0 := by
    have h := eventually_fderiv_last_eq_zero_of_eventually_even
      hzSwap.contDiffAt hzSwapEven
    change fderiv ℝ zSwap ((0 : V × ℝ), 0)
      ((0 : V × ℝ), 1) = 0
    exact h.self_of_nhds
  have hz_eP : fderiv ℝ z 0 (((0 : V), 1), 0) = 0 := by
    have hswapDiff : DifferentiableAt ℝ (fun x : Raw ↦ swap x) 0 :=
      swap.differentiableAt
    have hcomp : fderiv ℝ zSwap 0 =
        (fderiv ℝ z 0).comp (swap : Raw →L[ℝ] Raw) := by
      have hc := fderiv_comp (x := (0 : Raw))
        hz.differentiableAt hswapDiff
      change fderiv ℝ zSwap 0 = _
      simpa only [zSwap, Function.comp_def, map_zero,
        ContinuousLinearEquiv.fderiv] using hc
    rw [hcomp, ContinuousLinearMap.comp_apply] at hzSwap_eY
    simpa [swap, sixNodeQuadraticGcdUpperRawSourceLinearEquiv,
      sixNodeQuadraticGcdLowerRawSourceLinearEquiv] using hzSwap_eY

  have hfixedRaw :=
    analyticPairSquareMembershipAt_fixedUnion_of_horizontalNormalCrossing
      hsource hs hz hs0 hz0 hsourceFirst hsourceSecond hsSecond hzFirst
        hfacePY hfaceSY hfacePZ vS vZ hs_vS hs_eY hz_vZ hz_eP
        (by simp [vS]) (by simp [vS]) (by simp [vZ]) (by simp [vZ])
        (by simpa only [source] using hraw) lowerChart hlowerChartA hpCoordinate

  have hphysical := analyticAt_sixNodeUpperFaceCoefficientPhysicalNormals
    (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext hgb
      hbaseGamma hbaseBeta horder
  have hfixedLower : AnalyticAt ℝ
      (sixNodeUpperFaceCoefficientFixedLowerGenerator
        lam base gamma beta pivot) 0 := by
    exact (analyticAt_snd.comp analyticAt_fst).mul hphysical.2
  have hfixedUpper : AnalyticAt ℝ
      (sixNodeUpperFaceCoefficientFixedUpperGenerator
        lam base gamma beta pivot) 0 := by
    exact analyticAt_snd.mul hphysical.1
  let gap : Raw → ℝ := fun x ↦
    sixNodeSignedEndpointUpperRawCurrentGap lam base gamma beta pivot
      (sixNodeUpperFaceCoefficientUpperRawPoint x)
  have hgap : AnalyticAt ℝ gap 0 := by
    have hout := analyticAt_sixNodeSignedEndpointUpperRawCurrentGap
      (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
    have hout0 : AnalyticAt ℝ
        (sixNodeSignedEndpointUpperRawCurrentGap
          lam base gamma beta pivot)
        (sixNodeUpperFaceCoefficientUpperRawPoint (0 : Raw)) := by
      rw [show sixNodeUpperFaceCoefficientUpperRawPoint (0 : Raw) = 0 by rfl]
      exact hout
    exact hout0.comp analyticAt_sixNodeUpperFaceCoefficientUpperRawPoint
  have hgap0 : gap 0 ≠ 0 := by
    change sixNodeSignedEndpointUpperRawCurrentGap
      lam base gamma beta pivot 0 ≠ 0
    rw [sixNodeSignedEndpointUpperRawCurrentGap_origin
      hord.injective hdet henergy hgb hbaseGamma hbaseBeta horder]
    exact sub_ne_zero.mpr horder.ne'
  have hgapNe : ∀ᶠ x : Raw in nhds 0, gap x ≠ 0 :=
    hgap.continuousAt.tendsto.eventually (eventually_ne_nhds hgap0)
  let minusOne : Raw → ℝ := fun _ ↦ -1
  let minusGap : Raw → ℝ := fun x ↦ -gap x
  have hminusOne : AnalyticAt ℝ minusOne 0 := analyticAt_const
  have hminusGap : AnalyticAt ℝ minusGap 0 := hgap.neg
  have hlowerMultiple :
      (fun x : Raw ↦ x.1.2 * s x) =ᶠ[nhds 0]
        fun x ↦ minusOne x *
          sixNodeUpperFaceCoefficientFixedLowerGenerator
            lam base gamma beta pivot x :=
    Filter.Eventually.of_forall fun x ↦ by
      simp [minusOne, s, sixNodeUpperFaceCoefficientFixedLowerGenerator,
        sixNodeUpperFaceCoefficientPhysicalA, sixNodeUpperFaceCoefficientLowerRawPoint]
  have hupperMultiple :
      (fun x : Raw ↦ x.2 * z x) =ᶠ[nhds 0]
        fun x ↦ minusGap x *
          sixNodeUpperFaceCoefficientFixedUpperGenerator
            lam base gamma beta pivot x := by
    filter_upwards [hgapNe] with x hx
    dsimp only [minusGap]
    simp only [sixNodeUpperFaceCoefficientFixedUpperGenerator]
    change x.2 * z x = -gap x *
      (x.2 * (-z x / gap x))
    field_simp [hx]
    <;> ring
  exact hfixedRaw.of_generator_multiples hfixedLower hfixedUpper
    hminusOne hminusGap hlowerMultiple hupperMultiple

end

end ProofProject
