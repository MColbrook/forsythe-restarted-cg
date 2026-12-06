module

public import ProofProject.SixNodeSignedSourceRootOuterNormalCrossingPromotion

@[expose] public section


/-!
# Actual root-increment colon from a horizontal normal crossing

The local signed statement is most naturally expressed with the two signed
amplitude squares.  Endpoint recovery is imposed only after sampling an
actual positive fixed-sheet weight; it is not an identity on the ambient raw
chart.  This file therefore proves the exact amplitude-square colon needed by
that later sampling step.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators

set_option maxHeartbeats 12000000

/-- Lower-orientation root-increment colon in an actual horizontal
normal-crossing chart. -/
theorem
    exists_sixNodeSignedEndpointLowerRootIncrement_raw_colon_normalForm_of_normalCrossing
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (d : HorizontalNormalCrossingChartData (P := ℝ)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ p.2) 0)
    (hfirst : ∀ᶠ p in nhds 0,
      (d.chart p).1.1.1.1 = p.1.2)
    (hsecond : ∀ᶠ p in nhds 0,
      (d.chart p).1.1.1.2 = p.2) :
    ∃ A B :
        ((sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) → ℝ,
      ContinuousAt A 0 ∧ ContinuousAt B 0 ∧
      A 0 = sixNodeSignedEndpointLowerRawRecoveredPrimary
        lam base gamma beta pivot 0 ∧
      ∀ᶠ p in nhds 0,
        sixNodeSignedEndpointLowerRootIncrement
            lam base gamma beta pivot
              (sixNodeSignedEndpointLowerRawColonPack p) =
          p.1.2 ^ 2 *
            (sixNodeSignedEndpointLowerRawPrimaryNormal
                lam base gamma beta pivot p * A p +
              p.2 ^ 2 *
                sixNodeSignedEndpointLowerRawOppositeNormal
                    lam base gamma beta pivot p ^ 2 * B p) := by
  let Raw :=
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
  let q : Raw → ℝ :=
    sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
      lam base gamma beta pivot
  let z : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawPrimaryNormal
      lam base gamma beta pivot
  let s : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawOppositeNormal
      lam base gamma beta pivot
  let L : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawRecoveredPrimary
      lam base gamma beta pivot
  obtain ⟨quad, cross, residual, hquad, hcross, hresidual,
      hsquare, hface⟩ :=
    exists_sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient_normalCrossing_decomposition
      (pivot := pivot) hord hgamma hbeta hgb hgp hbp horder
        hbaseGamma hbaseBeta hbaseRetained hdet henergy hdetNext
          henergyNext hsum hfixed d hfirst hsecond
  have hL : ContinuousAt L 0 :=
    (contDiffAt_sixNodeSignedEndpointLowerRawRecoveredPrimary
      (pivot := pivot) hord hgamma hbeta hgb horder hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hfixed).1.continuousAt
  have hz : ContDiffAt ℝ 4 z 0 :=
    (analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
        hgb hbaseGamma hbaseBeta).contDiffAt
  have hs : ContinuousAt s 0 :=
    (analyticAt_sixNodeSignedEndpointLowerRawOppositeNormal
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
        hgb hbaseGamma hbaseBeta).continuousAt
  let qOuter :=
    sixNodeSignedEndpointLowerRootIncrementAnalyticQuotientParameterized
      lam base gamma beta pivot
  have hqOuter : AnalyticAt ℝ qOuter 0 :=
    analyticAt_sixNodeSignedEndpointLowerRootIncrementAnalyticQuotientParameterized
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
        hfixed hgb hbaseGamma hbaseBeta horder
  have houter : ∀ᶠ p in nhds
      (0 : SixNodeSignedEndpointLowerPassive gamma beta × ℝ),
      sixNodeSignedEndpointLowerRootIncrementParameterized
          lam base gamma beta pivot p = p.2 ^ 2 * qOuter p := by
    simpa only [qOuter] using
      eventually_sixNodeSignedEndpointLowerRootIncrement_eq_sq_mul_namedAnalyticQuotient
        (pivot := pivot) hord.injective hgb hgp hbaseGamma hbaseBeta
          hdet henergy hdetNext henergyNext hfixed horder
  have hqEvenRaw :=
    eventually_sixNodeSignedEndpointLowerRawOuterQuotient_neg_opposite
      hqOuter.contDiffAt houter
  have hqEven : (fun p : Raw ↦ q (p.1, -p.2)) =ᶠ[nhds 0] q := by
    simpa only [q, qOuter,
      sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient] using hqEvenRaw
  have hzEven : (fun p : Raw ↦ z (p.1, -p.2)) =ᶠ[nhds 0] z := by
    filter_upwards [] with p
    exact sixNodeSignedEndpointLowerRawPrimaryNormal_neg_opposite
      lam base gamma beta pivot p
  have hsEven : (fun p : Raw ↦ s (p.1, -p.2)) =ᶠ[nhds 0] s := by
    filter_upwards [] with p
    exact (sixNodeSignedEndpointCurrentMovingNormals_neg_upper
      lam base gamma beta pivot p.1.1 p.1.2 p.2).2
  obtain ⟨A, B, hA, hB, hAbase, hpromote⟩ :=
    exists_continuousAt_primary_endpointGap_promotion_of_normalCrossing_decomposition
      d hL hz hs hquad.continuousAt hcross.continuousAt hresidual
        (by simpa only [q, z, s, L] using hsquare)
        (by simpa only [z] using hface) hqEven hzEven hsEven
        (by fun_prop : ContinuousAt (fun _ : Raw ↦ (1 : ℝ)) 0)
        (Filter.Eventually.of_forall (fun p : Raw ↦ by ring) :
          ∀ᶠ p : Raw in nhds 0, p.2 ^ 2 = (1 : ℝ) * p.2 ^ 2)
  have hpackT : Tendsto
      (sixNodeSignedEndpointLowerRawOuterPack
        (gamma := gamma) (beta := beta)) (nhds 0) (nhds 0) := by
    have hc : ContinuousAt
        (sixNodeSignedEndpointLowerRawOuterPack
          (gamma := gamma) (beta := beta)) 0 := by
      change ContinuousAt (fun p : Raw ↦ ((p.1.1, p.2), p.1.2)) 0
      fun_prop
    exact hc.tendsto
  have houter' := hpackT.eventually houter
  refine ⟨A, B, hA, hB, ?_, ?_⟩
  · simpa only [L] using hAbase
  · filter_upwards [hpromote, houter'] with p hp hpOuter
    change sixNodeSignedEndpointLowerRootIncrement
        lam base gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack p) =
      p.1.2 ^ 2 * q p at hpOuter
    rw [hpOuter, hp]

/-- Upper-orientation root-increment colon in an actual horizontal
normal-crossing chart. -/
theorem
    exists_sixNodeSignedEndpointUpperRootIncrement_raw_colon_normalForm_of_normalCrossing
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (d : HorizontalNormalCrossingChartData (P := ℝ)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ p.2) 0)
    (hfirst : ∀ᶠ p in nhds 0,
      (d.chart p).1.1.1.1 = p.1.2)
    (hsecond : ∀ᶠ p in nhds 0,
      (d.chart p).1.1.1.2 = p.2) :
    ∃ A B :
        ((sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) → ℝ,
      ContinuousAt A 0 ∧ ContinuousAt B 0 ∧
      A 0 = sixNodeSignedEndpointUpperRawRecoveredPrimary
        lam base gamma beta pivot 0 ∧
      ∀ᶠ p in nhds 0,
        sixNodeSignedEndpointUpperRootIncrement
            lam base gamma beta pivot
              (sixNodeSignedEndpointUpperRawColonPack p) =
          p.1.2 ^ 2 *
            (sixNodeSignedEndpointUpperRawPrimaryNormal
                lam base gamma beta pivot p * A p +
              p.2 ^ 2 *
                sixNodeSignedEndpointUpperRawOppositeNormal
                    lam base gamma beta pivot p ^ 2 * B p) := by
  let Raw :=
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
  let q : Raw → ℝ :=
    sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
      lam base gamma beta pivot
  let z : Raw → ℝ :=
    sixNodeSignedEndpointUpperRawPrimaryNormal
      lam base gamma beta pivot
  let s : Raw → ℝ :=
    sixNodeSignedEndpointUpperRawOppositeNormal
      lam base gamma beta pivot
  let L : Raw → ℝ :=
    sixNodeSignedEndpointUpperRawRecoveredPrimary
      lam base gamma beta pivot
  obtain ⟨quad, cross, residual, hquad, hcross, hresidual,
      hsquare, hface⟩ :=
    exists_sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient_normalCrossing_decomposition
      (pivot := pivot) hord hgamma hbeta hgb hgp hbp horder
        hbaseGamma hbaseBeta hbaseRetained hdet henergy hdetNext
          henergyNext hsum hfixed d hfirst hsecond
  have hL : ContinuousAt L 0 :=
    (contDiffAt_sixNodeSignedEndpointUpperRawRecoveredPrimary
      (pivot := pivot) hord hgamma hbeta hgb horder hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hfixed).1.continuousAt
  have hz : ContDiffAt ℝ 4 z 0 :=
    (analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
        hgb hbaseGamma hbaseBeta).contDiffAt
  have hs : ContinuousAt s 0 :=
    (analyticAt_sixNodeSignedEndpointUpperRawOppositeNormal
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
        hgb hbaseGamma hbaseBeta).continuousAt
  let qOuter :=
    sixNodeSignedEndpointUpperRootIncrementAnalyticQuotientParameterized
      lam base gamma beta pivot
  have hqOuter : AnalyticAt ℝ qOuter 0 :=
    analyticAt_sixNodeSignedEndpointUpperRootIncrementAnalyticQuotientParameterized
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
        hfixed hgb hbaseGamma hbaseBeta horder
  have houter : ∀ᶠ p in nhds
      (0 : SixNodeSignedEndpointUpperPassive gamma beta × ℝ),
      sixNodeSignedEndpointUpperRootIncrementParameterized
          lam base gamma beta pivot p = p.2 ^ 2 * qOuter p := by
    simpa only [qOuter] using
      eventually_sixNodeSignedEndpointUpperRootIncrement_eq_sq_mul_namedAnalyticQuotient
        (pivot := pivot) hord.injective hgb hbp hbaseGamma hbaseBeta
          hdet henergy hdetNext henergyNext hfixed horder
  have hqEvenRaw :=
    eventually_sixNodeSignedEndpointUpperRawOuterQuotient_neg_opposite
      hqOuter.contDiffAt houter
  have hqEven : (fun p : Raw ↦ q (p.1, -p.2)) =ᶠ[nhds 0] q := by
    simpa only [q, qOuter,
      sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient] using hqEvenRaw
  have hzEven : (fun p : Raw ↦ z (p.1, -p.2)) =ᶠ[nhds 0] z := by
    filter_upwards [] with p
    exact sixNodeSignedEndpointUpperRawPrimaryNormal_neg_opposite
      lam base gamma beta pivot p
  have hsEven : (fun p : Raw ↦ s (p.1, -p.2)) =ᶠ[nhds 0] s := by
    filter_upwards [] with p
    exact (sixNodeSignedEndpointCurrentMovingNormals_neg_lower
      lam base gamma beta pivot p.1.1 p.2 p.1.2).1
  obtain ⟨A, B, hA, hB, hAbase, hpromote⟩ :=
    exists_continuousAt_primary_endpointGap_promotion_of_normalCrossing_decomposition
      d hL hz hs hquad.continuousAt hcross.continuousAt hresidual
        (by simpa only [q, z, s, L] using hsquare)
        (by simpa only [z] using hface) hqEven hzEven hsEven
        (by fun_prop : ContinuousAt (fun _ : Raw ↦ (1 : ℝ)) 0)
        (Filter.Eventually.of_forall (fun p : Raw ↦ by ring) :
          ∀ᶠ p : Raw in nhds 0, p.2 ^ 2 = (1 : ℝ) * p.2 ^ 2)
  have hpackT : Tendsto
      (sixNodeSignedEndpointUpperRawOuterPack
        (gamma := gamma) (beta := beta)) (nhds 0) (nhds 0) := by
    have hc : ContinuousAt
        (sixNodeSignedEndpointUpperRawOuterPack
          (gamma := gamma) (beta := beta)) 0 := by
      change ContinuousAt (fun p : Raw ↦ ((p.1.1, p.2), p.1.2)) 0
      fun_prop
    exact hc.tendsto
  have houter' := hpackT.eventually houter
  refine ⟨A, B, hA, hB, ?_, ?_⟩
  · simpa only [L] using hAbase
  · filter_upwards [hpromote, houter'] with p hp hpOuter
    change sixNodeSignedEndpointUpperRootIncrement
        lam base gamma beta pivot
          (sixNodeSignedEndpointUpperRawColonPack p) =
      p.1.2 ^ 2 * q p at hpOuter
    rw [hpOuter, hp]

end

end ProofProject
