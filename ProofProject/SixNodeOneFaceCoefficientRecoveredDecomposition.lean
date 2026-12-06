module

public import ProofProject.SixNodeOneFaceCoefficientFaceJets
public import ProofProject.SixNodeOneFaceCoefficientRawSourceSquare
public import ProofProject.SixNodeOneFaceCoefficientNormalGeometry
public import ProofProject.AnalyticFixedUnionHorizontalNormalCrossingSquare

@[expose] public section


/-!
# The actual decomposition on all non-self-dual positive edges

The retained and deleted normals are unscaled here. Signs and the positive
root-gap normalization can subsequently be absorbed into the analytic
coefficients. The omitted squared amplitude is retained exactly in both
mixed and opposite-normal terms, including at proper common-root collisions.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set

set_option maxHeartbeats 10000000

theorem exists_sixNodeOneFaceCoefficient_recovered_decomposition_of_nonSelfDual
    (upper : Bool) {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {rho sigma : ℝ}
    (hord : SixNodeStrictOrder lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext : (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext : threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
        sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base = (X - C rho) * (X - C sigma))
    (hrho : rho ∈ Icc (lam 1) (lam 2)) (hsigma : sigma ∈ Icc (lam 3) (lam 4))
    (hdeleted : (if upper then sigma else rho) = lam alpha)
    (hself : sixNodeCanonicalCubic lam base ≠
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    let a := sixNodeOneFaceCoefficientRetainedNormal upper lam base alpha pivot
    let q := sixNodeOneFaceCoefficientRetainedNormal (!upper) lam base alpha pivot
    ∃ A M F : SixNodeOneFaceWeightChartSpace alpha → ℝ,
      AnalyticAt ℝ A 0 ∧ AnalyticAt ℝ M 0 ∧ AnalyticAt ℝ F 0 ∧
        ∀ᶠ p in nhds 0,
          sixNodeOneFaceCoefficientDeletedSource upper lam base alpha pivot p =
            a p ^ 2 * A p + p.2 ^ 2 * a p * q p * M p + p.2 ^ 2 * q p ^ 2 * F p := by
  dsimp only
  let a := sixNodeOneFaceCoefficientRetainedNormal upper lam base alpha pivot
  let q := sixNodeOneFaceCoefficientRetainedNormal (!upper) lam base alpha pivot
  let f := sixNodeOneFaceCoefficientDeletedSource upper lam base alpha pivot
  have hrs : rho < sigma := hrho.2.trans_lt (hord.2.2.1.trans_le hsigma.1)
  obtain ⟨hcl, hcu⟩ := analyticAt_sixNodeOneFaceCurrentMovingNormals
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext hK hrs
  obtain ⟨hfl, hfu⟩ := analyticAt_sixNodeOneFaceCoefficientRawSources
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
      hK hrs hfixed
  have han : AnalyticAt ℝ f 0 ∧ AnalyticAt ℝ a 0 ∧ AnalyticAt ℝ q 0 := by
    cases upper
    · exact ⟨hfl, hcu, hcl⟩
    · exact ⟨hfu, hcl, hcu⟩
  obtain ⟨hf, ha, hq⟩ := han
  have hz := sixNodeOneFace_movingNormals_origin_eq_zero
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
      hfixed hK hrs
  have haz : a 0 = 0 ∧ q 0 = 0 := by
    cases upper
    · exact ⟨hz.2.1, hz.1⟩
    · exact ⟨hz.1, hz.2.1⟩
  have haEven : (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ a (p.1, -p.2)) =ᶠ[nhds 0] a := by
    filter_upwards [] with p
    have hn := sixNodeOneFace_movingNormals_neg lam base alpha pivot p.1 p.2
    cases upper
    · exact hn.2.1
    · exact hn.1
  have hfEven : (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ f (p.1, -p.2)) =ᶠ[nhds 0] f :=
    Filter.Eventually.of_forall (sixNodeOneFaceCoefficientDeletedSource_even upper lam base alpha pivot)
  obtain ⟨hw0, heval0, hreturn0, horder0⟩ := sixNodeOneFaceCoefficient_regular_faceData upper
    hord.injective hbaseAlpha hbaseRetained hdet henergy hdetNext henergyNext
      hfixed hK hrs hdeleted
  have hface := eventually_sixNodeOneFaceCoefficientDeletedSource_zeroJets_on_face upper
    hord.injective hap hbaseAlpha hsum hw0 heval0 hreturn0 horder0 hf
  rcases sixNodeOneFaceCoefficient_normalGeometry_of_nonSelfDual hord hap hbaseAlpha hbaseRetained
      hsum hdet henergy hdetNext henergyNext hfixed hK hrho hsigma hself with
    hsub | ⟨hchartLower, hchartUpper⟩
  · obtain ⟨rankTwo⟩ := hsub
    let va := if upper then rankTwo.lowerVector else rankTwo.upperVector
    let vq := if upper then rankTwo.upperVector else rankTwo.lowerVector
    have htable : fderiv ℝ a 0 (va, 0) = 1 ∧ fderiv ℝ a 0 (vq, 0) = 0 ∧
        fderiv ℝ q 0 (va, 0) = 0 ∧ fderiv ℝ q 0 (vq, 0) = 1 := by
      cases upper
      · exact ⟨rankTwo.upper_upper, rankTwo.upper_lower, rankTwo.lower_upper, rankTwo.lower_lower⟩
      · exact ⟨rankTwo.lower_lower, rankTwo.lower_upper, rankTwo.upper_lower, rankTwo.upper_upper⟩
    have hsquares := analyticPairSquare_sixNodeOneFaceCoefficientRawSources_of_pairSubmersion
      hord.injective hdet henergy hdetNext henergyNext hK hrs hfixed
        hap hbaseAlpha hbaseRetained hsum rankTwo
    have hraw : AnalyticPairSquareMembershipAt f a q 0 := by
      cases upper
      · exact hsquares.1.swap_generators
      · exact hsquares.2
    apply exists_analytic_oneFace_recovered_decomposition_of_amplitude_cancel hf ha hq haz.1
      (amplitude_primary_surjective_of_retained_direction htable.1) hface hfEven haEven hraw
    intro B hB hBproduct
    exact hBproduct.cancel_amplitude_square_of_retained_pair hB ha hq haz.1 haz.2
      htable.1 htable.2.1 htable.2.2.1 htable.2.2.2
  · have hselected : ∃ d : HorizontalNormalCrossingChartData (P := ℝ) a q
        (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.2) 0,
        AnalyticAt ℝ d.chart 0 := by
      cases upper
      · exact hchartUpper
      · exact hchartLower
    obtain ⟨d, hd⟩ := hselected
    have hjets := eventually_sixNodeOneFaceCoefficientRawSources_zeroJets
      hord.injective hdet henergy hdetNext henergyNext hK hrs hfixed
        hap hbaseAlpha hbaseRetained hsum
    have hcorner : ∀ᶠ p in nhds (0 : SixNodeOneFaceWeightChartSpace alpha),
        a p = 0 → q p = 0 → f p = 0 ∧ HasFDerivAt f (0 : _ →L[ℝ] ℝ) p := by
      filter_upwards [hjets] with p hp
      cases upper
      · intro hupper hlower
        exact (hp hlower hupper).1
      · intro hlower hupper
        exact (hp hlower hupper).2
    have hraw := analyticPairSquareMembershipAt_of_horizontalNormalCrossingChart
      d hd hf ha hq hcorner
    exact exists_analytic_oneFace_recovered_decomposition_of_horizontalNormalCrossing
      hf ha hq haz.1 d.horizontal_primary_surjective hface hfEven haEven hraw d hd

end

end ProofProject
