module

public import ProofProject.SixNodeSignedSourceRootOuterNormalCrossingFace

@[expose] public section


/-!
# The actual root outer quotient in a normal-crossing chart

The recovered primary coefficient removes the first-order primary jet of
the normal-crossing factorization/29 outer quotient. The remaining smooth germ has zero
first jet on the complete normal crossing and vanishes on the horizontal
primary face. Normal-crossing square division therefore gives a finite
regularity decomposition whose opposite-square coefficient retains the
horizontal-face vanishing needed for the signed-square promotion.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators

set_option maxHeartbeats 8000000

/-- Lower-orientation actual normal-crossing factorization/29 normal-crossing decomposition. -/
theorem
    exists_sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient_normalCrossing_decomposition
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
    ∃ quad cross residual :
        ((sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) → ℝ,
      ContDiffAt ℝ 4 quad 0 ∧
      ContDiffAt ℝ 4 cross 0 ∧
      ContDiffAt ℝ 4 residual 0 ∧
      (∀ᶠ p in nhds 0,
        sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
              lam base gamma beta pivot p =
          sixNodeSignedEndpointLowerRawPrimaryNormal
                lam base gamma beta pivot p *
              sixNodeSignedEndpointLowerRawRecoveredPrimary
                lam base gamma beta pivot p +
          sixNodeSignedEndpointLowerRawPrimaryNormal
                lam base gamma beta pivot p ^ 2 * quad p +
          sixNodeSignedEndpointLowerRawPrimaryNormal
                lam base gamma beta pivot p *
              sixNodeSignedEndpointLowerRawOppositeNormal
                lam base gamma beta pivot p * cross p +
          sixNodeSignedEndpointLowerRawOppositeNormal
                lam base gamma beta pivot p ^ 2 * residual p) ∧
      ∀ᶠ p in nhds 0, p.2 = 0 →
        sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot p = 0 → residual p = 0 := by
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
  let principal : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawRecoveredPrimary
      lam base gamma beta pivot
  let remainder : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawRegularizedRemainder
      lam base gamma beta pivot
  have hq : ContDiffAt ℝ 0 q 0 :=
    (analyticAt_sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
        hfixed hgb hbaseGamma hbaseBeta horder).contDiffAt
  have hfaceProduct :=
    eventually_sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient_amplitude_sq_mul_eq_zero_on_primary_face
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
        hfixed hgb hgp hbp hbaseGamma hbaseBeta hsum horder
  have hqFace : ∀ᶠ p : Raw in nhds 0,
      p.2 = 0 → z p = 0 → q p = 0 := by
    exact d.eventually_eq_zero_on_horizontal_primary_face_of_face_product
      (amplitude := fun p :
        sixNodeSignedEndpointRetainedTangent gamma beta × ℝ ↦ p.2)
      hq hfirst hfaceProduct
  have hremainderFace : ∀ᶠ p : Raw in nhds 0,
      p.2 = 0 → z p = 0 → remainder p = 0 := by
    filter_upwards [hqFace] with p hp
    intro hh hz
    have hqzero := hp hh hz
    change q p - z p * principal p = 0
    rw [hqzero, hz]
    ring
  have hcorner : ∀ᶠ p : Raw in nhds 0,
      z p = 0 → s p = 0 →
        remainder p = 0 ∧ fderiv ℝ remainder p = 0 := by
    exact
      eventually_sixNodeSignedEndpointLowerRawRegularizedRemainder_corner_jet_of_normalCrossingChart
        (pivot := pivot) hord hgamma hbeta hgb hgp hbp horder
          hbaseGamma hbaseBeta hbaseRetained hdet henergy hdetNext
            henergyNext hsum hfixed (fun p : Raw ↦ p.2) d hfirst hsecond
  have hremainder : ContDiffAt ℝ 8 remainder 0 :=
    (contDiffAt_sixNodeSignedEndpointLowerRawRegularizedRemainder
      (pivot := pivot) hord hgamma hbeta hgb horder hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hdetNext henergyNext hfixed).of_le
          (by norm_num)
  obtain ⟨quad, cross, residual, hquad, hcross, hresidual,
      hdecomp, hresidualFace⟩ :=
    d.exists_pair_sq_decomposition_and_face hremainder hcorner hremainderFace
  refine ⟨quad, cross, residual, hquad, hcross, hresidual, ?_,
    hresidualFace⟩
  filter_upwards [hdecomp] with p hp
  change q p = z p * principal p + z p ^ 2 * quad p +
    z p * s p * cross p + s p ^ 2 * residual p
  change q p - z p * principal p =
    z p ^ 2 * quad p + z p * s p * cross p + s p ^ 2 * residual p at hp
  linarith

/-- Upper-orientation actual normal-crossing factorization/29 normal-crossing decomposition. -/
theorem
    exists_sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient_normalCrossing_decomposition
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
    ∃ quad cross residual :
        ((sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) → ℝ,
      ContDiffAt ℝ 4 quad 0 ∧
      ContDiffAt ℝ 4 cross 0 ∧
      ContDiffAt ℝ 4 residual 0 ∧
      (∀ᶠ p in nhds 0,
        sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
              lam base gamma beta pivot p =
          sixNodeSignedEndpointUpperRawPrimaryNormal
                lam base gamma beta pivot p *
              sixNodeSignedEndpointUpperRawRecoveredPrimary
                lam base gamma beta pivot p +
          sixNodeSignedEndpointUpperRawPrimaryNormal
                lam base gamma beta pivot p ^ 2 * quad p +
          sixNodeSignedEndpointUpperRawPrimaryNormal
                lam base gamma beta pivot p *
              sixNodeSignedEndpointUpperRawOppositeNormal
                lam base gamma beta pivot p * cross p +
          sixNodeSignedEndpointUpperRawOppositeNormal
                lam base gamma beta pivot p ^ 2 * residual p) ∧
      ∀ᶠ p in nhds 0, p.2 = 0 →
        sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot p = 0 → residual p = 0 := by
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
  let principal : Raw → ℝ :=
    sixNodeSignedEndpointUpperRawRecoveredPrimary
      lam base gamma beta pivot
  let remainder : Raw → ℝ :=
    sixNodeSignedEndpointUpperRawRegularizedRemainder
      lam base gamma beta pivot
  have hq : ContDiffAt ℝ 0 q 0 :=
    (analyticAt_sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
        hfixed hgb hbaseGamma hbaseBeta horder).contDiffAt
  have hfaceProduct :=
    eventually_sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient_amplitude_sq_mul_eq_zero_on_primary_face
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
        hfixed hgb hgp hbp hbaseGamma hbaseBeta hsum horder
  have hqFace : ∀ᶠ p : Raw in nhds 0,
      p.2 = 0 → z p = 0 → q p = 0 := by
    exact d.eventually_eq_zero_on_horizontal_primary_face_of_face_product
      (amplitude := fun p :
        sixNodeSignedEndpointRetainedTangent gamma beta × ℝ ↦ p.2)
      hq hfirst hfaceProduct
  have hremainderFace : ∀ᶠ p : Raw in nhds 0,
      p.2 = 0 → z p = 0 → remainder p = 0 := by
    filter_upwards [hqFace] with p hp
    intro hh hz
    have hqzero := hp hh hz
    change q p - z p * principal p = 0
    rw [hqzero, hz]
    ring
  have hcorner : ∀ᶠ p : Raw in nhds 0,
      z p = 0 → s p = 0 →
        remainder p = 0 ∧ fderiv ℝ remainder p = 0 := by
    exact
      eventually_sixNodeSignedEndpointUpperRawRegularizedRemainder_corner_jet_of_normalCrossingChart
        (pivot := pivot) hord hgamma hbeta hgb hgp hbp horder
          hbaseGamma hbaseBeta hbaseRetained hdet henergy hdetNext
            henergyNext hsum hfixed (fun p : Raw ↦ p.2) d hfirst hsecond
  have hremainder : ContDiffAt ℝ 8 remainder 0 :=
    (contDiffAt_sixNodeSignedEndpointUpperRawRegularizedRemainder
      (pivot := pivot) hord hgamma hbeta hgb horder hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hdetNext henergyNext hfixed).of_le
          (by norm_num)
  obtain ⟨quad, cross, residual, hquad, hcross, hresidual,
      hdecomp, hresidualFace⟩ :=
    d.exists_pair_sq_decomposition_and_face hremainder hcorner hremainderFace
  refine ⟨quad, cross, residual, hquad, hcross, hresidual, ?_,
    hresidualFace⟩
  filter_upwards [hdecomp] with p hp
  change q p = z p * principal p + z p ^ 2 * quad p +
    z p * s p * cross p + s p ^ 2 * residual p
  change q p - z p * principal p =
    z p ^ 2 * quad p + z p * s p * cross p + s p ^ 2 * residual p at hp
  linarith

end

end ProofProject
