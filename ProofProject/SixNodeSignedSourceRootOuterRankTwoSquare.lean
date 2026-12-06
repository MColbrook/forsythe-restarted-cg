module

public import ProofProject.SixNodeSignedSourceRootOuterRankTwoActual

@[expose] public section


/-!
# Smooth intrinsic square on the rank-two root-outer stratum

The collision-safe corner jet from the rank-two continuation is fed into
smooth pair-submersion square division. This produces exactly the C⁴
coefficient package consumed by the direct colon adapter.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 8000000

variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Generic conversion of a corner first jet for `q - z L` into the
intrinsic pair-square expansion of `q`. -/
theorem exists_contDiffAt_intrinsicSquare_of_pair_submersion_corner_jet
    {q z s L : E → ℝ} {x₀ vS vZ : E}
    (hq : ContDiffAt ℝ 6 q x₀)
    (hz : ContDiffAt ℝ 6 z x₀)
    (hs : ContDiffAt ℝ 6 s x₀)
    (hL : ContDiffAt ℝ 6 L x₀)
    (hz₀ : z x₀ = 0) (hs₀ : s x₀ = 0)
    (hSS : fderiv ℝ s x₀ vS = 1)
    (hSZ : fderiv ℝ s x₀ vZ = 0)
    (hZS : fderiv ℝ z x₀ vS = 0)
    (hZZ : fderiv ℝ z x₀ vZ = 1)
    (hcorner : ∀ᶠ x in nhds x₀, z x = 0 → s x = 0 →
      q x - z x * L x = 0 ∧
        fderiv ℝ (fun y ↦ q y - z y * L y) x = 0) :
    ∃ a cross b : E → ℝ,
      ContDiffAt ℝ 4 a x₀ ∧ ContDiffAt ℝ 4 cross x₀ ∧
      ContDiffAt ℝ 4 b x₀ ∧
      ∀ᶠ x in nhds x₀,
        q x = z x * L x + z x ^ 2 * a x +
          z x * s x * cross x + s x ^ 2 * b x := by
  let f : E → ℝ := fun x ↦ q x - z x * L x
  have hf : ContDiffAt ℝ 6 f x₀ := hq.sub (hz.mul hL)
  have hcorner' : ∀ᶠ x in nhds x₀, s x = 0 → z x = 0 →
      f x = 0 ∧ fderiv ℝ f x = 0 := by
    filter_upwards [hcorner] with x hx
    intro hsx hzx
    exact hx hzx hsx
  obtain ⟨a, cross, b, ha, hcross, hb, hsq⟩ :=
    exists_contDiffAt_pair_sq_decomposition_of_pair_submersion
      (n := 4) hs hz hs₀ hz₀ hSS hSZ hZS hZZ hf hcorner'
  refine ⟨a, cross, b, ha, hcross, hb, ?_⟩
  filter_upwards [hsq] with x hx
  change q x - z x * L x =
      z x ^ 2 * a x + z x * s x * cross x + s x ^ 2 * b x at hx
  linarith

/-- Lower actual root-outer intrinsic square on every rank-two stratum. -/
theorem
    exists_sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient_intrinsicSquare_of_rankTwo
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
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
    (rankTwo : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairRegularSquareData
      lam base gamma beta pivot) :
    ∃ a cross b :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ,
      ContDiffAt ℝ 4 a 0 ∧ ContDiffAt ℝ 4 cross 0 ∧
      ContDiffAt ℝ 4 b 0 ∧
      ∀ᶠ p in nhds 0,
        sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
              lam base gamma beta pivot p =
          sixNodeSignedEndpointLowerRawPrimaryNormal
                lam base gamma beta pivot p *
              sixNodeSignedEndpointLowerRawRecoveredPrimary
                lam base gamma beta pivot p +
            sixNodeSignedEndpointLowerRawPrimaryNormal
                lam base gamma beta pivot p ^ 2 * a p +
            sixNodeSignedEndpointLowerRawPrimaryNormal
                lam base gamma beta pivot p *
              sixNodeSignedEndpointLowerRawOppositeNormal
                lam base gamma beta pivot p * cross p +
            sixNodeSignedEndpointLowerRawOppositeNormal
                lam base gamma beta pivot p ^ 2 * b p := by
  let Raw :=
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
  let q : Raw → ℝ := sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
    lam base gamma beta pivot
  let z : Raw → ℝ := sixNodeSignedEndpointLowerRawPrimaryNormal
    lam base gamma beta pivot
  let s : Raw → ℝ := sixNodeSignedEndpointLowerRawOppositeNormal
    lam base gamma beta pivot
  let L : Raw → ℝ := sixNodeSignedEndpointLowerRawRecoveredPrimary
    lam base gamma beta pivot
  let vS : Raw := (rankTwo.lowerSVector, 0)
  let vZ : Raw := (rankTwo.lowerZVector, 0)
  have hq : ContDiffAt ℝ 6 q 0 :=
    (analyticAt_sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
        hfixed hgb hbaseGamma hbaseBeta horder).contDiffAt
  have hz : ContDiffAt ℝ 6 z 0 :=
    (analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).contDiffAt
  have hs : ContDiffAt ℝ 6 s 0 :=
    (analyticAt_sixNodeSignedEndpointLowerRawOppositeNormal
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).contDiffAt
  have hL : ContDiffAt ℝ 6 L 0 :=
    (contDiffAt_sixNodeSignedEndpointLowerRawRecoveredPrimary
      (pivot := pivot) hord hgamma hbeta hgb horder hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hfixed).1.of_le (by norm_num)
  have hzero := sixNodeSignedEndpointRawMovingNormals_origin_eq_zero
    (pivot := pivot) hord.injective hdet henergy hfixed hgb
      hbaseGamma hbaseBeta
  have hcornerRaw :=
    eventually_sixNodeSignedEndpointLowerRawRegularizedRemainder_corner_jet_of_rankTwo
      (pivot := pivot) hord hgamma hbeta hgb hgp hbp horder hbaseGamma
        hbaseBeta hbaseRetained hdet henergy hdetNext henergyNext hsum
        hfixed rankTwo
  have hcorner : ∀ᶠ p : Raw in nhds 0, z p = 0 → s p = 0 →
      q p - z p * L p = 0 ∧
        fderiv ℝ (fun x ↦ q x - z x * L x) p = 0 := by
    filter_upwards [hcornerRaw] with p hp
    intro hzp hsp
    obtain ⟨hv, hd⟩ := hp hzp hsp
    refine ⟨hv, ?_⟩
    change fderiv ℝ
      (sixNodeSignedEndpointLowerRawRegularizedRemainder
        lam base gamma beta pivot) p = 0
    exact hd
  exact exists_contDiffAt_intrinsicSquare_of_pair_submersion_corner_jet
    hq hz hs hL hzero.1 hzero.2.1
      (by simpa only [s, vS] using rankTwo.lower_SS)
      (by simpa only [s, vZ] using rankTwo.lower_SZ)
      (by simpa only [z, vS] using rankTwo.lower_ZS)
      (by simpa only [z, vZ] using rankTwo.lower_ZZ)
      hcorner

/-- Reflected upper actual root-outer intrinsic square on every rank-two
stratum. -/
theorem
    exists_sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient_intrinsicSquare_of_rankTwo
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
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
    (rankTwo : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairRegularSquareData
      lam base gamma beta pivot) :
    ∃ a cross b :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ,
      ContDiffAt ℝ 4 a 0 ∧ ContDiffAt ℝ 4 cross 0 ∧
      ContDiffAt ℝ 4 b 0 ∧
      ∀ᶠ p in nhds 0,
        sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
              lam base gamma beta pivot p =
          sixNodeSignedEndpointUpperRawPrimaryNormal
                lam base gamma beta pivot p *
              sixNodeSignedEndpointUpperRawRecoveredPrimary
                lam base gamma beta pivot p +
            sixNodeSignedEndpointUpperRawPrimaryNormal
                lam base gamma beta pivot p ^ 2 * a p +
            sixNodeSignedEndpointUpperRawPrimaryNormal
                lam base gamma beta pivot p *
              sixNodeSignedEndpointUpperRawOppositeNormal
                lam base gamma beta pivot p * cross p +
            sixNodeSignedEndpointUpperRawOppositeNormal
                lam base gamma beta pivot p ^ 2 * b p := by
  let Raw :=
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
  let q : Raw → ℝ := sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
    lam base gamma beta pivot
  let z : Raw → ℝ := sixNodeSignedEndpointUpperRawPrimaryNormal
    lam base gamma beta pivot
  let s : Raw → ℝ := sixNodeSignedEndpointUpperRawOppositeNormal
    lam base gamma beta pivot
  let L : Raw → ℝ := sixNodeSignedEndpointUpperRawRecoveredPrimary
    lam base gamma beta pivot
  let vS : Raw := (rankTwo.upperSVector, 0)
  let vZ : Raw := (rankTwo.upperZVector, 0)
  have hq : ContDiffAt ℝ 6 q 0 :=
    (analyticAt_sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
        hfixed hgb hbaseGamma hbaseBeta horder).contDiffAt
  have hz : ContDiffAt ℝ 6 z 0 :=
    (analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).contDiffAt
  have hs : ContDiffAt ℝ 6 s 0 :=
    (analyticAt_sixNodeSignedEndpointUpperRawOppositeNormal
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).contDiffAt
  have hL : ContDiffAt ℝ 6 L 0 :=
    (contDiffAt_sixNodeSignedEndpointUpperRawRecoveredPrimary
      (pivot := pivot) hord hgamma hbeta hgb horder hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hfixed).1.of_le (by norm_num)
  have hzero := sixNodeSignedEndpointRawMovingNormals_origin_eq_zero
    (pivot := pivot) hord.injective hdet henergy hfixed hgb
      hbaseGamma hbaseBeta
  have hcornerRaw :=
    eventually_sixNodeSignedEndpointUpperRawRegularizedRemainder_corner_jet_of_rankTwo
      (pivot := pivot) hord hgamma hbeta hgb hgp hbp horder hbaseGamma
        hbaseBeta hbaseRetained hdet henergy hdetNext henergyNext hsum
        hfixed rankTwo
  have hcorner : ∀ᶠ p : Raw in nhds 0, z p = 0 → s p = 0 →
      q p - z p * L p = 0 ∧
        fderiv ℝ (fun x ↦ q x - z x * L x) p = 0 := by
    filter_upwards [hcornerRaw] with p hp
    intro hzp hsp
    obtain ⟨hv, hd⟩ := hp hzp hsp
    refine ⟨hv, ?_⟩
    change fderiv ℝ
      (sixNodeSignedEndpointUpperRawRegularizedRemainder
        lam base gamma beta pivot) p = 0
    exact hd
  exact exists_contDiffAt_intrinsicSquare_of_pair_submersion_corner_jet
    hq hz hs hL hzero.2.2.1 hzero.2.2.2
      (by simpa only [s, vS] using rankTwo.upper_SS)
      (by simpa only [s, vZ] using rankTwo.upper_SZ)
      (by simpa only [z, vS] using rankTwo.upper_ZS)
      (by simpa only [z, vZ] using rankTwo.upper_ZZ)
      hcorner

end

end ProofProject
