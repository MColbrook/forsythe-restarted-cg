module

public import ProofProject.SixNodeSignedSourceReturnedNormal
public import ProofProject.SixNodeSignedSourceIntrinsicSquareJetAdapter

@[expose] public section


/-!
# Boundary estimates from the intrinsic returned-normal square jet

The actual returned moving normals are already analytic, even in both
signed endpoint amplitudes, and have the correct zero-section first jet.
This module treats the only collision-local algebra needed to obtain
the triangular returned-normal germs: intrinsic square membership, the
support-face ideal membership, and the opposite-normal colon cancellation.

No factor-chart inverse or coprimality hypothesis occurs below.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 4000000

/-- Returned lower moving normal in the lower collision ordering. -/
def sixNodeSignedEndpointLowerRawReturnedNormal
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) :
    ℝ :=
  sixNodeSignedEndpointReturnedLowerMovingNormal
    lam base gamma beta pivot (sixNodeSignedEndpointLowerRawColonPack p)

/-- Reflected returned upper moving normal. -/
def sixNodeSignedEndpointUpperRawReturnedNormal
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) :
    ℝ :=
  sixNodeSignedEndpointReturnedUpperMovingNormal
    lam base gamma beta pivot (sixNodeSignedEndpointUpperRawColonPack p)

/-- Collision-safe boundary estimates for the actual returned lower moving normal.

`hsquare` is precisely the coefficient form of
`F_rho-z_rho ∈ (z_rho,z_sigma)^2`. `hreturnedFace` is membership of
the returned germ in the complete lower-support fixed-component
ideal `(y,z_rho)`. `hcolonCancel` is the colon-ideal identity. -/
theorem
    exists_sixNodeSignedEndpointLowerRawReturnedNormal_colon_of_intrinsicSquareJet
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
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
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    {L d u :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ}
    (hL : AnalyticAt ℝ L 0) (hL0 : L 0 = 1)
    (hsquare : ∃ a cross b :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ,
      AnalyticAt ℝ a 0 ∧ AnalyticAt ℝ cross 0 ∧
        AnalyticAt ℝ b 0 ∧
        ∀ᶠ p in nhds 0,
          sixNodeSignedEndpointLowerRawReturnedNormal
              lam base gamma beta pivot p =
            sixNodeSignedEndpointLowerRawPrimaryNormal
                lam base gamma beta pivot p * L p +
              sixNodeSignedEndpointLowerRawPrimaryNormal
                  lam base gamma beta pivot p ^ 2 * a p +
              sixNodeSignedEndpointLowerRawPrimaryNormal
                  lam base gamma beta pivot p *
                sixNodeSignedEndpointLowerRawOppositeNormal
                    lam base gamma beta pivot p * cross p +
              sixNodeSignedEndpointLowerRawOppositeNormal
                  lam base gamma beta pivot p ^ 2 * b p)
    (hreturnedFace : AnalyticPairIdealMembershipAt
      (sixNodeSignedEndpointLowerRawReturnedNormal
        lam base gamma beta pivot)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ p.2)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) 0)
    (hcolonCancel : AnalyticPairColonCancellationAt
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ p.2)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) 0)
    (hu : ContinuousAt u 0)
    (hrecovery : ∀ᶠ p in nhds 0, p.2 ^ 2 = u p * d p) :
    ∃ R q :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ,
      ContinuousAt R 0 ∧ ContinuousAt q 0 ∧ R 0 = 1 ∧
      ∀ᶠ p in nhds 0,
        sixNodeSignedEndpointLowerRawReturnedNormal
            lam base gamma beta pivot p =
          sixNodeSignedEndpointLowerRawPrimaryNormal
              lam base gamma beta pivot p * R p +
            d p * sixNodeSignedEndpointLowerRawOppositeNormal
                lam base gamma beta pivot p ^ 2 * q p := by
  obtain ⟨a, cross, b, ha, hcross, hb, hsquare⟩ := hsquare
  let F := sixNodeSignedEndpointLowerRawReturnedNormal
    lam base gamma beta pivot
  let z := sixNodeSignedEndpointLowerRawPrimaryNormal
    lam base gamma beta pivot
  let s := sixNodeSignedEndpointLowerRawOppositeNormal
    lam base gamma beta pivot
  let R₀ := fun p ↦ L p + z p * a p + s p * cross p
  have hz : AnalyticAt ℝ z 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
  have hs : AnalyticAt ℝ s 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
  have hR₀ : AnalyticAt ℝ R₀ 0 :=
    (hL.add (hz.mul ha)).add (hs.mul hcross)
  have hjet : ∀ᶠ p in nhds 0,
      F p = z p * R₀ p + s p ^ 2 * b p := by
    filter_upwards [hsquare] with p hp
    rw [show F p = z p * L p + z p ^ 2 * a p +
        z p * s p * cross p + s p ^ 2 * b p by
      simpa only [F, z, s] using hp]
    dsimp only [R₀]
    ring
  have hface : AnalyticPairIdealMembershipAt (s ^ 2 * b)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ p.2) z 0 := by
    rcases hreturnedFace with ⟨coeffAmp, coeffZ,
      hcoeffAmp, hcoeffZ, hFface⟩
    refine ⟨coeffAmp, fun p ↦ coeffZ p - R₀ p,
      hcoeffAmp, hcoeffZ.sub hR₀, ?_⟩
    filter_upwards [hFface, hjet] with p hpFace hpJet
    change s p ^ 2 * b p =
      p.2 * coeffAmp p + z p * (coeffZ p - R₀ p)
    change F p = p.2 * coeffAmp p + z p * coeffZ p at hpFace
    rw [hpFace] at hpJet
    linarith
  have hFEven :
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ F (p.1, -p.2)) =ᶠ[nhds 0] F := by
    filter_upwards [] with p
    exact (sixNodeSignedEndpointReturnedMovingNormals_neg_upper
      lam base gamma beta pivot p.1.1 p.1.2 p.2).1
  have hzEven :
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ z (p.1, -p.2)) =ᶠ[nhds 0] z := by
    filter_upwards [] with p
    exact sixNodeSignedEndpointLowerRawPrimaryNormal_neg_opposite
      lam base gamma beta pivot p
  have hsEven :
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ s (p.1, -p.2)) =ᶠ[nhds 0] s := by
    filter_upwards [] with p
    exact (sixNodeSignedEndpointCurrentMovingNormals_neg_upper
      lam base gamma beta pivot p.1.1 p.1.2 p.2).2
  have hs0 : s 0 = 0 :=
    (sixNodeSignedEndpointRawMovingNormals_origin_eq_zero
      (pivot := pivot) hlam hdet henergy hfixed hgb
        hbaseGamma hbaseBeta).2.1
  obtain ⟨R, q, hR, hq, hRbase, hdecomp⟩ :=
    exists_continuousAt_primary_promotion_of_smooth_face_colon_of_even_jet_with_base
      hR₀.continuousAt hs.continuousAt hu hb hjet hcolonCancel hface
        hFEven hzEven hsEven hs0 hrecovery
  have hR₀base : R₀ 0 = 1 := by
    have hnorm0 := sixNodeSignedEndpointRawMovingNormals_origin_eq_zero
      (pivot := pivot) hlam hdet henergy hfixed hgb hbaseGamma hbaseBeta
    simp [R₀, z, s, hnorm0.1, hnorm0.2.1, hL0]
  exact ⟨R, q, hR, hq, hRbase.trans hR₀base, by
    have hcenter :
        ((0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ),
            (0 : ℝ)) =
          (0 : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) :=
      rfl
    rw [← hcenter]
    simpa only [F, z, s] using hdecomp⟩

/-- Reflected collision-safe boundary estimates for the actual returned upper moving
normal. -/
theorem
    exists_sixNodeSignedEndpointUpperRawReturnedNormal_colon_of_intrinsicSquareJet
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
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
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    {L d u :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ}
    (hL : AnalyticAt ℝ L 0) (hL0 : L 0 = 1)
    (hsquare : ∃ a cross b :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ,
      AnalyticAt ℝ a 0 ∧ AnalyticAt ℝ cross 0 ∧
        AnalyticAt ℝ b 0 ∧
        ∀ᶠ p in nhds 0,
          sixNodeSignedEndpointUpperRawReturnedNormal
              lam base gamma beta pivot p =
            sixNodeSignedEndpointUpperRawPrimaryNormal
                lam base gamma beta pivot p * L p +
              sixNodeSignedEndpointUpperRawPrimaryNormal
                  lam base gamma beta pivot p ^ 2 * a p +
              sixNodeSignedEndpointUpperRawPrimaryNormal
                  lam base gamma beta pivot p *
                sixNodeSignedEndpointUpperRawOppositeNormal
                    lam base gamma beta pivot p * cross p +
              sixNodeSignedEndpointUpperRawOppositeNormal
                  lam base gamma beta pivot p ^ 2 * b p)
    (hreturnedFace : AnalyticPairIdealMembershipAt
      (sixNodeSignedEndpointUpperRawReturnedNormal
        lam base gamma beta pivot)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ p.2)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot) 0)
    (hcolonCancel : AnalyticPairColonCancellationAt
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ p.2)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot) 0)
    (hu : ContinuousAt u 0)
    (hrecovery : ∀ᶠ p in nhds 0, p.2 ^ 2 = u p * d p) :
    ∃ R q :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ,
      ContinuousAt R 0 ∧ ContinuousAt q 0 ∧ R 0 = 1 ∧
      ∀ᶠ p in nhds 0,
        sixNodeSignedEndpointUpperRawReturnedNormal
            lam base gamma beta pivot p =
          sixNodeSignedEndpointUpperRawPrimaryNormal
              lam base gamma beta pivot p * R p +
            d p * sixNodeSignedEndpointUpperRawOppositeNormal
                lam base gamma beta pivot p ^ 2 * q p := by
  obtain ⟨a, cross, b, ha, hcross, hb, hsquare⟩ := hsquare
  let F := sixNodeSignedEndpointUpperRawReturnedNormal
    lam base gamma beta pivot
  let z := sixNodeSignedEndpointUpperRawPrimaryNormal
    lam base gamma beta pivot
  let s := sixNodeSignedEndpointUpperRawOppositeNormal
    lam base gamma beta pivot
  let R₀ := fun p ↦ L p + z p * a p + s p * cross p
  have hz : AnalyticAt ℝ z 0 :=
    analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
  have hs : AnalyticAt ℝ s 0 :=
    analyticAt_sixNodeSignedEndpointUpperRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
  have hR₀ : AnalyticAt ℝ R₀ 0 :=
    (hL.add (hz.mul ha)).add (hs.mul hcross)
  have hjet : ∀ᶠ p in nhds 0,
      F p = z p * R₀ p + s p ^ 2 * b p := by
    filter_upwards [hsquare] with p hp
    rw [show F p = z p * L p + z p ^ 2 * a p +
        z p * s p * cross p + s p ^ 2 * b p by
      simpa only [F, z, s] using hp]
    dsimp only [R₀]
    ring
  have hface : AnalyticPairIdealMembershipAt (s ^ 2 * b)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ p.2) z 0 := by
    rcases hreturnedFace with ⟨coeffAmp, coeffZ,
      hcoeffAmp, hcoeffZ, hFface⟩
    refine ⟨coeffAmp, fun p ↦ coeffZ p - R₀ p,
      hcoeffAmp, hcoeffZ.sub hR₀, ?_⟩
    filter_upwards [hFface, hjet] with p hpFace hpJet
    change s p ^ 2 * b p =
      p.2 * coeffAmp p + z p * (coeffZ p - R₀ p)
    change F p = p.2 * coeffAmp p + z p * coeffZ p at hpFace
    rw [hpFace] at hpJet
    linarith
  have hFEven :
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ F (p.1, -p.2)) =ᶠ[nhds 0] F := by
    filter_upwards [] with p
    exact (sixNodeSignedEndpointReturnedMovingNormals_neg_lower
      lam base gamma beta pivot p.1.1 p.2 p.1.2).2
  have hzEven :
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ z (p.1, -p.2)) =ᶠ[nhds 0] z := by
    filter_upwards [] with p
    exact sixNodeSignedEndpointUpperRawPrimaryNormal_neg_opposite
      lam base gamma beta pivot p
  have hsEven :
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ s (p.1, -p.2)) =ᶠ[nhds 0] s := by
    filter_upwards [] with p
    exact (sixNodeSignedEndpointCurrentMovingNormals_neg_lower
      lam base gamma beta pivot p.1.1 p.2 p.1.2).1
  have hs0 : s 0 = 0 :=
    (sixNodeSignedEndpointRawMovingNormals_origin_eq_zero
      (pivot := pivot) hlam hdet henergy hfixed hgb
        hbaseGamma hbaseBeta).2.2.2
  obtain ⟨R, q, hR, hq, hRbase, hdecomp⟩ :=
    exists_continuousAt_primary_promotion_of_smooth_face_colon_of_even_jet_with_base
      hR₀.continuousAt hs.continuousAt hu hb hjet hcolonCancel hface
        hFEven hzEven hsEven hs0 hrecovery
  have hR₀base : R₀ 0 = 1 := by
    have hnorm0 := sixNodeSignedEndpointRawMovingNormals_origin_eq_zero
      (pivot := pivot) hlam hdet henergy hfixed hgb hbaseGamma hbaseBeta
    simp [R₀, z, s, hnorm0.2.2.1, hnorm0.2.2.2, hL0]
  exact ⟨R, q, hR, hq, hRbase.trans hR₀base, by
    have hcenter :
        ((0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ),
            (0 : ℝ)) =
          (0 : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) :=
      rfl
    rw [← hcenter]
    simpa only [F, z, s] using hdecomp⟩

end

end ProofProject
