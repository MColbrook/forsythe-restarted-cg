module

public import ProofProject.PairSubmersionPuncturedJet
public import ProofProject.SixNodeSignedSourceRootOuterRankTwoDirectColon
public import ProofProject.SixNodeSignedSourceRootOuterFaceVanishing
public import ProofProject.SixNodeSignedSourceRootOuterRegularizedJet

@[expose] public section


/-!
# Actual root-outer colon on the rank-two collision stratum

The two raw moving normals are even in each signed endpoint amplitude. We
therefore shear the normalized rank-two transverse vectors to have zero
signed-amplitude coordinates without changing their normal derivatives.
The punctured intrinsic root-outer jet then extends across both amplitude
axes, smooth pair-square division applies, and the existing direct-colon
adapter produces the actual normal forms.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 8000000

private theorem lower_raw_normals_primaryAmplitude_fderiv_eq_zero
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    let eA :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
      ((0, 1), 0)
    fderiv ℝ
        (sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot) 0 eA = 0 ∧
      fderiv ℝ
        (sixNodeSignedEndpointLowerRawOppositeNormal
          lam base gamma beta pivot) 0 eA = 0 := by
  dsimp only
  let Face := sixNodeSignedEndpointRetainedTangent gamma beta × ℝ
  let Raw := Face × ℝ
  let eA : Raw := ((0, 1), 0)
  have hline : HasDerivAt
      (fun x : ℝ ↦ (((0, x), 0) : Raw)) eA 0 := by
    exact
      ((hasDerivAt_const (x := (0 : ℝ))
          (c := (0 : sixNodeSignedEndpointRetainedTangent gamma beta))).prodMk
        (hasDerivAt_id (x := (0 : ℝ)))).prodMk
          (hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ)))
  let z : Raw → ℝ := sixNodeSignedEndpointLowerRawPrimaryNormal
    lam base gamma beta pivot
  let s : Raw → ℝ := sixNodeSignedEndpointLowerRawOppositeNormal
    lam base gamma beta pivot
  have hz : DifferentiableAt ℝ z 0 :=
    (analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).differentiableAt
  have hs : DifferentiableAt ℝ s 0 :=
    (analyticAt_sixNodeSignedEndpointLowerRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).differentiableAt
  have hzCurve : HasDerivAt (fun x : ℝ ↦ z (((0, x), 0) : Raw))
      (fderiv ℝ z 0 eA) 0 := by
    change HasDerivAt
      (z ∘ fun x : ℝ ↦ (((0, x), 0) : Raw))
      (fderiv ℝ z 0 eA) 0
    exact HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hz.hasFDerivAt hline
  have hsCurve : HasDerivAt (fun x : ℝ ↦ s (((0, x), 0) : Raw))
      (fderiv ℝ s 0 eA) 0 := by
    change HasDerivAt
      (s ∘ fun x : ℝ ↦ (((0, x), 0) : Raw))
      (fderiv ℝ s 0 eA) 0
    exact HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hs.hasFDerivAt hline
  have hzEven : ∀ x : ℝ,
      z (((0, -x), 0) : Raw) = z (((0, x), 0) : Raw) := by
    intro x
    simpa only [z, Face, Raw,
      sixNodeSignedEndpointLowerRawPrimaryNormal,
      sixNodeSignedEndpointLowerRawColonPack] using
        (sixNodeSignedEndpointCurrentMovingNormals_neg_lower
          lam base gamma beta pivot 0 x 0).1
  have hsEven : ∀ x : ℝ,
      s (((0, -x), 0) : Raw) = s (((0, x), 0) : Raw) := by
    intro x
    simpa only [s, Face, Raw,
      sixNodeSignedEndpointLowerRawOppositeNormal,
      sixNodeSignedEndpointLowerRawColonPack] using
        (sixNodeSignedEndpointCurrentMovingNormals_neg_lower
          lam base gamma beta pivot 0 x 0).2
  exact ⟨
    ProofProject.HasDerivAt.eq_zero_of_eventually_even_at_zero
      hzCurve (Filter.Eventually.of_forall hzEven),
    ProofProject.HasDerivAt.eq_zero_of_eventually_even_at_zero
      hsCurve (Filter.Eventually.of_forall hsEven)⟩

private theorem upper_raw_normals_primaryAmplitude_fderiv_eq_zero
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    let eA :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
      ((0, 1), 0)
    fderiv ℝ
        (sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot) 0 eA = 0 ∧
      fderiv ℝ
        (sixNodeSignedEndpointUpperRawOppositeNormal
          lam base gamma beta pivot) 0 eA = 0 := by
  dsimp only
  let Face := sixNodeSignedEndpointRetainedTangent gamma beta × ℝ
  let Raw := Face × ℝ
  let eA : Raw := ((0, 1), 0)
  have hline : HasDerivAt
      (fun x : ℝ ↦ (((0, x), 0) : Raw)) eA 0 := by
    exact
      ((hasDerivAt_const (x := (0 : ℝ))
          (c := (0 : sixNodeSignedEndpointRetainedTangent gamma beta))).prodMk
        (hasDerivAt_id (x := (0 : ℝ)))).prodMk
          (hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ)))
  let z : Raw → ℝ := sixNodeSignedEndpointUpperRawPrimaryNormal
    lam base gamma beta pivot
  let s : Raw → ℝ := sixNodeSignedEndpointUpperRawOppositeNormal
    lam base gamma beta pivot
  have hz : DifferentiableAt ℝ z 0 :=
    (analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).differentiableAt
  have hs : DifferentiableAt ℝ s 0 :=
    (analyticAt_sixNodeSignedEndpointUpperRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).differentiableAt
  have hzCurve : HasDerivAt (fun x : ℝ ↦ z (((0, x), 0) : Raw))
      (fderiv ℝ z 0 eA) 0 := by
    change HasDerivAt
      (z ∘ fun x : ℝ ↦ (((0, x), 0) : Raw))
      (fderiv ℝ z 0 eA) 0
    exact HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hz.hasFDerivAt hline
  have hsCurve : HasDerivAt (fun x : ℝ ↦ s (((0, x), 0) : Raw))
      (fderiv ℝ s 0 eA) 0 := by
    change HasDerivAt
      (s ∘ fun x : ℝ ↦ (((0, x), 0) : Raw))
      (fderiv ℝ s 0 eA) 0
    exact HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hs.hasFDerivAt hline
  have hzEven : ∀ x : ℝ,
      z (((0, -x), 0) : Raw) = z (((0, x), 0) : Raw) := by
    intro x
    simpa only [z, Face, Raw,
      sixNodeSignedEndpointUpperRawPrimaryNormal,
      sixNodeSignedEndpointUpperRawColonPack] using
        (sixNodeSignedEndpointCurrentMovingNormals_neg_upper
          lam base gamma beta pivot 0 0 x).2
  have hsEven : ∀ x : ℝ,
      s (((0, -x), 0) : Raw) = s (((0, x), 0) : Raw) := by
    intro x
    simpa only [s, Face, Raw,
      sixNodeSignedEndpointUpperRawOppositeNormal,
      sixNodeSignedEndpointUpperRawColonPack] using
        (sixNodeSignedEndpointCurrentMovingNormals_neg_upper
          lam base gamma beta pivot 0 0 x).1
  exact ⟨
    ProofProject.HasDerivAt.eq_zero_of_eventually_even_at_zero
      hzCurve (Filter.Eventually.of_forall hzEven),
    ProofProject.HasDerivAt.eq_zero_of_eventually_even_at_zero
      hsCurve (Filter.Eventually.of_forall hsEven)⟩

/-- On a rank-two stratum, the lower punctured root-outer jet extends over
both signed-amplitude axes. -/
theorem
    eventually_sixNodeSignedEndpointLowerRawRegularizedRemainder_corner_jet_of_rankTwo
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
    let f := sixNodeSignedEndpointLowerRawRegularizedRemainder
      lam base gamma beta pivot
    let z := sixNodeSignedEndpointLowerRawPrimaryNormal
      lam base gamma beta pivot
    let s := sixNodeSignedEndpointLowerRawOppositeNormal
      lam base gamma beta pivot
    ∀ᶠ p in nhds 0, z p = 0 → s p = 0 →
      f p = 0 ∧ fderiv ℝ f p = 0 := by
  dsimp only
  let Face := sixNodeSignedEndpointRetainedTangent gamma beta × ℝ
  let Raw := Face × ℝ
  let z : Raw → ℝ := sixNodeSignedEndpointLowerRawPrimaryNormal
    lam base gamma beta pivot
  let s : Raw → ℝ := sixNodeSignedEndpointLowerRawOppositeNormal
    lam base gamma beta pivot
  let f : Raw → ℝ := sixNodeSignedEndpointLowerRawRegularizedRemainder
    lam base gamma beta pivot
  let ampA : Raw →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ
      (sixNodeSignedEndpointRetainedTangent gamma beta) ℝ).comp
        (ContinuousLinearMap.fst ℝ Face ℝ)
  let ampB : Raw →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ Face ℝ
  let eA : Raw := ((0, 1), 0)
  let eB : Raw := ((0, 0), 1)
  let baseS : Raw := (rankTwo.lowerSVector, 0)
  let baseZ : Raw := (rankTwo.lowerZVector, 0)
  let vS : Raw := baseS - rankTwo.lowerSVector.2 • eA
  let vZ : Raw := baseZ - rankTwo.lowerZVector.2 • eA
  have hampDeriv := lower_raw_normals_primaryAmplitude_fderiv_eq_zero
    (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext hgb
      hbaseGamma hbaseBeta
  have hzAmp : fderiv ℝ z 0 eA = 0 := by
    simpa only [z, eA] using hampDeriv.1
  have hsAmp : fderiv ℝ s 0 eA = 0 := by
    simpa only [s, eA] using hampDeriv.2
  have hSS : fderiv ℝ s 0 vS = 1 := by
    dsimp only [vS, baseS]
    rw [map_sub, map_smul]
    simp only [s, rankTwo.lower_SS, hsAmp, smul_eq_mul, mul_zero,
      sub_zero]
  have hSZ : fderiv ℝ s 0 vZ = 0 := by
    dsimp only [vZ, baseZ]
    rw [map_sub, map_smul]
    simp only [s, rankTwo.lower_SZ, hsAmp, smul_eq_mul, mul_zero,
      sub_zero]
  have hZS : fderiv ℝ z 0 vS = 0 := by
    dsimp only [vS, baseS]
    rw [map_sub, map_smul]
    simp only [z, rankTwo.lower_ZS, hzAmp, smul_eq_mul, mul_zero,
      sub_zero]
  have hZZ : fderiv ℝ z 0 vZ = 1 := by
    dsimp only [vZ, baseZ]
    rw [map_sub, map_smul]
    simp only [z, rankTwo.lower_ZZ, hzAmp, smul_eq_mul, mul_zero,
      sub_zero]
  have hsSmooth : ContDiffAt ℝ 2 s 0 :=
    (analyticAt_sixNodeSignedEndpointLowerRawOppositeNormal
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).contDiffAt
  have hzSmooth : ContDiffAt ℝ 2 z 0 :=
    (analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).contDiffAt
  have hfSmooth : ContDiffAt ℝ 2 f 0 :=
    (contDiffAt_sixNodeSignedEndpointLowerRawRegularizedRemainder
      (pivot := pivot) hord hgamma hbeta hgb horder hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hdetNext henergyNext hfixed).of_le
          (by norm_num)
  have hzero := sixNodeSignedEndpointRawMovingNormals_origin_eq_zero
    (pivot := pivot) hord.injective hdet henergy hfixed hgb
      hbaseGamma hbaseBeta
  have hpunctured :=
    eventually_sixNodeSignedEndpointLowerRawRegularizedRemainder_punctured_jet
      (pivot := pivot) hord hgamma hbeta hgb hgp hbp horder hbaseGamma
        hbaseBeta hbaseRetained hdet henergy hdetNext henergyNext hsum hfixed
  have hpunctured' : ∀ᶠ p : Raw in nhds 0,
      s p = 0 → z p = 0 → ampA p ≠ 0 → ampB p ≠ 0 →
        f p = 0 ∧ fderiv ℝ f p = 0 := by
    filter_upwards [hpunctured] with p hp
    intro hs0 hz0 ha hb
    change p.1.2 ≠ 0 at ha
    change p.2 ≠ 0 at hb
    exact hp hz0 hs0 ha hb
  have hampAvS : ampA vS = 0 := by
    change ampA (baseS - rankTwo.lowerSVector.2 • eA) = 0
    rw [map_sub, map_smul]
    change rankTwo.lowerSVector.2 - rankTwo.lowerSVector.2 * 1 = 0
    ring
  have hampAvZ : ampA vZ = 0 := by
    change ampA (baseZ - rankTwo.lowerZVector.2 • eA) = 0
    rw [map_sub, map_smul]
    change rankTwo.lowerZVector.2 - rankTwo.lowerZVector.2 * 1 = 0
    ring
  have hampBvS : ampB vS = 0 := by
    change vS.2 = 0
    change (0 : ℝ) - rankTwo.lowerSVector.2 * 0 = 0
    ring
  have hampBvZ : ampB vZ = 0 := by
    change vZ.2 = 0
    change (0 : ℝ) - rankTwo.lowerZVector.2 * 0 = 0
    ring
  have hampAeA : ampA eA = 1 := by change eA.1.2 = 1; rfl
  have hampBeA : ampB eA = 0 := by change eA.2 = 0; rfl
  have hampAeB : ampA eB = 0 := by change eB.1.2 = 0; rfl
  have hampBeB : ampB eB = 1 := by change eB.2 = 1; rfl
  have hout :=
    eventually_corner_jet_of_pair_submersion_punctured_linear_amplitudes
      ampA ampB hsSmooth hzSmooth hzero.2.1 hzero.1 hSS hSZ hZS hZZ
      hampAvS hampAvZ hampBvS hampBvZ
      hampAeA hampBeA hampAeB hampBeB hfSmooth hpunctured'
  filter_upwards [hout] with p hp
  intro hz0 hs0
  exact hp hs0 hz0

/-- Reflected upper version of the rank-two corner-jet continuation. -/
theorem
    eventually_sixNodeSignedEndpointUpperRawRegularizedRemainder_corner_jet_of_rankTwo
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
    let f := sixNodeSignedEndpointUpperRawRegularizedRemainder
      lam base gamma beta pivot
    let z := sixNodeSignedEndpointUpperRawPrimaryNormal
      lam base gamma beta pivot
    let s := sixNodeSignedEndpointUpperRawOppositeNormal
      lam base gamma beta pivot
    ∀ᶠ p in nhds 0, z p = 0 → s p = 0 →
      f p = 0 ∧ fderiv ℝ f p = 0 := by
  dsimp only
  let Face := sixNodeSignedEndpointRetainedTangent gamma beta × ℝ
  let Raw := Face × ℝ
  let z : Raw → ℝ := sixNodeSignedEndpointUpperRawPrimaryNormal
    lam base gamma beta pivot
  let s : Raw → ℝ := sixNodeSignedEndpointUpperRawOppositeNormal
    lam base gamma beta pivot
  let f : Raw → ℝ := sixNodeSignedEndpointUpperRawRegularizedRemainder
    lam base gamma beta pivot
  let ampA : Raw →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ
      (sixNodeSignedEndpointRetainedTangent gamma beta) ℝ).comp
        (ContinuousLinearMap.fst ℝ Face ℝ)
  let ampB : Raw →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ Face ℝ
  let eA : Raw := ((0, 1), 0)
  let eB : Raw := ((0, 0), 1)
  let baseS : Raw := (rankTwo.upperSVector, 0)
  let baseZ : Raw := (rankTwo.upperZVector, 0)
  let vS : Raw := baseS - rankTwo.upperSVector.2 • eA
  let vZ : Raw := baseZ - rankTwo.upperZVector.2 • eA
  have hampDeriv := upper_raw_normals_primaryAmplitude_fderiv_eq_zero
    (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext hgb
      hbaseGamma hbaseBeta
  have hzAmp : fderiv ℝ z 0 eA = 0 := by
    simpa only [z, eA] using hampDeriv.1
  have hsAmp : fderiv ℝ s 0 eA = 0 := by
    simpa only [s, eA] using hampDeriv.2
  have hSS : fderiv ℝ s 0 vS = 1 := by
    dsimp only [vS, baseS]
    rw [map_sub, map_smul]
    simp only [s, rankTwo.upper_SS, hsAmp, smul_eq_mul, mul_zero,
      sub_zero]
  have hSZ : fderiv ℝ s 0 vZ = 0 := by
    dsimp only [vZ, baseZ]
    rw [map_sub, map_smul]
    simp only [s, rankTwo.upper_SZ, hsAmp, smul_eq_mul, mul_zero,
      sub_zero]
  have hZS : fderiv ℝ z 0 vS = 0 := by
    dsimp only [vS, baseS]
    rw [map_sub, map_smul]
    simp only [z, rankTwo.upper_ZS, hzAmp, smul_eq_mul, mul_zero,
      sub_zero]
  have hZZ : fderiv ℝ z 0 vZ = 1 := by
    dsimp only [vZ, baseZ]
    rw [map_sub, map_smul]
    simp only [z, rankTwo.upper_ZZ, hzAmp, smul_eq_mul, mul_zero,
      sub_zero]
  have hsSmooth : ContDiffAt ℝ 2 s 0 :=
    (analyticAt_sixNodeSignedEndpointUpperRawOppositeNormal
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).contDiffAt
  have hzSmooth : ContDiffAt ℝ 2 z 0 :=
    (analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).contDiffAt
  have hfSmooth : ContDiffAt ℝ 2 f 0 :=
    (contDiffAt_sixNodeSignedEndpointUpperRawRegularizedRemainder
      (pivot := pivot) hord hgamma hbeta hgb horder hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hdetNext henergyNext hfixed).of_le
          (by norm_num)
  have hzero := sixNodeSignedEndpointRawMovingNormals_origin_eq_zero
    (pivot := pivot) hord.injective hdet henergy hfixed hgb
      hbaseGamma hbaseBeta
  have hpunctured :=
    eventually_sixNodeSignedEndpointUpperRawRegularizedRemainder_punctured_jet
      (pivot := pivot) hord hgamma hbeta hgb hgp hbp horder hbaseGamma
        hbaseBeta hbaseRetained hdet henergy hdetNext henergyNext hsum hfixed
  have hpunctured' : ∀ᶠ p : Raw in nhds 0,
      s p = 0 → z p = 0 → ampA p ≠ 0 → ampB p ≠ 0 →
        f p = 0 ∧ fderiv ℝ f p = 0 := by
    filter_upwards [hpunctured] with p hp
    intro hs0 hz0 ha hb
    change p.1.2 ≠ 0 at ha
    change p.2 ≠ 0 at hb
    exact hp hz0 hs0 ha hb
  have hampAvS : ampA vS = 0 := by
    change ampA (baseS - rankTwo.upperSVector.2 • eA) = 0
    rw [map_sub, map_smul]
    change rankTwo.upperSVector.2 - rankTwo.upperSVector.2 * 1 = 0
    ring
  have hampAvZ : ampA vZ = 0 := by
    change ampA (baseZ - rankTwo.upperZVector.2 • eA) = 0
    rw [map_sub, map_smul]
    change rankTwo.upperZVector.2 - rankTwo.upperZVector.2 * 1 = 0
    ring
  have hampBvS : ampB vS = 0 := by
    change vS.2 = 0
    change (0 : ℝ) - rankTwo.upperSVector.2 * 0 = 0
    ring
  have hampBvZ : ampB vZ = 0 := by
    change vZ.2 = 0
    change (0 : ℝ) - rankTwo.upperZVector.2 * 0 = 0
    ring
  have hampAeA : ampA eA = 1 := by change eA.1.2 = 1; rfl
  have hampBeA : ampB eA = 0 := by change eA.2 = 0; rfl
  have hampAeB : ampA eB = 0 := by change eB.1.2 = 0; rfl
  have hampBeB : ampB eB = 1 := by change eB.2 = 1; rfl
  have hout :=
    eventually_corner_jet_of_pair_submersion_punctured_linear_amplitudes
      ampA ampB hsSmooth hzSmooth hzero.2.2.2 hzero.2.2.1
      hSS hSZ hZS hZZ
      hampAvS hampAvZ hampBvS hampBvZ
      hampAeA hampBeA hampAeB hampBeB hfSmooth hpunctured'
  filter_upwards [hout] with p hp
  intro hz0 hs0
  exact hp hs0 hz0

end

end ProofProject
