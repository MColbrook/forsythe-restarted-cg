module

public import ProofProject.SixNodeOneFaceRootOuterRegularizedJet
public import ProofProject.SixNodeOneFaceRegularSquare

@[expose] public section


/-!
# One-face root-outer corner jets

The recovered singular coefficient from the punctured actual-root formula is
smooth.  Evenness of both moving normals makes the signed amplitude transverse
to their common-zero manifold.  The punctured zero jet therefore extends over
the zero-amplitude face.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set

set_option maxHeartbeats 10000000

/-- Both current one-face moving normals have zero derivative in the signed
amplitude direction at the zero section. -/
theorem sixNodeOneFace_currentMovingNormals_amplitude_fderiv_eq_zero
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {rho sigma : ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) :
    let eA : SixNodeOneFaceWeightChartSpace alpha := (0, 1)
    fderiv ℝ
        (sixNodeOneFaceCurrentLowerMovingNormal
          lam base alpha pivot)
        (sixNodeOneFaceWeightChartOrigin alpha) eA = 0 ∧
      fderiv ℝ
        (sixNodeOneFaceCurrentUpperMovingNormal
          lam base alpha pivot)
        (sixNodeOneFaceWeightChartOrigin alpha) eA = 0 := by
  dsimp only
  let Source := SixNodeOneFaceWeightChartSpace alpha
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let eA : Source := (0, 1)
  let lower : Source → ℝ :=
    sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
  let upper : Source → ℝ :=
    sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
  have hline : HasDerivAt
      (fun x : ℝ ↦ ((0, x) : Source)) eA 0 := by
    exact (hasDerivAt_const (x := (0 : ℝ))
      (c := (0 : sixNodeOneFaceRetainedTangent alpha))).prodMk
        (hasDerivAt_id (x := (0 : ℝ)))
  obtain ⟨hlowerA, hupperA⟩ :=
    analyticAt_sixNodeOneFaceCurrentMovingNormals
      (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
        henergyNext hK hrs
  have hlower : DifferentiableAt ℝ lower origin := by
    simpa only [lower] using hlowerA.differentiableAt
  have hupper : DifferentiableAt ℝ upper origin := by
    simpa only [upper] using hupperA.differentiableAt
  have hlowerCurve : HasDerivAt
      (fun x : ℝ ↦ lower ((0, x) : Source))
      (fderiv ℝ lower origin eA) 0 := by
    change HasDerivAt
      (lower ∘ fun x : ℝ ↦ ((0, x) : Source))
      (fderiv ℝ lower origin eA) 0
    exact HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ))
      hlower.hasFDerivAt hline
  have hupperCurve : HasDerivAt
      (fun x : ℝ ↦ upper ((0, x) : Source))
      (fderiv ℝ upper origin eA) 0 := by
    change HasDerivAt
      (upper ∘ fun x : ℝ ↦ ((0, x) : Source))
      (fderiv ℝ upper origin eA) 0
    exact HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ))
      hupper.hasFDerivAt hline
  have hlowerEven : ∀ x : ℝ,
      lower ((0, -x) : Source) = lower ((0, x) : Source) := by
    intro x
    simpa only [lower] using
      (sixNodeOneFace_movingNormals_neg
        lam base alpha pivot 0 x).1
  have hupperEven : ∀ x : ℝ,
      upper ((0, -x) : Source) = upper ((0, x) : Source) := by
    intro x
    simpa only [upper] using
      (sixNodeOneFace_movingNormals_neg
        lam base alpha pivot 0 x).2.1
  exact ⟨
    ProofProject.HasDerivAt.eq_zero_of_eventually_even_at_zero
      hlowerCurve (Eventually.of_forall hlowerEven),
    ProofProject.HasDerivAt.eq_zero_of_eventually_even_at_zero
      hupperCurve (Eventually.of_forall hupperEven)⟩

/-- The lower regularized remainder has a zero value and full first jet on
the entire nearby common-zero locus, including signed amplitude zero. -/
theorem eventually_sixNodeOneFaceLowerRootRegularizedRemainder_corner_jet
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
    let f := sixNodeOneFaceLowerRootRegularizedRemainder
      lam base alpha pivot
    let z := sixNodeOneFaceCurrentLowerMovingNormal
      lam base alpha pivot
    let s := sixNodeOneFaceCurrentUpperMovingNormal
      lam base alpha pivot
    ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      z p = 0 → s p = 0 → f p = 0 ∧ fderiv ℝ f p = 0 := by
  dsimp only
  let Source := SixNodeOneFaceWeightChartSpace alpha
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let f : Source → ℝ :=
    sixNodeOneFaceLowerRootRegularizedRemainder lam base alpha pivot
  let z : Source → ℝ :=
    sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
  let s : Source → ℝ :=
    sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
  let amp : Source →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ (sixNodeOneFaceRetainedTangent alpha) ℝ
  let vS : Source := (rankTwo.upperVector, 0)
  let vZ : Source := (rankTwo.lowerVector, 0)
  let eA : Source := (0, 1)
  have horigin : sixNodeOneFaceWeightChartOrigin alpha = (0 : Source) := by
    rfl
  obtain ⟨hzA, hsA⟩ := analyticAt_sixNodeOneFaceCurrentMovingNormals
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergyPos.ne'
      hdetNext henergyNext hK horder
  have hnorm0 := sixNodeOneFace_movingNormals_origin_eq_zero
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergyPos.ne'
      hdetNext henergyNext hfixed hK horder
  have hf := contDiffAt_sixNodeOneFaceLowerRootRegularizedRemainder
    (alpha := alpha) (pivot := pivot) hord halpha hdet henergyPos
      hdetNext henergyNext hfixed hP hK horder hsigma
  have hpunctured :=
    eventually_sixNodeOneFaceLowerRootRegularizedRemainder_punctured_jet
      (alpha := alpha) (pivot := pivot) hord halpha hap hbaseAlpha
        hbaseRetained hsum hdet henergyPos hdetNext henergyNext hfixed hP
        hK horder hsigma
  have hsSmooth : ContDiffAt ℝ 2 s 0 := by
    simpa only [s, horigin] using
      hsA.contDiffAt
  have hzSmooth : ContDiffAt ℝ 2 z 0 := by
    simpa only [z, horigin] using
      hzA.contDiffAt
  have hs0 : s 0 = 0 := by
    simpa only [s, horigin] using hnorm0.2.1
  have hz0 : z 0 = 0 := by
    simpa only [z, horigin] using hnorm0.1
  have hSS : fderiv ℝ s 0 vS = 1 := by
    simpa only [s, vS, horigin] using
      rankTwo.upper_upper
  have hSZ : fderiv ℝ s 0 vZ = 0 := by
    simpa only [s, vZ, horigin] using
      rankTwo.upper_lower
  have hZS : fderiv ℝ z 0 vS = 0 := by
    simpa only [z, vS, horigin] using
      rankTwo.lower_upper
  have hZZ : fderiv ℝ z 0 vZ = 1 := by
    simpa only [z, vZ, horigin] using
      rankTwo.lower_lower
  have hampvS : amp vS = 0 := by rfl
  have hampvZ : amp vZ = 0 := by rfl
  have hampeA : amp eA = 1 := by rfl
  have hfSmooth : ContDiffAt ℝ 2 f 0 := by
    simpa only [f, horigin] using
      hf.of_le (m := 2) (by norm_num)
  have hpunc : ∀ᶠ x : Source in nhds 0,
      s x = 0 → z x = 0 → amp x ≠ 0 →
        f x = 0 ∧ fderiv ℝ f x = 0 := by
    have hpunc' : ∀ᶠ x : Source in nhds 0,
        z x = 0 → s x = 0 → x.2 ≠ 0 →
          f x = 0 ∧ fderiv ℝ f x = 0 := by
      simpa only [f, z, s, horigin] using hpunctured
    filter_upwards [hpunc'] with x hx
    intro hsx hzx hax
    change x.2 ≠ 0 at hax
    exact hx hzx hsx hax
  have hout : ∀ᶠ x : Source in nhds 0,
      s x = 0 → z x = 0 → f x = 0 ∧ fderiv ℝ f x = 0 :=
    eventually_corner_jet_of_pair_submersion_punctured_linear_amplitude
      (normalS := s) (normalZ := z) (f := f)
      (vS := vS) (vZ := vZ) (eA := eA) amp
      hsSmooth hzSmooth hs0 hz0 hSS hSZ hZS hZZ
      hampvS hampvZ hampeA hfSmooth hpunc
  have hout' : ∀ᶠ x : Source in nhds 0,
      z x = 0 → s x = 0 → f x = 0 ∧ fderiv ℝ f x = 0 := by
    filter_upwards [hout] with x hx
    exact fun hzx hsx ↦ hx hsx hzx
  simpa only [f, z, s, origin, horigin] using hout'

/-- Reflected full corner jet for the upper one-face remainder. -/
theorem eventually_sixNodeOneFaceUpperRootRegularizedRemainder_corner_jet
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
    let f := sixNodeOneFaceUpperRootRegularizedRemainder
      lam base alpha pivot
    let z := sixNodeOneFaceCurrentUpperMovingNormal
      lam base alpha pivot
    let s := sixNodeOneFaceCurrentLowerMovingNormal
      lam base alpha pivot
    ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      z p = 0 → s p = 0 → f p = 0 ∧ fderiv ℝ f p = 0 := by
  dsimp only
  let Source := SixNodeOneFaceWeightChartSpace alpha
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let f : Source → ℝ :=
    sixNodeOneFaceUpperRootRegularizedRemainder lam base alpha pivot
  let z : Source → ℝ :=
    sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
  let s : Source → ℝ :=
    sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
  let amp : Source →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ (sixNodeOneFaceRetainedTangent alpha) ℝ
  let vS : Source := (rankTwo.lowerVector, 0)
  let vZ : Source := (rankTwo.upperVector, 0)
  let eA : Source := (0, 1)
  have horigin : sixNodeOneFaceWeightChartOrigin alpha = (0 : Source) := by
    rfl
  obtain ⟨hsA, hzA⟩ := analyticAt_sixNodeOneFaceCurrentMovingNormals
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergyPos.ne'
      hdetNext henergyNext hK horder
  have hnorm0 := sixNodeOneFace_movingNormals_origin_eq_zero
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergyPos.ne'
      hdetNext henergyNext hfixed hK horder
  have hf := contDiffAt_sixNodeOneFaceUpperRootRegularizedRemainder
    (alpha := alpha) (pivot := pivot) hord halpha hdet henergyPos
      hdetNext henergyNext hfixed hP hK horder hrho
  have hpunctured :=
    eventually_sixNodeOneFaceUpperRootRegularizedRemainder_punctured_jet
      (alpha := alpha) (pivot := pivot) hord halpha hap hbaseAlpha
        hbaseRetained hsum hdet henergyPos hdetNext henergyNext hfixed hP
        hK horder hrho
  have hsSmooth : ContDiffAt ℝ 2 s 0 := by
    simpa only [s, horigin] using
      hsA.contDiffAt
  have hzSmooth : ContDiffAt ℝ 2 z 0 := by
    simpa only [z, horigin] using
      hzA.contDiffAt
  have hs0 : s 0 = 0 := by
    simpa only [s, horigin] using hnorm0.1
  have hz0 : z 0 = 0 := by
    simpa only [z, horigin] using hnorm0.2.1
  have hSS : fderiv ℝ s 0 vS = 1 := by
    simpa only [s, vS, horigin] using
      rankTwo.lower_lower
  have hSZ : fderiv ℝ s 0 vZ = 0 := by
    simpa only [s, vZ, horigin] using
      rankTwo.lower_upper
  have hZS : fderiv ℝ z 0 vS = 0 := by
    simpa only [z, vS, horigin] using
      rankTwo.upper_lower
  have hZZ : fderiv ℝ z 0 vZ = 1 := by
    simpa only [z, vZ, horigin] using
      rankTwo.upper_upper
  have hampvS : amp vS = 0 := by rfl
  have hampvZ : amp vZ = 0 := by rfl
  have hampeA : amp eA = 1 := by rfl
  have hfSmooth : ContDiffAt ℝ 2 f 0 := by
    simpa only [f, horigin] using
      hf.of_le (m := 2) (by norm_num)
  have hpunc : ∀ᶠ x : Source in nhds 0,
      s x = 0 → z x = 0 → amp x ≠ 0 →
        f x = 0 ∧ fderiv ℝ f x = 0 := by
    have hpunc' : ∀ᶠ x : Source in nhds 0,
        z x = 0 → s x = 0 → x.2 ≠ 0 →
          f x = 0 ∧ fderiv ℝ f x = 0 := by
      simpa only [f, z, s, horigin] using hpunctured
    filter_upwards [hpunc'] with x hx
    intro hsx hzx hax
    change x.2 ≠ 0 at hax
    exact hx hzx hsx hax
  have hout : ∀ᶠ x : Source in nhds 0,
      s x = 0 → z x = 0 → f x = 0 ∧ fderiv ℝ f x = 0 :=
    eventually_corner_jet_of_pair_submersion_punctured_linear_amplitude
      (normalS := s) (normalZ := z) (f := f)
      (vS := vS) (vZ := vZ) (eA := eA) amp
      hsSmooth hzSmooth hs0 hz0 hSS hSZ hZS hZZ
      hampvS hampvZ hampeA hfSmooth hpunc
  have hout' : ∀ᶠ x : Source in nhds 0,
      z x = 0 → s x = 0 → f x = 0 ∧ fderiv ℝ f x = 0 := by
    filter_upwards [hout] with x hx
    exact fun hzx hsx ↦ hx hsx hzx
  simpa only [f, z, s, origin, horigin] using hout'

end

end ProofProject
