module

public import ProofProject.SixNodeSignedSourceRootOuterRankTwoSquare
public import ProofProject.SixNodeSignedSourceRootOuterRankTwoDirectColon
public import ProofProject.SixNodeSignedSourceRootOuterFaceVanishing
public import ProofProject.SixNodeSignedSourceColonPromotionLocalContinuity

@[expose] public section


/-!
# Locally continuous root-outer colons on the rank-two stratum

This is the neighbourhood-regular form of the direct rank-two colon.  It
keeps the same pair-square and horizontal-face argument, but retains local
continuity of the chosen coefficients for later compact gluing.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 8000000

variable {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Rank-two pair-square plus horizontal-face vanishing gives the
endpoint-gap promotion with coefficients continuous throughout some
neighbourhood of the base. -/
theorem
    exists_locallyContinuous_primary_promotion_of_rankTwo_faceVanishing_even_intrinsicSquare
    {p₀ vS vZ : P}
    {q z s L a cross b gap unit : P × ℝ → ℝ}
    (hq : ContDiffAt ℝ 4 q (p₀, 0))
    (hz : ContDiffAt ℝ 4 z (p₀, 0))
    (hs : ContDiffAt ℝ 4 s (p₀, 0))
    (hL : ContDiffAt ℝ 4 L (p₀, 0))
    (ha : ContDiffAt ℝ 4 a (p₀, 0))
    (hcross : ContDiffAt ℝ 4 cross (p₀, 0))
    (hb : ContDiffAt ℝ 4 b (p₀, 0))
    (hz₀ : z (p₀, 0) = 0)
    (hs₀ : s (p₀, 0) = 0)
    (hSS : fderiv ℝ (fun p : P ↦ s (p, 0)) p₀ vS = 1)
    (hSZ : fderiv ℝ (fun p : P ↦ s (p, 0)) p₀ vZ = 0)
    (hZS : fderiv ℝ (fun p : P ↦ z (p, 0)) p₀ vS = 0)
    (hZZ : fderiv ℝ (fun p : P ↦ z (p, 0)) p₀ vZ = 1)
    (hsquare : ∀ᶠ p in nhds (p₀, 0),
      q p = z p * L p + z p ^ 2 * a p +
        z p * s p * cross p + s p ^ 2 * b p)
    (hface : ∀ᶠ p in nhds p₀,
      z (p, 0) = 0 → q (p, 0) = 0)
    (hqEven : (fun p : P × ℝ ↦ q (p.1, -p.2))
      =ᶠ[nhds (p₀, 0)] q)
    (hzEven : (fun p : P × ℝ ↦ z (p.1, -p.2))
      =ᶠ[nhds (p₀, 0)] z)
    (hsEven : (fun p : P × ℝ ↦ s (p.1, -p.2))
      =ᶠ[nhds (p₀, 0)] s)
    (hLEven : (fun p : P × ℝ ↦ L (p.1, -p.2))
      =ᶠ[nhds (p₀, 0)] L)
    (hunit : ContDiffAt ℝ 1 unit (p₀, 0))
    (hrecovery : ∀ᶠ p in nhds (p₀, 0),
      p.2 ^ 2 = unit p * gap p) :
    ∃ A B : P × ℝ → ℝ,
      (∀ᶠ p in nhds (p₀, 0), ContinuousAt A p) ∧
      (∀ᶠ p in nhds (p₀, 0), ContinuousAt B p) ∧
      A (p₀, 0) = L (p₀, 0) ∧
      (∀ᶠ p in nhds (p₀, 0),
        z p = 0 → s p = 0 → A p = L p) ∧
      ∀ᶠ p in nhds (p₀, 0),
        q p = z p * A p + gap p * s p ^ 2 * B p := by
  let reflect : P × ℝ → P × ℝ := fun p ↦ (p.1, -p.2)
  have hreflectA : ContDiffAt ℝ 4 reflect (p₀, 0) := by
    dsimp [reflect]
    fun_prop
  have hreflect₀ : reflect (p₀, 0) = (p₀, 0) := by
    simp [reflect]
  have hreflectT : Tendsto reflect (nhds (p₀, 0)) (nhds (p₀, 0)) := by
    have hc := hreflectA.continuousAt.tendsto
    simpa only [hreflect₀] using hc
  let A₀ : P × ℝ → ℝ := fun p ↦
    L p + z p * a p + s p * cross p
  have hA₀ : ContDiffAt ℝ 4 A₀ (p₀, 0) :=
    (hL.add (hz.mul ha)).add (hs.mul hcross)
  have hjet : ∀ᶠ p in nhds (p₀, 0),
      q p = z p * A₀ p + s p ^ 2 * b p := by
    filter_upwards [hsquare] with p hp
    rw [hp]
    dsimp only [A₀]
    ring
  let Asym : P × ℝ → ℝ := fun p ↦
    (A₀ p + A₀ (reflect p)) / 2
  let bsym : P × ℝ → ℝ := fun p ↦
    (b p + b (reflect p)) / 2
  have hA₀Reflect : ContDiffAt ℝ 4 (fun p ↦ A₀ (reflect p))
      (p₀, 0) := by
    have hout : ContDiffAt ℝ 4 A₀ (reflect (p₀, 0)) := by
      rw [hreflect₀]
      exact hA₀
    exact hout.comp (p₀, 0) hreflectA
  have hbReflect : ContDiffAt ℝ 4 (fun p ↦ b (reflect p))
      (p₀, 0) := by
    have hout : ContDiffAt ℝ 4 b (reflect (p₀, 0)) := by
      rw [hreflect₀]
      exact hb
    exact hout.comp (p₀, 0) hreflectA
  have hAsym : ContDiffAt ℝ 4 Asym (p₀, 0) :=
    (hA₀.add hA₀Reflect).div_const 2
  have hbsym : ContDiffAt ℝ 4 bsym (p₀, 0) :=
    (hb.add hbReflect).div_const 2
  have hjetReflect := hreflectT.eventually hjet
  have hjetSym : ∀ᶠ p in nhds (p₀, 0),
      q p = z p * Asym p + s p ^ 2 * bsym p := by
    filter_upwards [hjet, hjetReflect, hqEven, hzEven, hsEven] with
        p hp hpReflect hqE hzE hsE
    calc
      q p = (q p + q (reflect p)) / 2 := by rw [hqE]; ring
      _ = ((z p * A₀ p + s p ^ 2 * b p) +
          (z (reflect p) * A₀ (reflect p) +
            s (reflect p) ^ 2 * b (reflect p))) / 2 := by
        rw [hp, hpReflect]
      _ = z p * Asym p + s p ^ 2 * bsym p := by
        rw [hzE, hsE]
        dsimp only [Asym, bsym]
        ring
  have hbsymEven :
      (fun p : P × ℝ ↦ bsym (p.1, -p.2))
        =ᶠ[nhds (p₀, 0)] bsym := by
    filter_upwards [] with p
    dsimp [bsym, reflect]
    ring
  let face : P → P × ℝ := fun p ↦ (p, 0)
  have hfaceT : Tendsto face (nhds p₀) (nhds (p₀, 0)) := by
    have hc : ContinuousAt face p₀ := by
      dsimp only [face]
      fun_prop
    exact hc.tendsto
  have hjetFace := hfaceT.eventually hjetSym
  have hproduct : ∀ᶠ p in nhds p₀,
      z (p, 0) = 0 → s (p, 0) ^ 2 * bsym (p, 0) = 0 := by
    filter_upwards [hjetFace, hface] with p hp hqFace
    intro hzFace
    have hq₀ := hqFace hzFace
    change q (p, 0) =
      z (p, 0) * Asym (p, 0) + s (p, 0) ^ 2 * bsym (p, 0) at hp
    rw [hzFace, zero_mul, zero_add] at hp
    exact hp.symm.trans hq₀
  have hfaceA : ContDiffAt ℝ 4 face p₀ := by
    dsimp only [face]
    fun_prop
  have hsFace : ContDiffAt ℝ 1 (fun p : P ↦ s (p, 0)) p₀ := by
    have hsAt : ContDiffAt ℝ 4 s (face p₀) := by
      simpa only [face] using hs
    exact (hsAt.comp p₀ hfaceA).of_le (by norm_num)
  have hzFace : ContDiffAt ℝ 1 (fun p : P ↦ z (p, 0)) p₀ := by
    have hzAt : ContDiffAt ℝ 4 z (face p₀) := by
      simpa only [face] using hz
    exact (hzAt.comp p₀ hfaceA).of_le (by norm_num)
  have hbFace : ContDiffAt ℝ 0 (fun p : P ↦ bsym (p, 0)) p₀ := by
    have hbAt : ContDiffAt ℝ 4 bsym (face p₀) := by
      simpa only [face] using hbsym
    exact (hbAt.comp p₀ hfaceA).of_le (by norm_num)
  have hbzero : ∀ᶠ p in nhds p₀,
      z (p, 0) = 0 → bsym (p, 0) = 0 :=
    eventually_eq_zero_on_normalZ_face_of_normalS_sq_mul_eq_zero
      (E := P) (normalS := fun p : P ↦ s (p, 0))
      (normalZ := fun p : P ↦ z (p, 0))
      (b := fun p : P ↦ bsym (p, 0))
      (x₀ := p₀) (vS := vS) (vZ := vZ)
      hsFace hzFace hs₀ hz₀ hSS hSZ hZS hZZ hbFace hproduct
  obtain ⟨colonAmp, colonPrimary, hcolonAmp, hcolonPrimary, hcolon⟩ :=
    exists_reducedColon_of_face_scalar_submersion
      (P := P) (b := bsym) (z := z) (p₀ := p₀) (v := vZ)
      hbsym hz hz₀ hZZ hbzero
  obtain ⟨C, B, hCLocal, hBLocal, hbPromoted⟩ :=
    exists_locallyContinuous_even_span_pair_recovery_promotion
      hcolonAmp (hcolonPrimary.of_le (by norm_num)) hunit hcolon
        hbsymEven hzEven hrecovery
  let A : P × ℝ → ℝ := fun p ↦ Asym p + s p ^ 2 * C p
  have hAsymLocal :
      ∀ᶠ p in nhds (p₀, 0), ContinuousAt Asym p := by
    filter_upwards [hAsym.eventually (by norm_num)] with p hp
    exact hp.continuousAt
  have hsLocal : ∀ᶠ p in nhds (p₀, 0), ContinuousAt s p := by
    filter_upwards [hs.eventually (by norm_num)] with p hp
    exact hp.continuousAt
  have hALocal : ∀ᶠ p in nhds (p₀, 0), ContinuousAt A p := by
    filter_upwards [hAsymLocal, hsLocal, hCLocal] with p hAp hsp hCp
    exact hAp.add ((hsp.pow 2).mul hCp)
  have hAsym₀ : Asym (p₀, 0) = L (p₀, 0) := by
    dsimp only [Asym]
    rw [hreflect₀]
    have hA₀₀ : A₀ (p₀, 0) = L (p₀, 0) := by
      simp [A₀, hz₀, hs₀]
    rw [hA₀₀]
    ring
  have hAvalue : A (p₀, 0) = L (p₀, 0) := by
    simp [A, hAsym₀, hs₀]
  have hAfixed : ∀ᶠ p in nhds (p₀, 0),
      z p = 0 → s p = 0 → A p = L p := by
    filter_upwards [hLEven, hzEven, hsEven] with p hLE hzE hsE
    intro hzP hsP
    have hzReflect : z (reflect p) = 0 := hzE.trans hzP
    have hsReflect : s (reflect p) = 0 := hsE.trans hsP
    simp only [A, Asym, A₀, hzP, hsP, hzReflect, hsReflect,
      zero_mul, zero_add, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    rw [hLE]
    norm_num
  refine ⟨A, B, hALocal, hBLocal, hAvalue, hAfixed, ?_⟩
  filter_upwards [hjetSym, hbPromoted] with p hp hpromote
  rw [hp, hpromote]
  dsimp only [A]
  ring

/-! ## raw root increments -/

/-- Lower rank-two wrapper with neighbourhood-continuous
coefficients. -/
theorem
    exists_sixNodeSignedEndpointLowerRootIncrement_raw_colon_locallyContinuous_of_rankTwo_intrinsicSquare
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
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta)
    (rankTwo : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairRegularSquareData
      lam base gamma beta pivot)
    {L gap unit :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ}
    (hL : ContDiffAt ℝ 4 L 0)
    (hLEven : (fun p :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        L (p.1, -p.2)) =ᶠ[nhds 0] L)
    (hsquare : ∃ a cross b :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ,
      ContDiffAt ℝ 4 a 0 ∧ ContDiffAt ℝ 4 cross 0 ∧
        ContDiffAt ℝ 4 b 0 ∧
        ∀ᶠ p in nhds 0,
          sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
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
    (hface : ∀ᶠ p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ
        in nhds 0,
      sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot (p, 0) = 0 →
        sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
            lam base gamma beta pivot (p, 0) = 0)
    (hunit : ContDiffAt ℝ 1 unit 0)
    (hrecovery : ∀ᶠ p in nhds 0, p.2 ^ 2 = unit p * gap p) :
    ∃ A B :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ,
      (∀ᶠ p in nhds 0, ContinuousAt A p) ∧
      (∀ᶠ p in nhds 0, ContinuousAt B p) ∧ A 0 = L 0 ∧
      (∀ᶠ p in nhds 0,
        sixNodeSignedEndpointLowerRawPrimaryNormal
              lam base gamma beta pivot p = 0 →
          sixNodeSignedEndpointLowerRawOppositeNormal
              lam base gamma beta pivot p = 0 →
          A p = L p) ∧
      ∀ᶠ p in nhds 0,
        sixNodeSignedEndpointLowerRootIncrement
            lam base gamma beta pivot
              (sixNodeSignedEndpointLowerRawColonPack p) =
          p.1.2 ^ 2 *
            (sixNodeSignedEndpointLowerRawPrimaryNormal
                lam base gamma beta pivot p * A p +
              gap p * sixNodeSignedEndpointLowerRawOppositeNormal
                    lam base gamma beta pivot p ^ 2 * B p) := by
  obtain ⟨a, cross, b, ha, hcross, hb, hsquare⟩ := hsquare
  let q := sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
    lam base gamma beta pivot
  let z := sixNodeSignedEndpointLowerRawPrimaryNormal
    lam base gamma beta pivot
  let s := sixNodeSignedEndpointLowerRawOppositeNormal
    lam base gamma beta pivot
  have hq : AnalyticAt ℝ q 0 :=
    analyticAt_sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta horder
  have hz : AnalyticAt ℝ z 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
  have hs : AnalyticAt ℝ s 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
  have hnorm₀ := sixNodeSignedEndpointRawMovingNormals_origin_eq_zero
    (pivot := pivot) hlam hdet henergy hfixed hgb hbaseGamma hbaseBeta
  have hrawZero :
      (((0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ), 0) :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) = 0 := by
    simp
  have hSS : fderiv ℝ (fun p :
      sixNodeSignedEndpointRetainedTangent gamma beta × ℝ ↦ s (p, 0))
      0 rankTwo.lowerSVector = 1 := by
    rw [fderiv_horizontalFace_apply]
    · rw [hrawZero]
      simpa only [s] using rankTwo.lower_SS
    · rw [hrawZero]
      exact hs.differentiableAt
  have hSZ : fderiv ℝ (fun p :
      sixNodeSignedEndpointRetainedTangent gamma beta × ℝ ↦ s (p, 0))
      0 rankTwo.lowerZVector = 0 := by
    rw [fderiv_horizontalFace_apply]
    · rw [hrawZero]
      simpa only [s] using rankTwo.lower_SZ
    · rw [hrawZero]
      exact hs.differentiableAt
  have hZS : fderiv ℝ (fun p :
      sixNodeSignedEndpointRetainedTangent gamma beta × ℝ ↦ z (p, 0))
      0 rankTwo.lowerSVector = 0 := by
    rw [fderiv_horizontalFace_apply]
    · rw [hrawZero]
      simpa only [z] using rankTwo.lower_ZS
    · rw [hrawZero]
      exact hz.differentiableAt
  have hZZ : fderiv ℝ (fun p :
      sixNodeSignedEndpointRetainedTangent gamma beta × ℝ ↦ z (p, 0))
      0 rankTwo.lowerZVector = 1 := by
    rw [fderiv_horizontalFace_apply]
    · rw [hrawZero]
      simpa only [z] using rankTwo.lower_ZZ
    · rw [hrawZero]
      exact hz.differentiableAt
  let qOuter :=
    sixNodeSignedEndpointLowerRootIncrementAnalyticQuotientParameterized
      lam base gamma beta pivot
  have hqOuter : AnalyticAt ℝ qOuter 0 :=
    analyticAt_sixNodeSignedEndpointLowerRootIncrementAnalyticQuotientParameterized
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta horder
  have houter : ∀ᶠ p in nhds
      (0 : SixNodeSignedEndpointLowerPassive gamma beta × ℝ),
      sixNodeSignedEndpointLowerRootIncrementParameterized
          lam base gamma beta pivot p = p.2 ^ 2 * qOuter p := by
    simpa only [qOuter] using
      eventually_sixNodeSignedEndpointLowerRootIncrement_eq_sq_mul_namedAnalyticQuotient
        (pivot := pivot) hlam hgb hgp hbaseGamma hbaseBeta hdet henergy
          hdetNext henergyNext hfixed horder
  have hqEvenRaw :=
    eventually_sixNodeSignedEndpointLowerRawOuterQuotient_neg_opposite
      hqOuter.contDiffAt houter
  have hqEven : (fun p :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        q (p.1, -p.2)) =ᶠ[nhds 0] q := by
    simpa only [q, qOuter,
      sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient] using hqEvenRaw
  have hzEven : (fun p :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        z (p.1, -p.2)) =ᶠ[nhds 0] z := by
    filter_upwards [] with p
    exact sixNodeSignedEndpointLowerRawPrimaryNormal_neg_opposite
      lam base gamma beta pivot p
  have hsEven : (fun p :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        s (p.1, -p.2)) =ᶠ[nhds 0] s := by
    filter_upwards [] with p
    exact (sixNodeSignedEndpointCurrentMovingNormals_neg_upper
      lam base gamma beta pivot p.1.1 p.1.2 p.2).2
  obtain ⟨A, B, hA, hB, hAbase, hAfixed, hpromote⟩ :=
    exists_locallyContinuous_primary_promotion_of_rankTwo_faceVanishing_even_intrinsicSquare
      (p₀ := (0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ))
      (vS := rankTwo.lowerSVector) (vZ := rankTwo.lowerZVector)
      (show ContDiffAt ℝ 4 q 0 from hq.contDiffAt)
      (show ContDiffAt ℝ 4 z 0 from hz.contDiffAt)
      (show ContDiffAt ℝ 4 s 0 from hs.contDiffAt) hL ha hcross hb
      hnorm₀.1 hnorm₀.2.1 hSS hSZ hZS hZZ (by
        rw [show (((0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ),
          0) : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) =
            0 by simp]
        simpa only [q, z, s] using hsquare)
      (by simpa [q, z] using hface) hqEven hzEven hsEven hLEven
      hunit hrecovery
  have hpackT : Tendsto
      (sixNodeSignedEndpointLowerRawOuterPack
        (gamma := gamma) (beta := beta)) (nhds 0) (nhds 0) := by
    have hc : ContinuousAt
        (sixNodeSignedEndpointLowerRawOuterPack
          (gamma := gamma) (beta := beta)) 0 := by
      change ContinuousAt (fun p :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
          ((p.1.1, p.2), p.1.2)) 0
      fun_prop
    exact hc.tendsto
  have houter' := hpackT.eventually houter
  refine ⟨A, B, hA, hB, hAbase, ?_, ?_⟩
  · rw [hrawZero] at hAfixed
    simpa only [z, s] using hAfixed
  · filter_upwards [hpromote, houter'] with p hp hpOuter
    change sixNodeSignedEndpointLowerRootIncrement
        lam base gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack p) =
      p.1.2 ^ 2 * q p at hpOuter
    rw [hpOuter, hp]

/-- Reflected upper rank-two wrapper with neighbourhood-continuous
coefficients. -/
theorem
    exists_sixNodeSignedEndpointUpperRootIncrement_raw_colon_locallyContinuous_of_rankTwo_intrinsicSquare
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
    (hgb : gamma ≠ beta) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta)
    (rankTwo : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairRegularSquareData
      lam base gamma beta pivot)
    {L gap unit :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ}
    (hL : ContDiffAt ℝ 4 L 0)
    (hLEven : (fun p :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        L (p.1, -p.2)) =ᶠ[nhds 0] L)
    (hsquare : ∃ a cross b :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ,
      ContDiffAt ℝ 4 a 0 ∧ ContDiffAt ℝ 4 cross 0 ∧
        ContDiffAt ℝ 4 b 0 ∧
        ∀ᶠ p in nhds 0,
          sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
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
    (hface : ∀ᶠ p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ
        in nhds 0,
      sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot (p, 0) = 0 →
        sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
            lam base gamma beta pivot (p, 0) = 0)
    (hunit : ContDiffAt ℝ 1 unit 0)
    (hrecovery : ∀ᶠ p in nhds 0, p.2 ^ 2 = unit p * gap p) :
    ∃ A B :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ,
      (∀ᶠ p in nhds 0, ContinuousAt A p) ∧
      (∀ᶠ p in nhds 0, ContinuousAt B p) ∧ A 0 = L 0 ∧
      (∀ᶠ p in nhds 0,
        sixNodeSignedEndpointUpperRawPrimaryNormal
              lam base gamma beta pivot p = 0 →
          sixNodeSignedEndpointUpperRawOppositeNormal
              lam base gamma beta pivot p = 0 →
          A p = L p) ∧
      ∀ᶠ p in nhds 0,
        sixNodeSignedEndpointUpperRootIncrement
            lam base gamma beta pivot
              (sixNodeSignedEndpointUpperRawColonPack p) =
          p.1.2 ^ 2 *
            (sixNodeSignedEndpointUpperRawPrimaryNormal
                lam base gamma beta pivot p * A p +
              gap p * sixNodeSignedEndpointUpperRawOppositeNormal
                    lam base gamma beta pivot p ^ 2 * B p) := by
  obtain ⟨a, cross, b, ha, hcross, hb, hsquare⟩ := hsquare
  let q := sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
    lam base gamma beta pivot
  let z := sixNodeSignedEndpointUpperRawPrimaryNormal
    lam base gamma beta pivot
  let s := sixNodeSignedEndpointUpperRawOppositeNormal
    lam base gamma beta pivot
  have hq : AnalyticAt ℝ q 0 :=
    analyticAt_sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta horder
  have hz : AnalyticAt ℝ z 0 :=
    analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
  have hs : AnalyticAt ℝ s 0 :=
    analyticAt_sixNodeSignedEndpointUpperRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
  have hnorm₀ := sixNodeSignedEndpointRawMovingNormals_origin_eq_zero
    (pivot := pivot) hlam hdet henergy hfixed hgb hbaseGamma hbaseBeta
  have hrawZero :
      (((0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ), 0) :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) = 0 := by
    simp
  have hSS : fderiv ℝ (fun p :
      sixNodeSignedEndpointRetainedTangent gamma beta × ℝ ↦ s (p, 0))
      0 rankTwo.upperSVector = 1 := by
    rw [fderiv_horizontalFace_apply]
    · rw [hrawZero]
      simpa only [s] using rankTwo.upper_SS
    · rw [hrawZero]
      exact hs.differentiableAt
  have hSZ : fderiv ℝ (fun p :
      sixNodeSignedEndpointRetainedTangent gamma beta × ℝ ↦ s (p, 0))
      0 rankTwo.upperZVector = 0 := by
    rw [fderiv_horizontalFace_apply]
    · rw [hrawZero]
      simpa only [s] using rankTwo.upper_SZ
    · rw [hrawZero]
      exact hs.differentiableAt
  have hZS : fderiv ℝ (fun p :
      sixNodeSignedEndpointRetainedTangent gamma beta × ℝ ↦ z (p, 0))
      0 rankTwo.upperSVector = 0 := by
    rw [fderiv_horizontalFace_apply]
    · rw [hrawZero]
      simpa only [z] using rankTwo.upper_ZS
    · rw [hrawZero]
      exact hz.differentiableAt
  have hZZ : fderiv ℝ (fun p :
      sixNodeSignedEndpointRetainedTangent gamma beta × ℝ ↦ z (p, 0))
      0 rankTwo.upperZVector = 1 := by
    rw [fderiv_horizontalFace_apply]
    · rw [hrawZero]
      simpa only [z] using rankTwo.upper_ZZ
    · rw [hrawZero]
      exact hz.differentiableAt
  let qOuter :=
    sixNodeSignedEndpointUpperRootIncrementAnalyticQuotientParameterized
      lam base gamma beta pivot
  have hqOuter : AnalyticAt ℝ qOuter 0 :=
    analyticAt_sixNodeSignedEndpointUpperRootIncrementAnalyticQuotientParameterized
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta horder
  have houter : ∀ᶠ p in nhds
      (0 : SixNodeSignedEndpointUpperPassive gamma beta × ℝ),
      sixNodeSignedEndpointUpperRootIncrementParameterized
          lam base gamma beta pivot p = p.2 ^ 2 * qOuter p := by
    simpa only [qOuter] using
      eventually_sixNodeSignedEndpointUpperRootIncrement_eq_sq_mul_namedAnalyticQuotient
        (pivot := pivot) hlam hgb hbp hbaseGamma hbaseBeta hdet henergy
          hdetNext henergyNext hfixed horder
  have hqEvenRaw :=
    eventually_sixNodeSignedEndpointUpperRawOuterQuotient_neg_opposite
      hqOuter.contDiffAt houter
  have hqEven : (fun p :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        q (p.1, -p.2)) =ᶠ[nhds 0] q := by
    simpa only [q, qOuter,
      sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient] using hqEvenRaw
  have hzEven : (fun p :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        z (p.1, -p.2)) =ᶠ[nhds 0] z := by
    filter_upwards [] with p
    exact sixNodeSignedEndpointUpperRawPrimaryNormal_neg_opposite
      lam base gamma beta pivot p
  have hsEven : (fun p :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        s (p.1, -p.2)) =ᶠ[nhds 0] s := by
    filter_upwards [] with p
    exact (sixNodeSignedEndpointCurrentMovingNormals_neg_lower
      lam base gamma beta pivot p.1.1 p.2 p.1.2).1
  obtain ⟨A, B, hA, hB, hAbase, hAfixed, hpromote⟩ :=
    exists_locallyContinuous_primary_promotion_of_rankTwo_faceVanishing_even_intrinsicSquare
      (p₀ := (0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ))
      (vS := rankTwo.upperSVector) (vZ := rankTwo.upperZVector)
      (show ContDiffAt ℝ 4 q 0 from hq.contDiffAt)
      (show ContDiffAt ℝ 4 z 0 from hz.contDiffAt)
      (show ContDiffAt ℝ 4 s 0 from hs.contDiffAt) hL ha hcross hb
      hnorm₀.2.2.1 hnorm₀.2.2.2 hSS hSZ hZS hZZ (by
        rw [show (((0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ),
          0) : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) =
            0 by simp]
        simpa only [q, z, s] using hsquare)
      (by simpa [q, z] using hface) hqEven hzEven hsEven hLEven
      hunit hrecovery
  have hpackT : Tendsto
      (sixNodeSignedEndpointUpperRawOuterPack
        (gamma := gamma) (beta := beta)) (nhds 0) (nhds 0) := by
    have hc : ContinuousAt
        (sixNodeSignedEndpointUpperRawOuterPack
          (gamma := gamma) (beta := beta)) 0 := by
      change ContinuousAt (fun p :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
          ((p.1.1, p.2), p.1.2)) 0
      fun_prop
    exact hc.tendsto
  have houter' := hpackT.eventually houter
  refine ⟨A, B, hA, hB, hAbase, ?_, ?_⟩
  · rw [hrawZero] at hAfixed
    simpa only [z, s] using hAfixed
  · filter_upwards [hpromote, houter'] with p hp hpOuter
    change sixNodeSignedEndpointUpperRootIncrement
        lam base gamma beta pivot
          (sixNodeSignedEndpointUpperRawColonPack p) =
      p.1.2 ^ 2 * q p at hpOuter
    rw [hpOuter, hp]

end

end ProofProject
