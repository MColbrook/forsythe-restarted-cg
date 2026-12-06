module

public import ProofProject.SixNodeSignedSourceRootOuterNormalCrossingColon
public import ProofProject.SixNodeSignedSourceColonPromotionLocalContinuity

@[expose] public section


/-!
# Locally continuous root-outer colons at a normal crossing

The existing normal-crossing construction proves the identities with coefficients continuous at the centre. Compact source
patching needs one stronger, but still local, fact: the chosen coefficients
are continuous at every point of some neighbourhood. This module retains
that regularity through the same checked construction.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 8000000

variable {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Neighbourhood-regular version of the normal-crossing endpoint-gap
promotion. -/
theorem
    exists_locallyContinuous_primary_endpointGap_promotion_of_normalCrossing_decomposition
    {q z s L quad cross residual gap unit : V × ℝ → ℝ}
    (d : HorizontalNormalCrossingChartData (P := ℝ)
      z s (fun x : V × ℝ ↦ x.2) 0)
    (hL : ContDiffAt ℝ 1 L 0)
    (hz : ContDiffAt ℝ 4 z 0)
    (hs : ContDiffAt ℝ 1 s 0)
    (hquad : ContDiffAt ℝ 1 quad 0)
    (hcross : ContDiffAt ℝ 1 cross 0)
    (hresidual : ContDiffAt ℝ 4 residual 0)
    (hsquare : ∀ᶠ p in nhds 0,
      q p = z p * L p + z p ^ 2 * quad p +
        z p * s p * cross p + s p ^ 2 * residual p)
    (hface : ∀ᶠ p in nhds 0,
      p.2 = 0 → z p = 0 → residual p = 0)
    (hqEven : (fun p : V × ℝ ↦ q (p.1, -p.2)) =ᶠ[nhds 0] q)
    (hzEven : (fun p : V × ℝ ↦ z (p.1, -p.2)) =ᶠ[nhds 0] z)
    (hsEven : (fun p : V × ℝ ↦ s (p.1, -p.2)) =ᶠ[nhds 0] s)
    (hLEven : (fun p : V × ℝ ↦ L (p.1, -p.2)) =ᶠ[nhds 0] L)
    (hunit : ContDiffAt ℝ 1 unit 0)
    (hrecovery : ∀ᶠ p in nhds 0, p.2 ^ 2 = unit p * gap p) :
    ∃ A B : V × ℝ → ℝ,
      (∀ᶠ p in nhds 0, ContinuousAt A p) ∧
      (∀ᶠ p in nhds 0, ContinuousAt B p) ∧
      A 0 = L 0 ∧
      (∀ᶠ p in nhds 0,
        z p = 0 → s p = 0 → A p = L p) ∧
      ∀ᶠ p in nhds 0,
        q p = z p * A p + gap p * s p ^ 2 * B p := by
  let reflect : V × ℝ → V × ℝ := fun p ↦ (p.1, -p.2)
  have hreflect : ContDiffAt ℝ ⊤ reflect 0 := by
    dsimp only [reflect]
    fun_prop
  have hreflect₀ : reflect 0 = 0 := by simp [reflect]
  have hreflectT : Tendsto reflect (nhds 0) (nhds 0) := by
    simpa only [hreflect₀] using hreflect.continuousAt.tendsto
  let A₀ : V × ℝ → ℝ := fun p ↦
    L p + z p * quad p + s p * cross p
  have hA₀ : ContDiffAt ℝ 1 A₀ 0 :=
    (hL.add ((hz.of_le (by norm_num)).mul hquad)).add (hs.mul hcross)
  have hjet : ∀ᶠ p in nhds 0,
      q p = z p * A₀ p + s p ^ 2 * residual p := by
    filter_upwards [hsquare] with p hp
    rw [hp]
    dsimp only [A₀]
    ring
  let Asym : V × ℝ → ℝ := fun p ↦
    (A₀ p + A₀ (reflect p)) / 2
  let bsym : V × ℝ → ℝ := fun p ↦
    (residual p + residual (reflect p)) / 2
  have hA₀Reflect : ContDiffAt ℝ 1 (fun p ↦ A₀ (reflect p)) 0 := by
    have hout : ContDiffAt ℝ 1 A₀ (reflect 0) := by
      rw [hreflect₀]
      exact hA₀
    exact hout.comp 0 (hreflect.of_le (by norm_num))
  have hAsym : ContDiffAt ℝ 1 Asym 0 :=
    (hA₀.add hA₀Reflect).div_const 2
  have hresidualReflect : ContDiffAt ℝ 4
      (fun p ↦ residual (reflect p)) 0 := by
    have hout : ContDiffAt ℝ 4 residual (reflect 0) := by
      rw [hreflect₀]
      exact hresidual
    exact hout.comp 0 (hreflect.of_le (by norm_num))
  have hbsym : ContDiffAt ℝ 4 bsym 0 :=
    (hresidual.add hresidualReflect).div_const 2
  have hjetReflect := hreflectT.eventually hjet
  have hjetSym : ∀ᶠ p in nhds 0,
      q p = z p * Asym p + s p ^ 2 * bsym p := by
    filter_upwards [hjet, hjetReflect, hqEven, hzEven, hsEven] with
        p hp hpReflect hqE hzE hsE
    calc
      q p = (q p + q (reflect p)) / 2 := by rw [hqE]; ring
      _ = ((z p * A₀ p + s p ^ 2 * residual p) +
          (z (reflect p) * A₀ (reflect p) +
            s (reflect p) ^ 2 * residual (reflect p))) / 2 := by
        rw [hp, hpReflect]
      _ = z p * Asym p + s p ^ 2 * bsym p := by
        rw [hzE, hsE]
        dsimp only [Asym, bsym]
        ring
  have hbsymEven :
      (fun p : V × ℝ ↦ bsym (p.1, -p.2)) =ᶠ[nhds 0] bsym := by
    filter_upwards [] with p
    dsimp [bsym, reflect]
    ring
  let face : V → V × ℝ := fun p ↦ (p, 0)
  have hfaceT : Tendsto face (nhds 0) (nhds 0) := by
    have hc : ContinuousAt face 0 := by
      dsimp only [face]
      fun_prop
    exact hc.tendsto
  have hface' := hfaceT.eventually hface
  have hbsymFace : ∀ᶠ p in nhds 0,
      z (p, 0) = 0 → bsym (p, 0) = 0 := by
    filter_upwards [hface'] with p hp
    intro hz0
    have hb0 := hp rfl hz0
    simpa [bsym, reflect] using hb0
  have hz0 : z 0 = 0 := by
    have h := d.primary_eq.self_of_nhds
    rw [h, d.chart_base]
    rfl
  obtain ⟨v, hv⟩ := d.exists_face_primary_fderiv_eq_one
  obtain ⟨colonAmp, colonPrimary, hcolonAmp, hcolonPrimary, hcolon⟩ :=
    exists_reducedColon_of_face_scalar_submersion
      hbsym hz hz0 hv hbsymFace
  obtain ⟨C, B, hCLocal, hBLocal, hbPromoted⟩ :=
    exists_locallyContinuous_even_span_pair_recovery_promotion
      hcolonAmp (hcolonPrimary.of_le (by norm_num)) hunit hcolon
        hbsymEven hzEven hrecovery
  let A : V × ℝ → ℝ := fun p ↦ Asym p + s p ^ 2 * C p
  have hAsymLocal : ∀ᶠ p in nhds 0, ContinuousAt Asym p := by
    filter_upwards [hAsym.eventually (by norm_num)] with p hp
    exact hp.continuousAt
  have hsLocal : ∀ᶠ p in nhds 0, ContinuousAt s p := by
    filter_upwards [hs.eventually (by norm_num)] with p hp
    exact hp.continuousAt
  have hALocal : ∀ᶠ p in nhds 0, ContinuousAt A p := by
    filter_upwards [hAsymLocal, hsLocal, hCLocal] with p hAp hsp hCp
    exact hAp.add ((hsp.pow 2).mul hCp)
  have hs0 : s 0 = 0 := by
    have h := d.opposite_eq.self_of_nhds
    rw [h, d.chart_base, hz0]
    simp
  have hA₀zero : A₀ 0 = L 0 := by
    simp [A₀, hz0, hs0]
  have hAsymZero : Asym 0 = L 0 := by
    simp [Asym, hreflect₀, hA₀zero]
  have hAzero : A 0 = L 0 := by
    simp [A, hAsymZero, hs0]
  have hAfixed : ∀ᶠ p in nhds 0,
      z p = 0 → s p = 0 → A p = L p := by
    filter_upwards [hLEven, hzEven, hsEven] with p hLE hzE hsE
    intro hzP hsP
    have hzReflect : z (reflect p) = 0 := hzE.trans hzP
    have hsReflect : s (reflect p) = 0 := hsE.trans hsP
    simp only [A, Asym, A₀, hzP, hsP, hzReflect, hsReflect,
      zero_mul, zero_add, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    rw [hLE]
    norm_num
  refine ⟨A, B, hALocal, hBLocal, hAzero, hAfixed, ?_⟩
  filter_upwards [hjetSym, hbPromoted] with p hp hpromote
  rw [hp, hpromote]
  dsimp only [A]
  ring

/-! ## raw root increments -/

/-- Lower root-increment colon at an actual horizontal normal
crossing, retaining neighbourhood continuity of both coefficients. -/
theorem
    exists_sixNodeSignedEndpointLowerRootIncrement_raw_colon_locallyContinuous_of_normalCrossing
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
      (∀ᶠ p in nhds 0, ContinuousAt A p) ∧
      (∀ᶠ p in nhds 0, ContinuousAt B p) ∧
      A 0 = sixNodeSignedEndpointLowerRawRecoveredPrimary
        lam base gamma beta pivot 0 ∧
      (∀ᶠ p in nhds 0,
        sixNodeSignedEndpointLowerRawPrimaryNormal
              lam base gamma beta pivot p = 0 →
          sixNodeSignedEndpointLowerRawOppositeNormal
              lam base gamma beta pivot p = 0 →
          A p = sixNodeSignedEndpointLowerRawRecoveredPrimary
            lam base gamma beta pivot p) ∧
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
  have hL : ContDiffAt ℝ 1 L 0 :=
    (contDiffAt_sixNodeSignedEndpointLowerRawRecoveredPrimary
      (pivot := pivot) hord hgamma hbeta hgb horder hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hfixed).1.of_le (by norm_num)
  have hz : ContDiffAt ℝ 4 z 0 :=
    (analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
        hgb hbaseGamma hbaseBeta).contDiffAt
  have hs : ContDiffAt ℝ 1 s 0 :=
    (analyticAt_sixNodeSignedEndpointLowerRawOppositeNormal
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
        hgb hbaseGamma hbaseBeta).contDiffAt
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
  have hLEven : (fun p : Raw ↦ L (p.1, -p.2)) =ᶠ[nhds 0] L := by
    filter_upwards [] with p
    dsimp only [L]
    simp only [sixNodeSignedEndpointLowerRawRecoveredPrimary,
      sixNodeSignedEndpointLowerRawRegularizedPrincipal,
      sixNodeSignedEndpointLowerRawRecoveryUnit,
      sixNodeSignedEndpointLowerRawColonPack,
      sixNodeSignedEndpointCurrentLowerRoot,
      sixNodeSignedEndpointCurrentUpperRoot,
      sixNodeSignedEndpointCurrentQuadraticCoefficients]
    rw [sixNodeSignedEndpointWeight_neg_upper]
  let oppositeSquare : Raw → ℝ := fun p ↦ p.2 ^ 2
  let one : Raw → ℝ := fun _ ↦ 1
  have hone : ContDiffAt ℝ 1 one 0 := by
    exact contDiffAt_const
  have hrecovery : ∀ᶠ p in nhds 0,
      p.2 ^ 2 = one p * oppositeSquare p := by
    filter_upwards [] with p
    simp [one, oppositeSquare]
  obtain ⟨A, B, hALocal, hBLocal, hAbase, hAfixed, hpromote⟩ :=
    exists_locallyContinuous_primary_endpointGap_promotion_of_normalCrossing_decomposition
      d hL hz hs (hquad.of_le (by norm_num))
        (hcross.of_le (by norm_num)) hresidual
        (by simpa only [q, z, s, L] using hsquare)
        (by simpa only [z] using hface) hqEven hzEven hsEven hLEven hone
          hrecovery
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
  refine ⟨A, B, hALocal, hBLocal, ?_, ?_, ?_⟩
  · simpa only [L] using hAbase
  · simpa only [z, s, L] using hAfixed
  · filter_upwards [hpromote, houter'] with p hp hpOuter
    change sixNodeSignedEndpointLowerRootIncrement
        lam base gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack p) =
      p.1.2 ^ 2 * q p at hpOuter
    rw [hpOuter, hp]

/-- Reflected upper root-increment colon at an actual horizontal
normal crossing, retaining neighbourhood continuity. -/
theorem
    exists_sixNodeSignedEndpointUpperRootIncrement_raw_colon_locallyContinuous_of_normalCrossing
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
      (∀ᶠ p in nhds 0, ContinuousAt A p) ∧
      (∀ᶠ p in nhds 0, ContinuousAt B p) ∧
      A 0 = sixNodeSignedEndpointUpperRawRecoveredPrimary
        lam base gamma beta pivot 0 ∧
      (∀ᶠ p in nhds 0,
        sixNodeSignedEndpointUpperRawPrimaryNormal
              lam base gamma beta pivot p = 0 →
          sixNodeSignedEndpointUpperRawOppositeNormal
              lam base gamma beta pivot p = 0 →
          A p = sixNodeSignedEndpointUpperRawRecoveredPrimary
            lam base gamma beta pivot p) ∧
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
  have hL : ContDiffAt ℝ 1 L 0 :=
    (contDiffAt_sixNodeSignedEndpointUpperRawRecoveredPrimary
      (pivot := pivot) hord hgamma hbeta hgb horder hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hfixed).1.of_le (by norm_num)
  have hz : ContDiffAt ℝ 4 z 0 :=
    (analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
        hgb hbaseGamma hbaseBeta).contDiffAt
  have hs : ContDiffAt ℝ 1 s 0 :=
    (analyticAt_sixNodeSignedEndpointUpperRawOppositeNormal
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
        hgb hbaseGamma hbaseBeta).contDiffAt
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
  have hLEven : (fun p : Raw ↦ L (p.1, -p.2)) =ᶠ[nhds 0] L := by
    filter_upwards [] with p
    dsimp only [L]
    simp only [sixNodeSignedEndpointUpperRawRecoveredPrimary,
      sixNodeSignedEndpointUpperRawRegularizedPrincipal,
      sixNodeSignedEndpointUpperRawRecoveryUnit,
      sixNodeSignedEndpointUpperRawColonPack,
      sixNodeSignedEndpointCurrentLowerRoot,
      sixNodeSignedEndpointCurrentUpperRoot,
      sixNodeSignedEndpointCurrentQuadraticCoefficients]
    rw [sixNodeSignedEndpointWeight_neg_lower]
  let oppositeSquare : Raw → ℝ := fun p ↦ p.2 ^ 2
  let one : Raw → ℝ := fun _ ↦ 1
  have hone : ContDiffAt ℝ 1 one 0 := by
    exact contDiffAt_const
  have hrecovery : ∀ᶠ p in nhds 0,
      p.2 ^ 2 = one p * oppositeSquare p := by
    filter_upwards [] with p
    simp [one, oppositeSquare]
  obtain ⟨A, B, hALocal, hBLocal, hAbase, hAfixed, hpromote⟩ :=
    exists_locallyContinuous_primary_endpointGap_promotion_of_normalCrossing_decomposition
      d hL hz hs (hquad.of_le (by norm_num))
        (hcross.of_le (by norm_num)) hresidual
        (by simpa only [q, z, s, L] using hsquare)
        (by simpa only [z] using hface) hqEven hzEven hsEven hLEven hone
          hrecovery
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
  refine ⟨A, B, hALocal, hBLocal, ?_, ?_, ?_⟩
  · simpa only [L] using hAbase
  · simpa only [z, s, L] using hAfixed
  · filter_upwards [hpromote, houter'] with p hp hpOuter
    change sixNodeSignedEndpointUpperRootIncrement
        lam base gamma beta pivot
          (sixNodeSignedEndpointUpperRawColonPack p) =
      p.1.2 ^ 2 * q p at hpOuter
    rw [hpOuter, hp]

end

end ProofProject
