module

public import ProofProject.SixNodeSignedSourceRootOuterAnalyticSquareAdapter
public import ProofProject.SixNodeSignedSourceColonPromotionLocalContinuity

@[expose] public section


/-!
# Locally continuous root-outer colons

The existing adapter records pointwise continuity of its
chosen coefficients. This module retains neighbourhood continuity, so the
result can be shrunk to an open `SixNodeSignedEndpointHadamardColonDivision`
and then glued over a compact zero section.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 5000000

variable {P : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-! ## Generic analytic-square adapter -/

/-- An analytic square for `q - zL`, support-face membership of `q`, and
the opposite-normal colon cancellation produce a colon whose two
coefficients are continuous throughout a neighbourhood. -/
theorem
    exists_locallyContinuous_primary_colon_of_analyticSquareMembership
    {p₀ : P} {q z s L d u : P × ℝ → ℝ}
    (hL : AnalyticAt ℝ L (p₀, 0))
    (hz : AnalyticAt ℝ z (p₀, 0))
    (hs : AnalyticAt ℝ s (p₀, 0))
    (hu : AnalyticAt ℝ u (p₀, 0))
    (hz₀ : z (p₀, 0) = 0) (hs₀ : s (p₀, 0) = 0)
    (hsquare : AnalyticPairSquareMembershipAt
      (fun p ↦ q p - z p * L p) z s (p₀, 0))
    (hquotientFace : AnalyticPairIdealMembershipAt
      q (fun p : P × ℝ ↦ p.2) z (p₀, 0))
    (hcolonCancel : AnalyticPairColonCancellationAt
      s (fun p : P × ℝ ↦ p.2) z (p₀, 0))
    (hqEven : (fun p : P × ℝ ↦ q (p.1, -p.2))
      =ᶠ[nhds (p₀, 0)] q)
    (hzEven : (fun p : P × ℝ ↦ z (p.1, -p.2))
      =ᶠ[nhds (p₀, 0)] z)
    (hsEven : (fun p : P × ℝ ↦ s (p.1, -p.2))
      =ᶠ[nhds (p₀, 0)] s)
    (hrecovery : ∀ᶠ p in nhds (p₀, 0), p.2 ^ 2 = u p * d p) :
    ∃ A B : P × ℝ → ℝ,
      (∀ᶠ p in nhds (p₀, 0), ContinuousAt A p) ∧
      (∀ᶠ p in nhds (p₀, 0), ContinuousAt B p) ∧
      A (p₀, 0) = L (p₀, 0) ∧
      ∀ᶠ p in nhds (p₀, 0),
        q p = z p * A p + d p * s p ^ 2 * B p := by
  obtain ⟨quad, cross, b, hquad, hcross, hb, hsquareData⟩ :=
    hsquare.toAnalyticData
  let A₀ : P × ℝ → ℝ := fun p ↦
    L p + z p * quad p + s p * cross p
  have hA₀ : AnalyticAt ℝ A₀ (p₀, 0) :=
    (hL.add (hz.mul hquad)).add (hs.mul hcross)
  have hjet : ∀ᶠ p in nhds (p₀, 0),
      q p = z p * A₀ p + s p ^ 2 * b p := by
    filter_upwards [hsquareData] with p hp
    change q p - z p * L p =
      z p ^ 2 * quad p + z p * s p * cross p + s p ^ 2 * b p at hp
    dsimp only [A₀]
    linarith
  have hface : AnalyticPairIdealMembershipAt
      (s ^ 2 * b) (fun p : P × ℝ ↦ p.2) z (p₀, 0) := by
    rcases hquotientFace with
      ⟨coeffAmp, coeffZ, hcoeffAmp, hcoeffZ, hqFace⟩
    refine ⟨coeffAmp, fun p ↦ coeffZ p - A₀ p,
      hcoeffAmp, hcoeffZ.sub hA₀, ?_⟩
    filter_upwards [hqFace, hjet] with p hpFace hpJet
    change q p = p.2 * coeffAmp p + z p * coeffZ p at hpFace
    change s p ^ 2 * b p =
      p.2 * coeffAmp p + z p * (coeffZ p - A₀ p)
    rw [hpFace] at hpJet
    linarith
  obtain ⟨A, B, hALocal, hBLocal, hAbase, hpromote⟩ :=
    exists_locallyContinuous_primary_promotion_of_analytic_face_colon_of_even_jet_with_base
      hA₀ hs hu hb hjet hcolonCancel hface hqEven hzEven hsEven hs₀
        hrecovery
  have hA₀base : A₀ (p₀, 0) = L (p₀, 0) := by
    simp [A₀, hz₀, hs₀]
  exact ⟨A, B, hALocal, hBLocal, hAbase.trans hA₀base, hpromote⟩

/-- The analytic-square adapter with the primary coefficient retained on the
whole common-zero sheet. -/
theorem
    exists_locallyContinuous_primary_colon_of_analyticSquareMembership_with_fixed
    {p₀ : P} {q z s L d u : P × ℝ → ℝ}
    (hL : AnalyticAt ℝ L (p₀, 0))
    (hz : AnalyticAt ℝ z (p₀, 0))
    (hs : AnalyticAt ℝ s (p₀, 0))
    (hu : AnalyticAt ℝ u (p₀, 0))
    (hz₀ : z (p₀, 0) = 0) (hs₀ : s (p₀, 0) = 0)
    (hsquare : AnalyticPairSquareMembershipAt
      (fun p ↦ q p - z p * L p) z s (p₀, 0))
    (hquotientFace : AnalyticPairIdealMembershipAt
      q (fun p : P × ℝ ↦ p.2) z (p₀, 0))
    (hcolonCancel : AnalyticPairColonCancellationAt
      s (fun p : P × ℝ ↦ p.2) z (p₀, 0))
    (hqEven : (fun p : P × ℝ ↦ q (p.1, -p.2))
      =ᶠ[nhds (p₀, 0)] q)
    (hzEven : (fun p : P × ℝ ↦ z (p.1, -p.2))
      =ᶠ[nhds (p₀, 0)] z)
    (hsEven : (fun p : P × ℝ ↦ s (p.1, -p.2))
      =ᶠ[nhds (p₀, 0)] s)
    (hLEven : (fun p : P × ℝ ↦ L (p.1, -p.2))
      =ᶠ[nhds (p₀, 0)] L)
    (hrecovery : ∀ᶠ p in nhds (p₀, 0), p.2 ^ 2 = u p * d p) :
    ∃ A B : P × ℝ → ℝ,
      (∀ᶠ p in nhds (p₀, 0), ContinuousAt A p) ∧
      (∀ᶠ p in nhds (p₀, 0), ContinuousAt B p) ∧
      A (p₀, 0) = L (p₀, 0) ∧
      (∀ᶠ p in nhds (p₀, 0),
        z p = 0 → s p = 0 → A p = L p) ∧
      ∀ᶠ p in nhds (p₀, 0),
        q p = z p * A p + d p * s p ^ 2 * B p := by
  obtain ⟨quad, cross, b, hquad, hcross, hb, hsquareData⟩ :=
    hsquare.toAnalyticData
  let A₀ : P × ℝ → ℝ := fun p ↦
    L p + z p * quad p + s p * cross p
  have hA₀ : AnalyticAt ℝ A₀ (p₀, 0) :=
    (hL.add (hz.mul hquad)).add (hs.mul hcross)
  have hjet : ∀ᶠ p in nhds (p₀, 0),
      q p = z p * A₀ p + s p ^ 2 * b p := by
    filter_upwards [hsquareData] with p hp
    change q p - z p * L p =
      z p ^ 2 * quad p + z p * s p * cross p + s p ^ 2 * b p at hp
    dsimp only [A₀]
    linarith
  have hface : AnalyticPairIdealMembershipAt
      (s ^ 2 * b) (fun p : P × ℝ ↦ p.2) z (p₀, 0) := by
    rcases hquotientFace with
      ⟨coeffAmp, coeffZ, hcoeffAmp, hcoeffZ, hqFace⟩
    refine ⟨coeffAmp, fun p ↦ coeffZ p - A₀ p,
      hcoeffAmp, hcoeffZ.sub hA₀, ?_⟩
    filter_upwards [hqFace, hjet] with p hpFace hpJet
    change q p = p.2 * coeffAmp p + z p * coeffZ p at hpFace
    change s p ^ 2 * b p =
      p.2 * coeffAmp p + z p * (coeffZ p - A₀ p)
    rw [hpFace] at hpJet
    linarith
  obtain ⟨A, B, hALocal, hBLocal, hAbase, hfixed, hpromote⟩ :=
    exists_locallyContinuous_primary_promotion_of_analytic_face_colon_of_even_jet_with_fixed
      hA₀ hs hu hb hjet hcolonCancel hface hqEven hzEven hsEven
        (by
          filter_upwards [hLEven, hzEven, hsEven] with p hL hpz hps
          intro hzp hsp
          have hzpr : z (p.1, -p.2) = 0 := hpz.trans hzp
          have hspr : s (p.1, -p.2) = 0 := hps.trans hsp
          dsimp only [A₀]
          rw [hL, hzp, hsp, hzpr, hspr]
          ring)
        hs₀ hrecovery
  have hA₀base : A₀ (p₀, 0) = L (p₀, 0) := by
    simp [A₀, hz₀, hs₀]
  have hfixed' : ∀ᶠ p in nhds (p₀, 0),
      z p = 0 → s p = 0 → A p = L p := by
    filter_upwards [hfixed] with p hp
    intro hzp hsp
    calc
      A p = A₀ p := hp hzp hsp
      _ = L p := by simp [A₀, hzp, hsp]
  exact ⟨A, B, hALocal, hBLocal, hAbase.trans hA₀base,
    hfixed', hpromote⟩

/-! ## Actual lower and upper root increments -/

/-- Lower root-increment colon, with coefficients locally continuous
on the raw signed source. -/
theorem
    exists_sixNodeSignedEndpointLowerRootIncrement_raw_colon_locallyContinuous_of_analyticSquareMembership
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
    {L d u :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ}
    (hL : AnalyticAt ℝ L 0)
    (hsquare : AnalyticPairSquareMembershipAt
      (fun p ↦
        sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
              lam base gamma beta pivot p -
          sixNodeSignedEndpointLowerRawPrimaryNormal
              lam base gamma beta pivot p * L p)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot) 0)
    (hquotientFace : AnalyticPairIdealMembershipAt
      (sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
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
    (hu : AnalyticAt ℝ u 0)
    (hrecovery : ∀ᶠ p in nhds 0, p.2 ^ 2 = u p * d p) :
    ∃ A B :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ,
      (∀ᶠ p in nhds 0, ContinuousAt A p) ∧
      (∀ᶠ p in nhds 0, ContinuousAt B p) ∧
      A 0 = L 0 ∧
      ∀ᶠ p in nhds 0,
        sixNodeSignedEndpointLowerRootIncrement
            lam base gamma beta pivot
              (sixNodeSignedEndpointLowerRawColonPack p) =
          p.1.2 ^ 2 *
            (sixNodeSignedEndpointLowerRawPrimaryNormal
                lam base gamma beta pivot p * A p +
              d p *
                sixNodeSignedEndpointLowerRawOppositeNormal
                    lam base gamma beta pivot p ^ 2 * B p) := by
  let q := sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
    lam base gamma beta pivot
  let z := sixNodeSignedEndpointLowerRawPrimaryNormal
    lam base gamma beta pivot
  let s := sixNodeSignedEndpointLowerRawOppositeNormal
    lam base gamma beta pivot
  have hzero :
      (0 : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) =
        ((0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ), 0) := by
    ext <;> rfl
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
  obtain ⟨A, B, hALocal, hBLocal, hAbase, hpromote⟩ :=
    exists_locallyContinuous_primary_colon_of_analyticSquareMembership
      hL hz hs hu hnorm₀.1 hnorm₀.2.1
        (by
          rw [← hzero]
          simpa only [q, z, s] using hsquare)
        (by
          rw [← hzero]
          simpa only [q, z] using hquotientFace)
        (by
          rw [← hzero]
          simpa only [z, s] using hcolonCancel)
        hqEven hzEven hsEven hrecovery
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
  refine ⟨A, B, hALocal, hBLocal, hAbase, ?_⟩
  filter_upwards [hpromote, houter'] with p hp hpOuter
  change sixNodeSignedEndpointLowerRootIncrement
      lam base gamma beta pivot
        (sixNodeSignedEndpointLowerRawColonPack p) =
    p.1.2 ^ 2 * q p at hpOuter
  rw [hpOuter, hp]

/-- Reflected upper root-increment colon, with coefficients locally
continuous on the raw signed source. -/
theorem
    exists_sixNodeSignedEndpointUpperRootIncrement_raw_colon_locallyContinuous_of_analyticSquareMembership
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
    {L d u :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ}
    (hL : AnalyticAt ℝ L 0)
    (hsquare : AnalyticPairSquareMembershipAt
      (fun p ↦
        sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
              lam base gamma beta pivot p -
          sixNodeSignedEndpointUpperRawPrimaryNormal
              lam base gamma beta pivot p * L p)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot) 0)
    (hquotientFace : AnalyticPairIdealMembershipAt
      (sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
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
    (hu : AnalyticAt ℝ u 0)
    (hrecovery : ∀ᶠ p in nhds 0, p.2 ^ 2 = u p * d p) :
    ∃ A B :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ,
      (∀ᶠ p in nhds 0, ContinuousAt A p) ∧
      (∀ᶠ p in nhds 0, ContinuousAt B p) ∧
      A 0 = L 0 ∧
      ∀ᶠ p in nhds 0,
        sixNodeSignedEndpointUpperRootIncrement
            lam base gamma beta pivot
              (sixNodeSignedEndpointUpperRawColonPack p) =
          p.1.2 ^ 2 *
            (sixNodeSignedEndpointUpperRawPrimaryNormal
                lam base gamma beta pivot p * A p +
              d p *
                sixNodeSignedEndpointUpperRawOppositeNormal
                    lam base gamma beta pivot p ^ 2 * B p) := by
  let q := sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
    lam base gamma beta pivot
  let z := sixNodeSignedEndpointUpperRawPrimaryNormal
    lam base gamma beta pivot
  let s := sixNodeSignedEndpointUpperRawOppositeNormal
    lam base gamma beta pivot
  have hzero :
      (0 : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) =
        ((0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ), 0) := by
    ext <;> rfl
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
  obtain ⟨A, B, hALocal, hBLocal, hAbase, hpromote⟩ :=
    exists_locallyContinuous_primary_colon_of_analyticSquareMembership
      hL hz hs hu hnorm₀.2.2.1 hnorm₀.2.2.2
        (by
          rw [← hzero]
          simpa only [q, z, s] using hsquare)
        (by
          rw [← hzero]
          simpa only [q, z] using hquotientFace)
        (by
          rw [← hzero]
          simpa only [z, s] using hcolonCancel)
        hqEven hzEven hsEven hrecovery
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
  refine ⟨A, B, hALocal, hBLocal, hAbase, ?_⟩
  filter_upwards [hpromote, houter'] with p hp hpOuter
  change sixNodeSignedEndpointUpperRootIncrement
      lam base gamma beta pivot
        (sixNodeSignedEndpointUpperRawColonPack p) =
    p.1.2 ^ 2 * q p at hpOuter
  rw [hpOuter, hp]

/-- Lower root-increment colon retaining the recovered primary coefficient
on the full common-zero sheet. -/
theorem
    exists_sixNodeSignedEndpointLowerRootIncrement_raw_colon_locallyContinuous_with_fixed_of_analyticSquareMembership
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
    {L d u :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ}
    (hL : AnalyticAt ℝ L 0)
    (hLEven : (fun p :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        L (p.1, -p.2)) =ᶠ[nhds 0] L)
    (hsquare : AnalyticPairSquareMembershipAt
      (fun p ↦
        sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
              lam base gamma beta pivot p -
          sixNodeSignedEndpointLowerRawPrimaryNormal
              lam base gamma beta pivot p * L p)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot) 0)
    (hquotientFace : AnalyticPairIdealMembershipAt
      (sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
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
    (hu : AnalyticAt ℝ u 0)
    (hrecovery : ∀ᶠ p in nhds 0, p.2 ^ 2 = u p * d p) :
    ∃ A B :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ,
      (∀ᶠ p in nhds 0, ContinuousAt A p) ∧
      (∀ᶠ p in nhds 0, ContinuousAt B p) ∧
      A 0 = L 0 ∧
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
              d p *
                sixNodeSignedEndpointLowerRawOppositeNormal
                    lam base gamma beta pivot p ^ 2 * B p) := by
  let q := sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
    lam base gamma beta pivot
  let z := sixNodeSignedEndpointLowerRawPrimaryNormal
    lam base gamma beta pivot
  let s := sixNodeSignedEndpointLowerRawOppositeNormal
    lam base gamma beta pivot
  have hzero :
      (0 : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) =
        ((0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ), 0) := by
    ext <;> rfl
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
  obtain ⟨A, B, hALocal, hBLocal, hAbase, hfixedA, hpromote⟩ :=
    exists_locallyContinuous_primary_colon_of_analyticSquareMembership_with_fixed
      hL hz hs hu hnorm₀.1 hnorm₀.2.1
        (by
          rw [← hzero]
          simpa only [q, z, s] using hsquare)
        (by
          rw [← hzero]
          simpa only [q, z] using hquotientFace)
        (by
          rw [← hzero]
          simpa only [z, s] using hcolonCancel)
        hqEven hzEven hsEven hLEven hrecovery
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
  refine ⟨A, B, hALocal, hBLocal, hAbase, ?_, ?_⟩
  · rw [hzero]
    simpa only [z, s] using hfixedA
  · filter_upwards [hpromote, houter'] with p hp hpOuter
    change sixNodeSignedEndpointLowerRootIncrement
        lam base gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack p) =
      p.1.2 ^ 2 * q p at hpOuter
    rw [hpOuter, hp]

/-- Upper root-increment colon retaining the recovered primary coefficient
on the full common-zero sheet. -/
theorem
    exists_sixNodeSignedEndpointUpperRootIncrement_raw_colon_locallyContinuous_with_fixed_of_analyticSquareMembership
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
    {L d u :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ}
    (hL : AnalyticAt ℝ L 0)
    (hLEven : (fun p :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        L (p.1, -p.2)) =ᶠ[nhds 0] L)
    (hsquare : AnalyticPairSquareMembershipAt
      (fun p ↦
        sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
              lam base gamma beta pivot p -
          sixNodeSignedEndpointUpperRawPrimaryNormal
              lam base gamma beta pivot p * L p)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot) 0)
    (hquotientFace : AnalyticPairIdealMembershipAt
      (sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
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
    (hu : AnalyticAt ℝ u 0)
    (hrecovery : ∀ᶠ p in nhds 0, p.2 ^ 2 = u p * d p) :
    ∃ A B :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ,
      (∀ᶠ p in nhds 0, ContinuousAt A p) ∧
      (∀ᶠ p in nhds 0, ContinuousAt B p) ∧
      A 0 = L 0 ∧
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
              d p *
                sixNodeSignedEndpointUpperRawOppositeNormal
                    lam base gamma beta pivot p ^ 2 * B p) := by
  let q := sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
    lam base gamma beta pivot
  let z := sixNodeSignedEndpointUpperRawPrimaryNormal
    lam base gamma beta pivot
  let s := sixNodeSignedEndpointUpperRawOppositeNormal
    lam base gamma beta pivot
  have hzero :
      (0 : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) =
        ((0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ), 0) := by
    ext <;> rfl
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
  obtain ⟨A, B, hALocal, hBLocal, hAbase, hfixedA, hpromote⟩ :=
    exists_locallyContinuous_primary_colon_of_analyticSquareMembership_with_fixed
      hL hz hs hu hnorm₀.2.2.1 hnorm₀.2.2.2
        (by
          rw [← hzero]
          simpa only [q, z, s] using hsquare)
        (by
          rw [← hzero]
          simpa only [q, z] using hquotientFace)
        (by
          rw [← hzero]
          simpa only [z, s] using hcolonCancel)
        hqEven hzEven hsEven hLEven hrecovery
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
  refine ⟨A, B, hALocal, hBLocal, hAbase, ?_, ?_⟩
  · rw [hzero]
    simpa only [z, s] using hfixedA
  · filter_upwards [hpromote, houter'] with p hp hpOuter
    change sixNodeSignedEndpointUpperRootIncrement
        lam base gamma beta pivot
          (sixNodeSignedEndpointUpperRawColonPack p) =
      p.1.2 ^ 2 * q p at hpOuter
    rw [hpOuter, hp]

end

end ProofProject
