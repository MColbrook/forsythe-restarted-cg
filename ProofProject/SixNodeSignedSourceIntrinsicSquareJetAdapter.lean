module

public import ProofProject.SixNodeSignedSourceAnalyticOuterAdapter

@[expose] public section


/-!
# First derivatives of the signed normal form
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 4000000

/-! ## Base-value-preserving collision promotion -/

/-- Base-value-preserving version of the reflection-invariant collision
promotion.  The existing promotion theorem gives the exact colon form, but
its public conclusion forgets that the promoted primary coefficient is the
original first-jet coefficient on the zero section.  That equality is the
piece needed by the compact signed-family sampler.

The proof repeats only the coefficient symmetrization.  The analytic colon
cancellation and the signed Hadamard/recovery step are still the existing
checked results. -/
theorem
    exists_continuousAt_primary_promotion_of_smooth_face_colon_of_even_jet_with_base
    {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {p₀ : P} {q z s L b d u : P × ℝ → ℝ}
    (hL : ContinuousAt L (p₀, 0))
    (hs : ContinuousAt s (p₀, 0))
    (hu : ContinuousAt u (p₀, 0))
    (hb : AnalyticAt ℝ b (p₀, 0))
    (hjet : ∀ᶠ p in nhds (p₀, 0),
      q p = z p * L p + s p ^ 2 * b p)
    (hcolon : AnalyticPairColonCancellationAt s
      (fun p : P × ℝ ↦ p.2) z (p₀, 0))
    (hface : AnalyticPairIdealMembershipAt
      (s ^ 2 * b) (fun p : P × ℝ ↦ p.2) z (p₀, 0))
    (hqEven : (fun p : P × ℝ ↦ q (p.1, -p.2))
      =ᶠ[nhds (p₀, 0)] q)
    (hzEven : (fun p : P × ℝ ↦ z (p.1, -p.2))
      =ᶠ[nhds (p₀, 0)] z)
    (hsEven : (fun p : P × ℝ ↦ s (p.1, -p.2))
      =ᶠ[nhds (p₀, 0)] s)
    (hs₀ : s (p₀, 0) = 0)
    (hrecovery : ∀ᶠ p in nhds (p₀, 0), p.2 ^ 2 = u p * d p) :
    ∃ A B : P × ℝ → ℝ,
      ContinuousAt A (p₀, 0) ∧ ContinuousAt B (p₀, 0) ∧
      A (p₀, 0) = L (p₀, 0) ∧
      ∀ᶠ p in nhds (p₀, 0),
        q p = z p * A p + d p * s p ^ 2 * B p := by
  let reflect : P × ℝ → P × ℝ := fun p ↦ (p.1, -p.2)
  have hreflect : ContDiff ℝ 2 reflect := by
    dsimp [reflect]
    fun_prop
  have hreflectAnalytic : AnalyticAt ℝ reflect (p₀, 0) := by
    dsimp [reflect]
    exact analyticAt_fst.prod analyticAt_snd.neg
  have hreflect0 : reflect (p₀, 0) = (p₀, 0) := by
    simp [reflect]
  have hreflectT : Tendsto reflect (nhds (p₀, 0)) (nhds (p₀, 0)) := by
    have hc : ContinuousAt reflect (p₀, 0) :=
      hreflect.continuous.continuousAt
    simpa only [hreflect0] using hc.tendsto
  let Lsym := fun p ↦ (L p + L (reflect p)) / 2
  let bsym := fun p ↦ (b p + b (reflect p)) / 2
  have hLReflect : ContinuousAt (fun p ↦ L (reflect p)) (p₀, 0) := by
    have hLAt : ContinuousAt L (reflect (p₀, 0)) := by
      rw [hreflect0]
      exact hL
    exact hLAt.comp_of_eq hreflect.continuous.continuousAt rfl
  have hLsym : ContinuousAt Lsym (p₀, 0) :=
    (hL.add hLReflect).div_const 2
  have hLsym₀ : Lsym (p₀, 0) = L (p₀, 0) := by
    simp [Lsym, reflect]
  have hbReflect : AnalyticAt ℝ (fun p ↦ b (reflect p)) (p₀, 0) := by
    have hbAt : AnalyticAt ℝ b (reflect (p₀, 0)) := by
      rw [hreflect0]
      exact hb
    exact hbAt.comp hreflectAnalytic
  have hbsym : AnalyticAt ℝ bsym (p₀, 0) :=
    (hb.add hbReflect).div_const
  have hjetReflect := hreflectT.eventually hjet
  have hjetSym : ∀ᶠ p in nhds (p₀, 0),
      q p = z p * Lsym p + s p ^ 2 * bsym p := by
    filter_upwards [hjet, hjetReflect, hqEven, hzEven, hsEven] with
        p hp hpReflect hqE hzE hsE
    calc
      q p = (q p + q (reflect p)) / 2 := by
        rw [hqE]
        ring
      _ = ((z p * L p + s p ^ 2 * b p) +
          (z (reflect p) * L (reflect p) +
            s (reflect p) ^ 2 * b (reflect p))) / 2 := by
        rw [hp, hpReflect]
      _ = z p * Lsym p + s p ^ 2 * bsym p := by
        rw [hzE, hsE]
        dsimp [Lsym, bsym]
        ring
  rcases hface with ⟨a, c, ha, hc, hmem⟩
  let asym := fun p ↦ (a p - a (reflect p)) / 2
  let csym := fun p ↦ (c p + c (reflect p)) / 2
  have haReflect : AnalyticAt ℝ (fun p ↦ a (reflect p)) (p₀, 0) := by
    have haAt : AnalyticAt ℝ a (reflect (p₀, 0)) := by
      rw [hreflect0]
      exact ha
    exact haAt.comp hreflectAnalytic
  have hcReflect : AnalyticAt ℝ (fun p ↦ c (reflect p)) (p₀, 0) := by
    have hcAt : AnalyticAt ℝ c (reflect (p₀, 0)) := by
      rw [hreflect0]
      exact hc
    exact hcAt.comp hreflectAnalytic
  have hasym : AnalyticAt ℝ asym (p₀, 0) :=
    (ha.sub haReflect).div_const
  have hcsym : AnalyticAt ℝ csym (p₀, 0) :=
    (hc.add hcReflect).div_const
  have hmemReflect := hreflectT.eventually hmem
  have hfaceSym : AnalyticPairIdealMembershipAt
      (s ^ 2 * bsym) (fun p : P × ℝ ↦ p.2) z (p₀, 0) := by
    refine ⟨asym, csym, hasym, hcsym, ?_⟩
    filter_upwards [hmem, hmemReflect, hzEven, hsEven] with
        p hp hpReflect hzE hsE
    change s p ^ 2 * b p = p.2 * a p + z p * c p at hp
    change s (reflect p) ^ 2 * b (reflect p) =
      (reflect p).2 * a (reflect p) + z (reflect p) * c (reflect p)
        at hpReflect
    calc
      s p ^ 2 * bsym p =
          (s p ^ 2 * b p + s (reflect p) ^ 2 * b (reflect p)) / 2 := by
        rw [hsE]
        dsimp [bsym]
        ring
      _ = ((p.2 * a p + z p * c p) +
          ((reflect p).2 * a (reflect p) +
            z (reflect p) * c (reflect p))) / 2 := by
        rw [hp, hpReflect]
      _ = p.2 * asym p + z p * csym p := by
        rw [hzE]
        dsimp [asym, csym, reflect]
        ring
  have hbsymEven :
      (fun p : P × ℝ ↦ bsym (p.1, -p.2)) =ᶠ[nhds (p₀, 0)] bsym := by
    filter_upwards [] with p
    dsimp [bsym, reflect]
    ring
  have hbsymMem := hcolon bsym hbsym hfaceSym
  obtain ⟨a', c', ha', hc', hmem'⟩ := hbsymMem.toSmoothPairData
  have hmemPoint : ∀ᶠ p in nhds (p₀, 0),
      bsym p = p.2 * a' p + z p * c' p := by
    filter_upwards [hmem'] with p hp
    exact hp
  obtain ⟨C, B, hC, hB, hbPromoted⟩ :=
    exists_continuousAt_even_span_pair_recovery_promotion
      ha' hc'.continuousAt hu hmemPoint hbsymEven hzEven hrecovery
  let A : P × ℝ → ℝ := fun p ↦ Lsym p + s p ^ 2 * C p
  have hA : ContinuousAt A (p₀, 0) :=
    hLsym.add ((hs.pow 2).mul hC)
  have hA₀ : A (p₀, 0) = L (p₀, 0) := by
    rw [show A (p₀, 0) = Lsym (p₀, 0) by simp [A, hs₀]]
    exact hLsym₀
  refine ⟨A, B, hA, hB, hA₀, ?_⟩
  filter_upwards [hjetSym, hbPromoted] with p hpJet hpB
  rw [hpJet, hpB]
  dsimp [A]
  ring

/-- All four raw collision normals vanish at the signed zero section of a
boundary-regular fixed pair.  This elementary identity is kept local to the
base-value adapter. -/
theorem sixNodeSignedEndpointRawMovingNormals_origin_eq_zero
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot 0 = 0 ∧
      sixNodeSignedEndpointLowerRawOppositeNormal
          lam base gamma beta pivot 0 = 0 ∧
      sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot 0 = 0 ∧
      sixNodeSignedEndpointUpperRawOppositeNormal
          lam base gamma beta pivot 0 = 0 := by
  have hK : sixNodeExplicitRecoveredQuadratic lam base =
      (Polynomial.X - Polynomial.C (lam gamma)) *
        (Polynomial.X - Polynomial.C (lam beta)) :=
    sixNodeExplicitRecoveredQuadratic_eq_two_zero_nodes_of_regular
      hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hU : sixNodeExplicitFactorNormal lam base = 0 :=
    sixNodeExplicitFactorNormal_eq_zero_of_fixedSheet_and_rootPair hfixed hK
  have hlowerWeight : sixNodeSignedEndpointWeight base gamma beta pivot
      (sixNodeSignedEndpointLowerRawColonPack
        (0 : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ)) =
      base := by
    change sixNodeSignedEndpointWeight base gamma beta pivot
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) = base
    exact sixNodeSignedEndpointWeight_origin base gamma beta pivot
  have hupperWeight : sixNodeSignedEndpointWeight base gamma beta pivot
      (sixNodeSignedEndpointUpperRawColonPack
        (0 : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ)) =
      base := by
    change sixNodeSignedEndpointWeight base gamma beta pivot
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) = base
    exact sixNodeSignedEndpointWeight_origin base gamma beta pivot
  constructor
  · unfold sixNodeSignedEndpointLowerRawPrimaryNormal
    unfold sixNodeSignedEndpointCurrentLowerMovingNormal
    rw [hlowerWeight, hU]
    simp
  constructor
  · unfold sixNodeSignedEndpointLowerRawOppositeNormal
    unfold sixNodeSignedEndpointCurrentUpperMovingNormal
    rw [hlowerWeight, hU]
    simp
  constructor
  · unfold sixNodeSignedEndpointUpperRawPrimaryNormal
    unfold sixNodeSignedEndpointCurrentUpperMovingNormal
    rw [hupperWeight, hU]
    simp
  · unfold sixNodeSignedEndpointUpperRawOppositeNormal
    unfold sixNodeSignedEndpointCurrentLowerMovingNormal
    rw [hupperWeight, hU]
    simp

/-- The lower analytic outer quotient, promoted through the reduced
collision colon while retaining its primary coefficient at the base. -/
theorem
    exists_sixNodeSignedEndpointLowerActualAnalyticRawOuter_colon_with_base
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
    {L b d u :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ}
    (hL : ContinuousAt L 0)
    (hu : ContinuousAt u 0)
    (hb : AnalyticAt ℝ b 0)
    (hjet : ∀ᶠ p in nhds 0,
      sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
          lam base gamma beta pivot p =
        sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot p * L p +
          sixNodeSignedEndpointLowerRawOppositeNormal
              lam base gamma beta pivot p ^ 2 * b p)
    (hcolonCancel : AnalyticPairColonCancellationAt
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ p.2)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) 0)
    (hface : AnalyticPairIdealMembershipAt
      (sixNodeSignedEndpointLowerRawOppositeNormal
          lam base gamma beta pivot ^ 2 * b)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ p.2)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) 0)
    (hrecovery : ∀ᶠ p in nhds 0, p.2 ^ 2 = u p * d p) :
    ∃ A B :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ,
      ContinuousAt A 0 ∧ ContinuousAt B 0 ∧ A 0 = L 0 ∧
      ∀ᶠ p in nhds 0,
        sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
            lam base gamma beta pivot p =
          sixNodeSignedEndpointLowerRawPrimaryNormal
              lam base gamma beta pivot p * A p +
            d p * sixNodeSignedEndpointLowerRawOppositeNormal
                lam base gamma beta pivot p ^ 2 * B p := by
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
  have hqEven :
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
          lam base gamma beta pivot (p.1, -p.2)) =ᶠ[nhds 0]
        sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
          lam base gamma beta pivot := by
    simpa only [qOuter,
      sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient] using
        hqEvenRaw
  have hzEven :
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot (p.1, -p.2)) =ᶠ[nhds 0]
        sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot := by
    filter_upwards [] with p
    exact sixNodeSignedEndpointLowerRawPrimaryNormal_neg_opposite
      lam base gamma beta pivot p
  have hsEven :
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        sixNodeSignedEndpointLowerRawOppositeNormal
          lam base gamma beta pivot (p.1, -p.2)) =ᶠ[nhds 0]
        sixNodeSignedEndpointLowerRawOppositeNormal
          lam base gamma beta pivot := by
    filter_upwards [] with p
    exact (sixNodeSignedEndpointCurrentMovingNormals_neg_upper
      lam base gamma beta pivot p.1.1 p.1.2 p.2).2
  have hs : ContinuousAt
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot) 0 :=
    (analyticAt_sixNodeSignedEndpointLowerRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).continuousAt
  have hs₀ : sixNodeSignedEndpointLowerRawOppositeNormal
      lam base gamma beta pivot 0 = 0 :=
    (sixNodeSignedEndpointRawMovingNormals_origin_eq_zero
      (pivot := pivot) hlam hdet henergy hfixed hgb
        hbaseGamma hbaseBeta).2.1
  exact
    exists_continuousAt_primary_promotion_of_smooth_face_colon_of_even_jet_with_base
      hL hs hu hb hjet hcolonCancel hface hqEven hzEven hsEven hs₀
        hrecovery

/-- Reflected base-value-preserving promotion for the upper
analytic outer quotient. -/
theorem
    exists_sixNodeSignedEndpointUpperActualAnalyticRawOuter_colon_with_base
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
    {L b d u :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ}
    (hL : ContinuousAt L 0)
    (hu : ContinuousAt u 0)
    (hb : AnalyticAt ℝ b 0)
    (hjet : ∀ᶠ p in nhds 0,
      sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
          lam base gamma beta pivot p =
        sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot p * L p +
          sixNodeSignedEndpointUpperRawOppositeNormal
              lam base gamma beta pivot p ^ 2 * b p)
    (hcolonCancel : AnalyticPairColonCancellationAt
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ p.2)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot) 0)
    (hface : AnalyticPairIdealMembershipAt
      (sixNodeSignedEndpointUpperRawOppositeNormal
          lam base gamma beta pivot ^ 2 * b)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ p.2)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot) 0)
    (hrecovery : ∀ᶠ p in nhds 0, p.2 ^ 2 = u p * d p) :
    ∃ A B :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ,
      ContinuousAt A 0 ∧ ContinuousAt B 0 ∧ A 0 = L 0 ∧
      ∀ᶠ p in nhds 0,
        sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
            lam base gamma beta pivot p =
          sixNodeSignedEndpointUpperRawPrimaryNormal
              lam base gamma beta pivot p * A p +
            d p * sixNodeSignedEndpointUpperRawOppositeNormal
                lam base gamma beta pivot p ^ 2 * B p := by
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
  have hqEven :
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
          lam base gamma beta pivot (p.1, -p.2)) =ᶠ[nhds 0]
        sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
          lam base gamma beta pivot := by
    simpa only [qOuter,
      sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient] using
        hqEvenRaw
  have hzEven :
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot (p.1, -p.2)) =ᶠ[nhds 0]
        sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot := by
    filter_upwards [] with p
    exact sixNodeSignedEndpointUpperRawPrimaryNormal_neg_opposite
      lam base gamma beta pivot p
  have hsEven :
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        sixNodeSignedEndpointUpperRawOppositeNormal
          lam base gamma beta pivot (p.1, -p.2)) =ᶠ[nhds 0]
        sixNodeSignedEndpointUpperRawOppositeNormal
          lam base gamma beta pivot := by
    filter_upwards [] with p
    exact (sixNodeSignedEndpointCurrentMovingNormals_neg_lower
      lam base gamma beta pivot p.1.1 p.2 p.1.2).1
  have hs : ContinuousAt
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot) 0 :=
    (analyticAt_sixNodeSignedEndpointUpperRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).continuousAt
  have hs₀ : sixNodeSignedEndpointUpperRawOppositeNormal
      lam base gamma beta pivot 0 = 0 :=
    (sixNodeSignedEndpointRawMovingNormals_origin_eq_zero
      (pivot := pivot) hlam hdet henergy hfixed hgb
        hbaseGamma hbaseBeta).2.2.2
  exact
    exists_continuousAt_primary_promotion_of_smooth_face_colon_of_even_jet_with_base
      hL hs hu hb hjet hcolonCancel hface hqEven hzEven hsEven hs₀
        hrecovery

/-- Lower actual-source root-increment normal form from an explicit analytic
representative of the intrinsic `(zRho,zSigma)^2` remainder.

`hsquare` is the coefficient form of the square-ideal jet
after the outer-amplitude cancellation. `hquotientFace` is the
actual lower-support fixed-component membership, and `hcolonCancel` is the colon-ideal identity. -/
theorem
    exists_sixNodeSignedEndpointLowerRootIncrement_raw_colon_normalForm_of_intrinsicSquareJet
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
    (hsquare : ∃ a cross b :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ,
      AnalyticAt ℝ a 0 ∧ AnalyticAt ℝ cross 0 ∧
        AnalyticAt ℝ b 0 ∧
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
    (hu : ContinuousAt u 0)
    (hrecovery : ∀ᶠ p in nhds 0, p.2 ^ 2 = u p * d p) :
    ∃ A B :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ,
      ContinuousAt A 0 ∧ ContinuousAt B 0 ∧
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
  obtain ⟨a, cross, b, ha, hcross, hb, hsquare⟩ := hsquare
  let z := sixNodeSignedEndpointLowerRawPrimaryNormal
    lam base gamma beta pivot
  let s := sixNodeSignedEndpointLowerRawOppositeNormal
    lam base gamma beta pivot
  let q := sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
    lam base gamma beta pivot
  let A₀ := fun p ↦ L p + z p * a p + s p * cross p
  have hz : AnalyticAt ℝ z 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
  have hs : AnalyticAt ℝ s 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
  have hA₀ : AnalyticAt ℝ A₀ 0 := by
    exact (hL.add (hz.mul ha)).add (hs.mul hcross)
  have hjet : ∀ᶠ p in nhds 0,
      q p = z p * A₀ p + s p ^ 2 * b p := by
    filter_upwards [hsquare] with p hp
    rw [show q p =
      z p * L p + z p ^ 2 * a p + z p * s p * cross p +
        s p ^ 2 * b p by simpa only [q, z, s] using hp]
    dsimp only [A₀]
    ring
  have hface : AnalyticPairIdealMembershipAt (s ^ 2 * b)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ p.2) z 0 := by
    rcases hquotientFace with ⟨coeffAmp, coeffZ,
      hcoeffAmp, hcoeffZ, hqFace⟩
    refine ⟨coeffAmp, fun p ↦ coeffZ p - A₀ p,
      hcoeffAmp, hcoeffZ.sub hA₀, ?_⟩
    filter_upwards [hqFace, hjet] with p hpFace hpJet
    change s p ^ 2 * b p =
      p.2 * coeffAmp p + z p * (coeffZ p - A₀ p)
    change q p = p.2 * coeffAmp p + z p * coeffZ p at hpFace
    rw [hpFace] at hpJet
    linarith
  obtain ⟨A, B, hA, hB, hAbase, hpromote⟩ :=
    exists_sixNodeSignedEndpointLowerActualAnalyticRawOuter_colon_with_base
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hgp hbaseGamma hbaseBeta horder hA₀.continuousAt hu hb
        (by simpa only [q, z, s] using hjet) hcolonCancel
        (by simpa only [z, s] using hface) hrecovery
  have hnorm₀ := sixNodeSignedEndpointRawMovingNormals_origin_eq_zero
    (pivot := pivot) hlam hdet henergy hfixed hgb hbaseGamma hbaseBeta
  have hA₀base : A₀ 0 = L 0 := by
    simp [A₀, z, s, hnorm₀.1, hnorm₀.2.1]
  have hAbase' : A 0 = L 0 := hAbase.trans hA₀base
  let qOuter :=
    sixNodeSignedEndpointLowerRootIncrementAnalyticQuotientParameterized
      lam base gamma beta pivot
  have houter : ∀ᶠ p in nhds
      (0 : SixNodeSignedEndpointLowerPassive gamma beta × ℝ),
      sixNodeSignedEndpointLowerRootIncrementParameterized
          lam base gamma beta pivot p = p.2 ^ 2 * qOuter p := by
    simpa only [qOuter] using
      eventually_sixNodeSignedEndpointLowerRootIncrement_eq_sq_mul_namedAnalyticQuotient
        (pivot := pivot) hlam hgb hgp hbaseGamma hbaseBeta hdet henergy
          hdetNext henergyNext hfixed horder
  have hpackT : Tendsto
      (sixNodeSignedEndpointLowerRawOuterPack
        (gamma := gamma) (beta := beta))
      (nhds 0) (nhds 0) := by
    have hc : ContinuousAt
        (sixNodeSignedEndpointLowerRawOuterPack
          (gamma := gamma) (beta := beta)) 0 := by
      change ContinuousAt (fun p :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
          ((p.1.1, p.2), p.1.2)) 0
      fun_prop
    exact hc.tendsto
  have houter' := hpackT.eventually houter
  refine ⟨A, B, hA, hB, hAbase', ?_⟩
  filter_upwards [hpromote, houter'] with p hpPromote hpOuter
  change sixNodeSignedEndpointLowerRootIncrement
      lam base gamma beta pivot
        (sixNodeSignedEndpointLowerRawColonPack p) =
    p.1.2 ^ 2 *
      sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
        lam base gamma beta pivot p at hpOuter
  rw [hpOuter, hpPromote]

/-- Reflected upper actual-source form of the same intrinsic square-jet
adapter. -/
theorem
    exists_sixNodeSignedEndpointUpperRootIncrement_raw_colon_normalForm_of_intrinsicSquareJet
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
    (hsquare : ∃ a cross b :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ,
      AnalyticAt ℝ a 0 ∧ AnalyticAt ℝ cross 0 ∧
        AnalyticAt ℝ b 0 ∧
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
    (hu : ContinuousAt u 0)
    (hrecovery : ∀ᶠ p in nhds 0, p.2 ^ 2 = u p * d p) :
    ∃ A B :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ,
      ContinuousAt A 0 ∧ ContinuousAt B 0 ∧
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
  obtain ⟨a, cross, b, ha, hcross, hb, hsquare⟩ := hsquare
  let z := sixNodeSignedEndpointUpperRawPrimaryNormal
    lam base gamma beta pivot
  let s := sixNodeSignedEndpointUpperRawOppositeNormal
    lam base gamma beta pivot
  let q := sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
    lam base gamma beta pivot
  let A₀ := fun p ↦ L p + z p * a p + s p * cross p
  have hz : AnalyticAt ℝ z 0 :=
    analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
  have hs : AnalyticAt ℝ s 0 :=
    analyticAt_sixNodeSignedEndpointUpperRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
  have hA₀ : AnalyticAt ℝ A₀ 0 := by
    exact (hL.add (hz.mul ha)).add (hs.mul hcross)
  have hjet : ∀ᶠ p in nhds 0,
      q p = z p * A₀ p + s p ^ 2 * b p := by
    filter_upwards [hsquare] with p hp
    rw [show q p =
      z p * L p + z p ^ 2 * a p + z p * s p * cross p +
        s p ^ 2 * b p by simpa only [q, z, s] using hp]
    dsimp only [A₀]
    ring
  have hface : AnalyticPairIdealMembershipAt (s ^ 2 * b)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ p.2) z 0 := by
    rcases hquotientFace with ⟨coeffAmp, coeffZ,
      hcoeffAmp, hcoeffZ, hqFace⟩
    refine ⟨coeffAmp, fun p ↦ coeffZ p - A₀ p,
      hcoeffAmp, hcoeffZ.sub hA₀, ?_⟩
    filter_upwards [hqFace, hjet] with p hpFace hpJet
    change s p ^ 2 * b p =
      p.2 * coeffAmp p + z p * (coeffZ p - A₀ p)
    change q p = p.2 * coeffAmp p + z p * coeffZ p at hpFace
    rw [hpFace] at hpJet
    linarith
  obtain ⟨A, B, hA, hB, hAbase, hpromote⟩ :=
    exists_sixNodeSignedEndpointUpperActualAnalyticRawOuter_colon_with_base
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbp hbaseGamma hbaseBeta horder hA₀.continuousAt hu hb
        (by simpa only [q, z, s] using hjet) hcolonCancel
        (by simpa only [z, s] using hface) hrecovery
  have hnorm₀ := sixNodeSignedEndpointRawMovingNormals_origin_eq_zero
    (pivot := pivot) hlam hdet henergy hfixed hgb hbaseGamma hbaseBeta
  have hA₀base : A₀ 0 = L 0 := by
    simp [A₀, z, s, hnorm₀.2.2.1, hnorm₀.2.2.2]
  have hAbase' : A 0 = L 0 := hAbase.trans hA₀base
  let qOuter :=
    sixNodeSignedEndpointUpperRootIncrementAnalyticQuotientParameterized
      lam base gamma beta pivot
  have houter : ∀ᶠ p in nhds
      (0 : SixNodeSignedEndpointUpperPassive gamma beta × ℝ),
      sixNodeSignedEndpointUpperRootIncrementParameterized
          lam base gamma beta pivot p = p.2 ^ 2 * qOuter p := by
    simpa only [qOuter] using
      eventually_sixNodeSignedEndpointUpperRootIncrement_eq_sq_mul_namedAnalyticQuotient
        (pivot := pivot) hlam hgb hbp hbaseGamma hbaseBeta hdet henergy
          hdetNext henergyNext hfixed horder
  have hpackT : Tendsto
      (sixNodeSignedEndpointUpperRawOuterPack
        (gamma := gamma) (beta := beta))
      (nhds 0) (nhds 0) := by
    have hc : ContinuousAt
        (sixNodeSignedEndpointUpperRawOuterPack
          (gamma := gamma) (beta := beta)) 0 := by
      change ContinuousAt (fun p :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
          ((p.1.1, p.2), p.1.2)) 0
      fun_prop
    exact hc.tendsto
  have houter' := hpackT.eventually houter
  refine ⟨A, B, hA, hB, hAbase', ?_⟩
  filter_upwards [hpromote, houter'] with p hpPromote hpOuter
  change sixNodeSignedEndpointUpperRootIncrement
      lam base gamma beta pivot
        (sixNodeSignedEndpointUpperRawColonPack p) =
    p.1.2 ^ 2 *
      sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
        lam base gamma beta pivot p at hpOuter
  rw [hpOuter, hpPromote]

end

end ProofProject
