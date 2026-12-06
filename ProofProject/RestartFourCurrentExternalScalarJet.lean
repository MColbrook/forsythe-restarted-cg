module

public import ProofProject.RestartFourCurrentExternalLogColumns
public import ProofProject.RestartFourCurrentIntrinsicPureNormalJet

@[expose] public section


/-!
# The external column in the current scalar chart

The Uvarov calculations already identify the returned core coefficient
column and the two returned external weights. This file combines those
pieces through the current decoder. In particular, it proves that
the weight-two source coefficients in two-restart expansion are `restartFourNormalCoeff` and `d.tangent`, rather than merely auxiliary
coefficients of an unnormalised model.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourWeight" => (Fin 8 → ℝ)

set_option maxHeartbeats 6000000

/-- Along a regular fixed-sheet external insertion, normalising the full
returned weight and then restricting/renormalising its core agrees locally
with the returned-core curve used in the Uvarov calculation. -/
theorem eventually_restartFourIntrinsicNormalizeCoreWeight_externalReturnedCurve
    {d : RestartFourAlgebraicData} {q a : ℝ} {g : Fin 2}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetP : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q a)).det ≠ 0)
    (hdetQ : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightQ d q a)).det ≠ 0)
    (hdetRaw : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (degreeFourUnnormalizedNextWeight
        (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightP d q a))).det ≠ 0) :
    (fun t ↦ restartFourIntrinsicNormalizeCoreWeight
      (restartFourExternalNormalizedReturnedWeightCurve d q a g t)) =ᶠ[
        nhds 0]
      restartFourExternalNormalizedReturnedCoreCurve d q a g := by
  let lam := restartFourSelectedSpectrum d q
  let w := restartFourEmbeddedWeightP d q a
  let z := degreeFourExternalInsertionDirection w
    (restartFourSelectedExternalIndex g)
  let raw := degreeFourUnnormalizedNextWeight lam w
  let zraw := degreeFourUnnormalizedNextWeightVariation lam w z
  let P := canonicalMonicPolynomial 4 lam w
  let p := degreeFourMonicVariation lam w z
  let Q := canonicalMonicPolynomial 4 lam raw
  let qJet := degreeFourMonicVariation lam raw zraw
  let dshape : Fin 8 → ℝ := fun i ↦
    z i * (P.eval (lam i) * Q.eval (lam i)) ^ 2 +
      2 * w i * (P.eval (lam i) * Q.eval (lam i)) *
        (p.eval (lam i) * Q.eval (lam i) +
          P.eval (lam i) * qJet.eval (lam i))
  have hshape : HasDerivAt
      (restartFourExternalReturnedShape d q a g) dshape 0 := by
    change HasDerivAt
      (fun s ↦ degreeFourUnnormalizedReturnShape
        (restartFourSelectedSpectrum d q)
        (fun i ↦ restartFourEmbeddedWeightP d q a i +
          s * degreeFourExternalInsertionDirection
            (restartFourEmbeddedWeightP d q a)
            (restartFourSelectedExternalIndex g) i)) dshape 0
    simpa only [lam, w, z, raw, zraw, P, p, Q, qJet, dshape] using
      (hasDerivAt_degreeFourUnnormalizedReturnShape_affineLine
        (lam := lam) (w := w) (z := z) hdetP hdetRaw)
  have hfullContinuous : ContinuousAt
      (fun t ↦ ∑ i, restartFourExternalReturnedShape d q a g t i) 0 := by
    have hcoord (i : Fin 8) : ContinuousAt
        (fun t ↦ restartFourExternalReturnedShape d q a g t i) 0 := by
      exact ((ContinuousLinearMap.proj (R := ℝ) i).continuous.continuousAt.comp
        hshape.continuousAt)
    fun_prop
  have hcoreContinuous : ContinuousAt
      (fun t ↦ ∑ i : Fin 6,
        restartFourExternalReturnedShape d q a g t (Fin.castAdd 2 i)) 0 := by
    have hcoord (i : Fin 6) : ContinuousAt
        (fun t ↦ restartFourExternalReturnedShape d q a g t
          (Fin.castAdd 2 i)) 0 := by
      exact ((ContinuousLinearMap.proj (R := ℝ) (Fin.castAdd 2 i)
        ).continuous.continuousAt.comp hshape.continuousAt)
    fun_prop
  have hfullZero :
      (∑ i, restartFourExternalReturnedShape d q a g 0 i) =
        restartFourC ^ 2 :=
    restartFourExternalReturnedShape_sum_zero_of_regular
      (g := g) hfactor hcore hdetP hdetQ hdetRaw
  have hcoreZero :
      (∑ i : Fin 6,
        restartFourExternalReturnedShape d q a g 0 (Fin.castAdd 2 i)) =
        restartFourC ^ 2 := by
    rw [restartFourExternalReturnedShape_zero_of_regular
      (g := g) hfactor hcore hdetP hdetQ hdetRaw]
    rw [← Finset.sum_mul]
    have hrestrict :
        (fun i : Fin 6 ↦
          restartFourEmbeddedWeightP d q a (Fin.castAdd 2 i)) =
          restartFourWeightP d q a := by
      funext i
      fin_cases i <;> rfl
    rw [hrestrict]
    have hsum : ∑ i : Fin 6, restartFourWeightP d q a i = 1 :=
      restartFourWeightP_sum_eq_one hcore
    rw [hsum, one_mul]
  have efull : ∀ᶠ t in nhds (0 : ℝ),
      (∑ i, restartFourExternalReturnedShape d q a g t i) ≠ 0 := by
    apply hfullContinuous.eventually_ne
    rw [hfullZero]
    norm_num [restartFourC]
  have ecore : ∀ᶠ t in nhds (0 : ℝ),
      (∑ i : Fin 6,
        restartFourExternalReturnedShape d q a g t (Fin.castAdd 2 i)) ≠ 0 := by
    apply hcoreContinuous.eventually_ne
    rw [hcoreZero]
    norm_num [restartFourC]
  filter_upwards [efull, ecore] with t htfull htcore
  exact restartFourIntrinsicNormalizeCoreWeight_externalReturnedCurve
    htfull htcore

/-- The current scalar decoder has exactly the displayed external source column. The recovery-coordinate derivative is retained as
an existential scalar because its `E_g` term has weighted order two and
therefore belongs to `R_a`; the normal, tangent, and external coordinates
are the theorem-bearing entries of the leading field. -/
theorem hasDerivAt_restartFourCurrentIntrinsicScalarWeightToChart_external
    {d : RestartFourAlgebraicData} {q a : ℝ} {g : Fin 2}
    (hplus : IsOrderedEightRootFactorization
      (restartFourFplus q) (d.plusRoots q))
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetP : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q a)).det ≠ 0)
    (hdetQ : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightQ d q a)).det ≠ 0)
    (hdetRaw : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (degreeFourUnnormalizedNextWeight
        (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightP d q a))).det ≠ 0)
    (hPa : restartFourP.eval a ≠ 0)
    (hQa : (restartFourQ q).eval a ≠ 0)
    (hxa : ∀ i : Fin 6, restartFourCoreRoot d q i ≠ a)
    (hconstruction : IsRestartFourTangentConstruction d q a g) :
    ∃ da : ℝ,
      HasDerivAt
        (fun t ↦ restartFourCurrentIntrinsicScalarWeightToChart d q
          (restartFourExternalNormalizedReturnedWeightCurve d q a g t))
        ![da,
          restartFourNormalCoeff d q a g,
          d.tangent q a g 0,
          d.tangent q a g 1,
          d.tangent q a g 2,
          if (0 : Fin 2) = g then 1 else 0,
          if (1 : Fin 2) = g then 1 else 0] 0 := by
  obtain ⟨v, hv, hphaseSnd⟩ :=
    restartFourExternalReturnedPhaseCoordinateJet
      (g := g) hfactor hcore hdetP hdetQ hdetRaw hPa hQa hxa hplus
        hconstruction
  let c₀ := restartFourPhaseCoefficientBase a
  let phase := restartFourPhaseCoordinateMap d q
  let target := (fderiv ℝ phase c₀) v
  have hdetCoreQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0 := by
    rw [← restartFour_finiteMomentGram_embedCoreWeight]
    have hembed : restartFourEmbedCoreWeight (restartFourWeightQ d q a) =
        restartFourEmbeddedWeightQ d q a := by
      funext i
      fin_cases i <;> rfl
    rw [hembed]
    exact hdetQ
  have hcurveZero :
      restartFourExternalReturnedCoreCoefficientCurve d q a g 0 = c₀ := by
    simpa only [c₀] using
      restartFourExternalReturnedCoreCoefficientCurve_zero_of_regular
        (g := g) hfactor hcore hdetP hdetQ hdetRaw
  have hphase : HasDerivAt
      (fun t ↦ phase
        (restartFourExternalReturnedCoreCoefficientCurve d q a g t))
      target 0 := by
    have hanalytic : AnalyticAt ℝ phase c₀ := by
      simpa only [phase, c₀] using
        restartFourPhaseCoordinateMap_analyticAt_base
          (d := d) (q := q) (a := a) hfactor hcore hdetCoreQ
    exact hanalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hv hcurveZero.symm
  have hnormalization :=
    eventually_restartFourIntrinsicNormalizeCoreWeight_externalReturnedCurve
      (g := g) hfactor hcore hdetP hdetQ hdetRaw
  let packed : ℝ → RestartFourState := fun t ↦
    restartFourIntrinsicStateOfPhaseExternal
      (phase (restartFourExternalReturnedCoreCoefficientCurve d q a g t))
      ![restartFourExternalNormalizedReturnedWeightCurve d q a g t 6,
        restartFourExternalNormalizedReturnedWeightCurve d q a g t 7]
  let returned : RestartFourState :=
    ![target.1,
      restartFourNormalCoeff d q a g,
      d.tangent q a g 0,
      d.tangent q a g 1,
      d.tangent q a g 2,
      if (0 : Fin 2) = g then 1 else 0,
      if (1 : Fin 2) = g then 1 else 0]
  have htargetFst :
      (ContinuousLinearMap.fst ℝ ℝ (Fin 4 → ℝ)) target = target.1 := by
    rfl
  have htargetSnd :
      (ContinuousLinearMap.snd ℝ ℝ (Fin 4 → ℝ)) target = target.2 := by
    rfl
  have hpacked : HasDerivAt packed returned 0 := by
    apply hasDerivAt_pi.2
    intro i
    fin_cases i
    · have ht := (hasFDerivAt_fst (p :=
          phase (restartFourExternalReturnedCoreCoefficientCurve d q a g 0))
          ).comp_hasDerivAt 0 hphase
      have ht' : HasDerivAt
          (fun t ↦
            (phase (restartFourExternalReturnedCoreCoefficientCurve
              d q a g t)).1) target.1 0 := by
        rw [htargetFst] at ht
        exact ht
      simpa [packed, returned,
        restartFourIntrinsicStateOfPhaseExternal] using ht'
    · have ht := hasDerivAt_pi.1
          ((hasFDerivAt_snd (p :=
            phase (restartFourExternalReturnedCoreCoefficientCurve
              d q a g 0))).comp_hasDerivAt 0 hphase) 0
      rw [htargetSnd] at ht
      have ht' := ht.congr_deriv (by
        simpa only [target] using congrFun hphaseSnd 0)
      simpa [packed, returned,
        restartFourIntrinsicStateOfPhaseExternal] using ht'
    · have ht := hasDerivAt_pi.1
          ((hasFDerivAt_snd (p :=
            phase (restartFourExternalReturnedCoreCoefficientCurve
              d q a g 0))).comp_hasDerivAt 0 hphase) 1
      rw [htargetSnd] at ht
      have ht' := ht.congr_deriv (by
        simpa only [target] using congrFun hphaseSnd 1)
      simpa [packed, returned,
        restartFourIntrinsicStateOfPhaseExternal] using ht'
    · have ht := hasDerivAt_pi.1
          ((hasFDerivAt_snd (p :=
            phase (restartFourExternalReturnedCoreCoefficientCurve
              d q a g 0))).comp_hasDerivAt 0 hphase) 2
      rw [htargetSnd] at ht
      have ht' := ht.congr_deriv (by
        simpa only [target] using congrFun hphaseSnd 2)
      simpa [packed, returned,
        restartFourIntrinsicStateOfPhaseExternal] using ht'
    · have ht := hasDerivAt_pi.1
          ((hasFDerivAt_snd (p :=
            phase (restartFourExternalReturnedCoreCoefficientCurve
              d q a g 0))).comp_hasDerivAt 0 hphase) 3
      rw [htargetSnd] at ht
      have ht' := ht.congr_deriv (by
        simpa only [target] using congrFun hphaseSnd 3)
      simpa [packed, returned,
        restartFourIntrinsicStateOfPhaseExternal] using ht'
    · simpa [packed, returned, restartFourIntrinsicStateOfPhaseExternal,
        restartFourSelectedExternalIndex] using
        (hasDerivAt_restartFourExternalNormalizedReturnedWeightCurve_external
          (d := d) (q := q) (a := a) (g := g) (k := (0 : Fin 2))
          hplus hfactor hcore hdetP hdetQ hdetRaw)
    · simpa [packed, returned, restartFourIntrinsicStateOfPhaseExternal,
        restartFourSelectedExternalIndex] using
        (hasDerivAt_restartFourExternalNormalizedReturnedWeightCurve_external
          (d := d) (q := q) (a := a) (g := g) (k := (1 : Fin 2))
          hplus hfactor hcore hdetP hdetQ hdetRaw)
  have hdecoder :
      (fun t ↦ restartFourCurrentIntrinsicScalarWeightToChart d q
        (restartFourExternalNormalizedReturnedWeightCurve d q a g t)) =ᶠ[
          nhds 0]
        fun t ↦ restartFourCurrentIntrinsicRawToScalarState d q (packed t) := by
    filter_upwards [hnormalization] with t ht
    simp only [restartFourCurrentIntrinsicScalarWeightToChart,
      restartFourCurrentIntrinsicWeightToChart,
      restartFourCurrentIntrinsicCoreWeightToChart, packed]
    rw [ht]
    rfl
  have htranslated : HasDerivAt
      (fun t ↦ restartFourCurrentIntrinsicRawToScalarState d q (packed t))
      returned 0 :=
    hasDerivAt_restartFourCurrentIntrinsicRawToScalarState
      hpacked (by rfl)
  refine ⟨target.1, ?_⟩
  simpa only [returned] using
    htranslated.congr_of_eventuallyEq hdecoder

/-- The same external column for the current two-block return. The
six eventual hypotheses are precisely the open regular-locus conditions in
the exact two-block normalization theorem; no differentiability assumption
on the return is added. -/
theorem hasDerivAt_restartFourCurrentCertifiedIntrinsicScalarReturn_external_of_regular
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q a : ℝ} {g : Fin 2}
    (hplus : IsOrderedEightRootFactorization
      (restartFourFplus q) (d.plusRoots q))
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetP : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q a)).det ≠ 0)
    (hdetQ : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightQ d q a)).det ≠ 0)
    (hdetRaw : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (degreeFourUnnormalizedNextWeight
        (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightP d q a))).det ≠ 0)
    (hdetCoreQ : (finiteMomentGram 4 (restartFourCoreRoot d q)
      (restartFourWeightQ d q a)).det ≠ 0)
    (hsource : (q, restartFourPhaseCoefficientBase a) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).source)
    (hPa : restartFourP.eval a ≠ 0)
    (hQa : (restartFourQ q).eval a ≠ 0)
    (hxa : ∀ i : Fin 6, restartFourCoreRoot d q i ≠ a)
    (hconstruction : IsRestartFourTangentConstruction d q a g)
    (hdet : ∀ᶠ t in nhds (0 : ℝ),
      (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightP d q a +
          t • degreeFourExternalInsertionDirection
            (restartFourEmbeddedWeightP d q a)
            (restartFourSelectedExternalIndex g))).det ≠ 0)
    (hzero : ∀ᶠ t in nhds (0 : ℝ),
      (canonicalMonicPolynomial 4 (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightP d q a +
          t • degreeFourExternalInsertionDirection
            (restartFourEmbeddedWeightP d q a)
            (restartFourSelectedExternalIndex g))).eval 0 ≠ 0)
    (henergy : ∀ᶠ t in nhds (0 : ℝ),
      canonicalMonicEnergy 4 (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightP d q a +
          t • degreeFourExternalInsertionDirection
            (restartFourEmbeddedWeightP d q a)
            (restartFourSelectedExternalIndex g)) ≠ 0)
    (hdetRaw' : ∀ᶠ t in nhds (0 : ℝ),
      (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
        (degreeFourUnnormalizedNextWeight (restartFourSelectedSpectrum d q)
          (restartFourEmbeddedWeightP d q a +
            t • degreeFourExternalInsertionDirection
              (restartFourEmbeddedWeightP d q a)
              (restartFourSelectedExternalIndex g)))).det ≠ 0)
    (hdetFirst : ∀ᶠ t in nhds (0 : ℝ),
      (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
        (generalSquaredWeightMap 4 (restartFourSelectedSpectrum d q)
          (restartFourEmbeddedWeightP d q a +
            t • degreeFourExternalInsertionDirection
              (restartFourEmbeddedWeightP d q a)
              (restartFourSelectedExternalIndex g)))).det ≠ 0)
    (hzeroFirst : ∀ᶠ t in nhds (0 : ℝ),
      (canonicalMonicPolynomial 4 (restartFourSelectedSpectrum d q)
        (generalSquaredWeightMap 4 (restartFourSelectedSpectrum d q)
          (restartFourEmbeddedWeightP d q a +
            t • degreeFourExternalInsertionDirection
              (restartFourEmbeddedWeightP d q a)
              (restartFourSelectedExternalIndex g)))).eval 0 ≠ 0) :
    ∃ da : ℝ,
      HasDerivAt
        (fun t ↦ restartFourCurrentCertifiedIntrinsicScalarReturn
          d hd q (restartFourCurrentExternalScalarStateCurve d q a g t))
        ![da,
          restartFourNormalCoeff d q a g,
          d.tangent q a g 0,
          d.tangent q a g 1,
          d.tangent q a g 2,
          if (0 : Fin 2) = g then 1 else 0,
          if (1 : Fin 2) = g then 1 else 0] 0 := by
  obtain ⟨da, hdecoder⟩ :=
    hasDerivAt_restartFourCurrentIntrinsicScalarWeightToChart_external
      (g := g) hplus hfactor hcore hdetP hdetQ hdetRaw hPa hQa hxa
        hconstruction
  have heq := eventually_restartFourCurrentCertifiedIntrinsicScalarReturn_external
    hd hfactor hcore hdetCoreQ hsource hdet hzero henergy hdetRaw'
      hdetFirst hzeroFirst
  exact ⟨da, hdecoder.congr_of_eventuallyEq heq⟩

end

end ProofProject
