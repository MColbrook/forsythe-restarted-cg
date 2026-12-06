module

public import ProofProject.RestartFourCurrentExternalScalarJet

@[expose] public section


/-!
# Certified regularity of the current external column

This file discharges the six open regular-locus hypotheses left in the
external-column theorem at every certified critical fixed-sheet
point. Thus the resulting derivative belongs to the exact canonical
two-block return, not only to its unnormalised or decoded model.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

local notation "RestartFourWeight" => (Fin 8 → ℝ)

set_option maxHeartbeats 6000000

/-- The complete regular-locus package along a physical external insertion. -/
structure RestartFourCurrentExternalLineRegularity
    (d : RestartFourAlgebraicData) (q a : ℝ) (g : Fin 2) : Prop where
  momentGram : ∀ᶠ t in nhds (0 : ℝ),
    (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q a +
        t • degreeFourExternalInsertionDirection
          (restartFourEmbeddedWeightP d q a)
          (restartFourSelectedExternalIndex g))).det ≠ 0
  monicZero : ∀ᶠ t in nhds (0 : ℝ),
    (canonicalMonicPolynomial 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q a +
        t • degreeFourExternalInsertionDirection
          (restartFourEmbeddedWeightP d q a)
          (restartFourSelectedExternalIndex g))).eval 0 ≠ 0
  monicEnergy : ∀ᶠ t in nhds (0 : ℝ),
    canonicalMonicEnergy 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q a +
        t • degreeFourExternalInsertionDirection
          (restartFourEmbeddedWeightP d q a)
          (restartFourSelectedExternalIndex g)) ≠ 0
  rawMomentGram : ∀ᶠ t in nhds (0 : ℝ),
    (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (degreeFourUnnormalizedNextWeight (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightP d q a +
          t • degreeFourExternalInsertionDirection
            (restartFourEmbeddedWeightP d q a)
            (restartFourSelectedExternalIndex g)))).det ≠ 0
  firstMomentGram : ∀ᶠ t in nhds (0 : ℝ),
    (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (generalSquaredWeightMap 4 (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightP d q a +
          t • degreeFourExternalInsertionDirection
            (restartFourEmbeddedWeightP d q a)
            (restartFourSelectedExternalIndex g)))).det ≠ 0
  firstMonicZero : ∀ᶠ t in nhds (0 : ℝ),
    (canonicalMonicPolynomial 4 (restartFourSelectedSpectrum d q)
      (generalSquaredWeightMap 4 (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightP d q a +
          t • degreeFourExternalInsertionDirection
            (restartFourEmbeddedWeightP d q a)
            (restartFourSelectedExternalIndex g)))).eval 0 ≠ 0

/-- The specified certificate makes every regular-locus predicate persist
along either external insertion at its critical fixed-sheet weight. -/
theorem restartFourCurrentExternalLineRegularity_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (g : Fin 2) :
    RestartFourCurrentExternalLineRegularity d q (d.alpha q) g := by
  let lam := restartFourSelectedSpectrum d q
  let w := restartFourEmbeddedWeightP d q (d.alpha q)
  let wQ := restartFourEmbeddedWeightQ d q (d.alpha q)
  let z := degreeFourExternalInsertionDirection w
    (restartFourSelectedExternalIndex g)
  let line : ℝ → RestartFourWeight := fun t i ↦ w i + t * z i
  let rawLine : ℝ → RestartFourWeight := fun t ↦
    degreeFourUnnormalizedNextWeight lam (line t)
  let firstLine : ℝ → RestartFourWeight := fun t ↦
    generalSquaredWeightMap 4 lam (line t)
  obtain ⟨hminus, _hplus, hfactor, _halphaMem, _hcritical,
      _hcriticalUnique, _hdenom, _hweights, _hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
      _hderivLower, _hderivUpper⟩ := hd.2.2.2.2.2.1 q hq
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d q) :=
    (hminus.1.comp hcoreIndex).injective
  have hdetP : (finiteMomentGram 4 lam w).det ≠ 0 := by
    simpa only [lam, w] using
      restartFourEmbeddedWeightP_momentGram_det_ne_zero_of_certificate hd hq
  have hdetQ : (finiteMomentGram 4 lam wQ).det ≠ 0 := by
    simpa only [lam, wQ] using
      restartFourEmbeddedWeightQ_momentGram_det_ne_zero_of_certificate hd hq
  have hdetRaw : (finiteMomentGram 4 lam
      (degreeFourUnnormalizedNextWeight lam w)).det ≠ 0 := by
    simpa only [lam, w] using
      restartFourUnnormalizedNextWeightP_momentGram_det_ne_zero_of_certificate
        hd hq
  have hPcanonical :
      canonicalMonicPolynomial 4 lam w = restartFourP := by
    exact (restartFourP_eq_canonicalMonicPolynomial_embeddedWeightP
      hfactor hcore hdetP).symm
  have hzeroP : (canonicalMonicPolynomial 4 lam w).eval 0 ≠ 0 := by
    rw [hPcanonical]
    exact restartFourP_eval_zero_ne
  have hmonicEnergyP : canonicalMonicEnergy 4 lam w = restartFourC := by
    unfold canonicalMonicEnergy
    rw [hPcanonical]
    simpa only [lam, w] using
      restartFourEmbeddedWeightP_monicEnergy_eq_C hfactor hcore
  have hresidualEnergyP : canonicalResidualEnergy 4 lam w ≠ 0 := by
    rw [show canonicalResidualEnergy 4 lam w =
        (restartFourP.eval 0)⁻¹ ^ 2 * restartFourC by
      simpa only [lam, w] using
        restartFourCanonicalResidualEnergy_embeddedWeightP
          hfactor hcore hdetP]
    exact mul_ne_zero
      (pow_ne_zero 2 (inv_ne_zero restartFourP_eval_zero_ne))
      (by norm_num [restartFourC])
  have hfirstBase : firstLine 0 = wQ := by
    change generalSquaredWeightMap 4 lam (line 0) = wQ
    rw [show line 0 = w by
      funext i
      simp [line]]
    simpa only [lam, w, wQ] using
      restartFourSquaredWeightMap_embeddedWeightP_eq_weightQ
        hfactor hcore hdetP restartFourP_eval_zero_ne
  have hQcanonical :
      canonicalMonicPolynomial 4 lam wQ = restartFourQ q := by
    exact (restartFourQ_eq_canonicalMonicPolynomial_embeddedWeightQ
      hfactor hcore hdetQ).symm
  have hzeroQ : (canonicalMonicPolynomial 4 lam wQ).eval 0 ≠ 0 := by
    rw [hQcanonical]
    exact restartFourQ_eval_zero_ne_of_mem hq
  have hline : HasDerivAt line z 0 := by
    apply hasDerivAt_pi.2
    intro i
    simpa [line] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)).const_add (w i)
  have hlineZero : line 0 = w := by
    funext i
    simp [line]
  have hlineEq (t : ℝ) : line t = w + t • z := by
    funext i
    simp [line, smul_eq_mul]
  have hrawLine : HasDerivAt rawLine
      (degreeFourUnnormalizedNextWeightVariation lam w z) 0 := by
    simpa only [rawLine, line] using
      (hasDerivAt_degreeFourUnnormalizedNextWeight_affineLine
        (lam := lam) (w := w) (z := z) hdetP)
  have hrawLineZero : rawLine 0 = degreeFourUnnormalizedNextWeight lam w := by
    change degreeFourUnnormalizedNextWeight lam (line 0) = _
    rw [hlineZero]
  have hfirstAnalytic : AnalyticAt ℝ
      (fun v : RestartFourWeight ↦ generalSquaredWeightMap 4 lam v) w :=
    analyticAt_generalSquaredWeightMap 4 lam hdetP hzeroP
      hresidualEnergyP
  have hfirstLine : HasDerivAt firstLine
      ((fderiv ℝ (fun v : RestartFourWeight ↦
        generalSquaredWeightMap 4 lam v) w) z) 0 := by
    exact hfirstAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hlineZero.symm
  refine
    { momentGram := ?_
      monicZero := ?_
      monicEnergy := ?_
      rawMomentGram := ?_
      firstMomentGram := ?_
      firstMonicZero := ?_ }
  · have hc : ContinuousAt
        (fun t ↦ (finiteMomentGram 4 lam (line t)).det) 0 :=
      (contDiff_finiteMomentGram_det 4 lam).continuous.continuousAt.comp
        hline.continuousAt
    have he := hc.eventually_ne (by simpa only [hlineZero] using hdetP)
    filter_upwards [he] with t ht
    rw [hlineEq] at ht
    simpa only [lam, w, z] using ht
  · have hc : ContinuousAt
        (fun t ↦ (canonicalMonicPolynomial 4 lam (line t)).eval 0) 0 :=
      (analyticAt_canonicalMonicPolynomial_eval 4 lam hdetP 0).continuousAt
        |>.comp_of_eq hline.continuousAt hlineZero
    have he := hc.eventually_ne (by simpa only [hlineZero] using hzeroP)
    filter_upwards [he] with t ht
    rw [hlineEq] at ht
    simpa only [lam, w, z] using ht
  · have hc : ContinuousAt
        (fun t ↦ canonicalMonicEnergy 4 lam (line t)) 0 :=
      (analyticAt_canonicalMonicEnergy 4 lam hdetP).continuousAt
        |>.comp_of_eq hline.continuousAt hlineZero
    have hbase : canonicalMonicEnergy 4 lam (line 0) ≠ 0 := by
      rw [hlineZero, hmonicEnergyP]
      norm_num [restartFourC]
    have he := hc.eventually_ne hbase
    filter_upwards [he] with t ht
    rw [hlineEq] at ht
    simpa only [lam, w, z] using ht
  · have hc : ContinuousAt
        (fun t ↦ (finiteMomentGram 4 lam (rawLine t)).det) 0 :=
      (contDiff_finiteMomentGram_det 4 lam).continuous.continuousAt.comp
        hrawLine.continuousAt
    have hbase : (finiteMomentGram 4 lam (rawLine 0)).det ≠ 0 := by
      rw [hrawLineZero]
      exact hdetRaw
    have he := hc.eventually_ne hbase
    filter_upwards [he] with t ht
    change (finiteMomentGram 4 lam
      (degreeFourUnnormalizedNextWeight lam (line t))).det ≠ 0 at ht
    rw [hlineEq] at ht
    simpa only [lam, w, z] using ht
  · have hc : ContinuousAt
        (fun t ↦ (finiteMomentGram 4 lam (firstLine t)).det) 0 :=
      (contDiff_finiteMomentGram_det 4 lam).continuous.continuousAt.comp
        hfirstLine.continuousAt
    have hbase : (finiteMomentGram 4 lam (firstLine 0)).det ≠ 0 := by
      rw [hfirstBase]
      exact hdetQ
    have he := hc.eventually_ne hbase
    filter_upwards [he] with t ht
    change (finiteMomentGram 4 lam
      (generalSquaredWeightMap 4 lam (line t))).det ≠ 0 at ht
    rw [hlineEq] at ht
    simpa only [lam, w, z] using ht
  · have hc : ContinuousAt
        (fun t ↦
          (canonicalMonicPolynomial 4 lam (firstLine t)).eval 0) 0 :=
      (analyticAt_canonicalMonicPolynomial_eval 4 lam hdetQ 0).continuousAt
        |>.comp_of_eq hfirstLine.continuousAt hfirstBase
    have hbase :
        (canonicalMonicPolynomial 4 lam (firstLine 0)).eval 0 ≠ 0 := by
      rw [hfirstBase]
      exact hzeroQ
    have he := hc.eventually_ne hbase
    filter_upwards [he] with t ht
    change (canonicalMonicPolynomial 4 lam
      (generalSquaredWeightMap 4 lam (line t))).eval 0 ≠ 0 at ht
    rw [hlineEq] at ht
    simpa only [lam, w, z] using ht

/-- Certificate-specialised external jet of the current return. -/
theorem hasDerivAt_restartFourCurrentCertifiedIntrinsicScalarReturn_external
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (g : Fin 2) :
    ∃ da : ℝ,
      HasDerivAt
        (fun t ↦ restartFourCurrentCertifiedIntrinsicScalarReturn d hd d.qStar
          (restartFourCurrentExternalScalarStateCurve
            d d.qStar (d.alpha d.qStar) g t))
        ![da,
          restartFourNormalCoeff d d.qStar (d.alpha d.qStar) g,
          d.tangent d.qStar (d.alpha d.qStar) g 0,
          d.tangent d.qStar (d.alpha d.qStar) g 1,
          d.tangent d.qStar (d.alpha d.qStar) g 2,
          if (0 : Fin 2) = g then 1 else 0,
          if (1 : Fin 2) = g then 1 else 0] 0 := by
  let q := d.qStar
  have hq : q ∈ restartFourQInterval := by
    simpa only [q] using hd.2.2.2.2.2.2.1
  obtain ⟨hminus, hplus, hfactor, halphaMem, _hcritical,
      _hcriticalUnique, hdenom, _hweights, _hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
      _hderivLower, _hderivUpper⟩ := hd.2.2.2.2.2.1 q hq
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d q) :=
    (hminus.1.comp hcoreIndex).injective
  have hdetP :=
    restartFourEmbeddedWeightP_momentGram_det_ne_zero_of_certificate hd hq
  have hdetQ :=
    restartFourEmbeddedWeightQ_momentGram_det_ne_zero_of_certificate hd hq
  have hdetRaw :=
    restartFourUnnormalizedNextWeightP_momentGram_det_ne_zero_of_certificate
      hd hq
  have hdetCoreQ := restartFourWeightQ_momentGram_det_ne_zero_of_certificate
    hd hq
  have hsource := restartFourPhaseCoordinateJointBase_mem_source hd
  have hregular := restartFourCurrentExternalLineRegularity_of_certificate
    hd hq g
  have hdata := hdenom (d.alpha q) halphaMem g
  simpa only [q] using
    hasDerivAt_restartFourCurrentCertifiedIntrinsicScalarReturn_external_of_regular
      hd hplus hfactor hcore hdetP hdetQ hdetRaw hdetCoreQ hsource
      hdata.2.1 hdata.2.2.1
      (restartFourCoreRoot_ne_alpha_of_certificate hd hq)
      hdata.2.2.2 hregular.momentGram hregular.monicZero
      hregular.monicEnergy hregular.rawMomentGram hregular.firstMomentGram
      hregular.firstMonicZero

end

end ProofProject
