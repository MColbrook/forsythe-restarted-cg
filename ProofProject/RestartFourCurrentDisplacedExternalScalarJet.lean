module

public import ProofProject.RestartFourCurrentExternalScalarJetCertified
public import ProofProject.RestartFourCurrentFixedSheetNormalJet

@[expose] public section


/-!
# The physical external columns on the displaced fixed sheet

The local inverse used by the current scalar chart is selected at the
certified Hopf point, but its source is open. Consequently the two external columns persist simultaneously along the nearby fixed sheet
`a = alpha(q)`. This is the parameter-uniform form needed by the weighted
Taylor expansion at the post-Hopf parameter.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourWeight" => (Fin 8 → ℝ)

/-- The six one-dimensional regular-locus conditions used by the external column only require the three nonzero moment determinants at the
fixed-sheet point. This version leaves both `q` and `a` free, so it can be
used on the two-dimensional collar selected by the post-Hopf construction. -/
theorem restartFourCurrentExternalLineRegularity_of_fixedSheetRegular
    {d : RestartFourAlgebraicData} {q a : ℝ} (g : Fin 2)
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetP : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q a)).det ≠ 0)
    (hdetQ : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightQ d q a)).det ≠ 0)
    (hdetRaw : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (degreeFourUnnormalizedNextWeight (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightP d q a))).det ≠ 0)
    (hzeroQ : (restartFourQ q).eval 0 ≠ 0) :
    RestartFourCurrentExternalLineRegularity d q a g := by
  let lam := restartFourSelectedSpectrum d q
  let w := restartFourEmbeddedWeightP d q a
  let wQ := restartFourEmbeddedWeightQ d q a
  let z := degreeFourExternalInsertionDirection w
    (restartFourSelectedExternalIndex g)
  let line : ℝ → RestartFourWeight := fun t i ↦ w i + t * z i
  let rawLine : ℝ → RestartFourWeight := fun t ↦
    degreeFourUnnormalizedNextWeight lam (line t)
  let firstLine : ℝ → RestartFourWeight := fun t ↦
    generalSquaredWeightMap 4 lam (line t)
  have hPcanonical : canonicalMonicPolynomial 4 lam w = restartFourP := by
    exact (restartFourP_eq_canonicalMonicPolynomial_embeddedWeightP
      hfactor hcore (by simpa only [lam, w] using hdetP)).symm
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
        restartFourCanonicalResidualEnergy_embeddedWeightP hfactor hcore hdetP]
    exact mul_ne_zero
      (pow_ne_zero 2 (inv_ne_zero restartFourP_eval_zero_ne))
      (by norm_num [restartFourC])
  have hfirstBase : firstLine 0 = wQ := by
    change generalSquaredWeightMap 4 lam (line 0) = wQ
    rw [show line 0 = w by funext i; simp [line]]
    simpa only [lam, w, wQ] using
      restartFourSquaredWeightMap_embeddedWeightP_eq_weightQ
        hfactor hcore hdetP restartFourP_eval_zero_ne
  have hQcanonical :
      canonicalMonicPolynomial 4 lam wQ = restartFourQ q := by
    exact (restartFourQ_eq_canonicalMonicPolynomial_embeddedWeightQ
      hfactor hcore (by simpa only [lam, wQ] using hdetQ)).symm
  have hzeroQ' : (canonicalMonicPolynomial 4 lam wQ).eval 0 ≠ 0 := by
    rw [hQcanonical]
    exact hzeroQ
  have hline : HasDerivAt line z 0 := by
    apply hasDerivAt_pi.2
    intro i
    simpa [line] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)).const_add (w i)
  have hlineZero : line 0 = w := by funext i; simp [line]
  have hlineEq (t : ℝ) : line t = w + t • z := by
    funext i
    simp [line, smul_eq_mul]
  have hrawLine : HasDerivAt rawLine
      (degreeFourUnnormalizedNextWeightVariation lam w z) 0 := by
    simpa only [rawLine, line] using
      (hasDerivAt_degreeFourUnnormalizedNextWeight_affineLine
        (lam := lam) (w := w) (z := z)
        (by simpa only [lam, w] using hdetP))
  have hrawLineZero : rawLine 0 = degreeFourUnnormalizedNextWeight lam w := by
    change degreeFourUnnormalizedNextWeight lam (line 0) = _
    rw [hlineZero]
  have hfirstAnalytic : AnalyticAt ℝ
      (fun v : RestartFourWeight ↦ generalSquaredWeightMap 4 lam v) w :=
    analyticAt_generalSquaredWeightMap 4 lam
      (by simpa only [lam, w] using hdetP) hzeroP hresidualEnergyP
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
    filter_upwards [hc.eventually_ne (by simpa only [hlineZero, lam, w]
        using hdetP)] with t ht
    rw [hlineEq] at ht
    simpa only [lam, w, z] using ht
  · have hc : ContinuousAt
        (fun t ↦ (canonicalMonicPolynomial 4 lam (line t)).eval 0) 0 :=
      (analyticAt_canonicalMonicPolynomial_eval 4 lam
        (by simpa only [lam, w] using hdetP) 0).continuousAt
        |>.comp_of_eq hline.continuousAt hlineZero
    filter_upwards [hc.eventually_ne (by simpa only [hlineZero] using hzeroP)]
      with t ht
    rw [hlineEq] at ht
    simpa only [lam, w, z] using ht
  · have hc : ContinuousAt (fun t ↦ canonicalMonicEnergy 4 lam (line t)) 0 :=
      (analyticAt_canonicalMonicEnergy 4 lam
        (by simpa only [lam, w] using hdetP)).continuousAt
        |>.comp_of_eq hline.continuousAt hlineZero
    have hbase : canonicalMonicEnergy 4 lam (line 0) ≠ 0 := by
      rw [hlineZero, hmonicEnergyP]
      norm_num [restartFourC]
    filter_upwards [hc.eventually_ne hbase] with t ht
    rw [hlineEq] at ht
    simpa only [lam, w, z] using ht
  · have hc : ContinuousAt
        (fun t ↦ (finiteMomentGram 4 lam (rawLine t)).det) 0 :=
      (contDiff_finiteMomentGram_det 4 lam).continuous.continuousAt.comp
        hrawLine.continuousAt
    have hbase : (finiteMomentGram 4 lam (rawLine 0)).det ≠ 0 := by
      rw [hrawLineZero]
      simpa only [lam, w] using hdetRaw
    filter_upwards [hc.eventually_ne hbase] with t ht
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
      simpa only [lam, wQ] using hdetQ
    filter_upwards [hc.eventually_ne hbase] with t ht
    change (finiteMomentGram 4 lam
      (generalSquaredWeightMap 4 lam (line t))).det ≠ 0 at ht
    rw [hlineEq] at ht
    simpa only [lam, w, z] using ht
  · have hc : ContinuousAt
        (fun t ↦ (canonicalMonicPolynomial 4 lam (firstLine t)).eval 0) 0 :=
      (analyticAt_canonicalMonicPolynomial_eval 4 lam
        (by simpa only [lam, wQ] using hdetQ) 0).continuousAt
        |>.comp_of_eq hfirstLine.continuousAt hfirstBase
    have hbase :
        (canonicalMonicPolynomial 4 lam (firstLine 0)).eval 0 ≠ 0 := by
      rw [hfirstBase]
      exact hzeroQ'
    filter_upwards [hc.eventually_ne hbase] with t ht
    change (canonicalMonicPolynomial 4 lam
      (generalSquaredWeightMap 4 lam (line t))).eval 0 ≠ 0 at ht
    rw [hlineEq] at ht
    simpa only [lam, w, z] using ht

/-- The fixed-sheet graph enters the source of the selected joint phase
chart for every sufficiently nearby parameter. -/
theorem restartFourCurrentAlphaCoefficientPoint_eventually_mem_source
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ q in nhds d.qStar,
      (q, restartFourPhaseCoefficientBase (d.alpha q)) ∈
        (restartFourPhaseCoordinateJointHomeomorph hd).source := by
  have hd' := hd
  obtain ⟨_hminusAnalytic, _hplusAnalytic, halphaAnalytic,
      _hamplitudeAnalytic, _htangentAnalytic, _hall, hqStar,
      _hleftMargin, _hrightMargin, _hunique, _htrace, _hconstant,
      _homegaLower, _homegaUpper, _hcrossing, _hvisible⟩ := hd'
  have halpha : ContinuousAt d.alpha d.qStar :=
    (halphaAnalytic d.qStar hqStar).continuousAt
  have hgraph : Tendsto (fun q ↦ (q, d.alpha q))
      (nhds d.qStar) (nhds (d.qStar, d.alpha d.qStar)) :=
    continuousAt_id.tendsto.prodMk_nhds halpha
  exact hgraph.eventually
    (restartFourCurrentFixedSheetCoefficientPoint_eventually_mem_source hd)

/-- At every regular nearby parameter, a physical external basis vector has
the exact current-return column displayed in the two-restart expansion. -/
theorem hasDerivAt_restartFourCurrentCertifiedIntrinsicScalarReturn_external_at
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} (hq : q ∈ restartFourQInterval)
    (hsource : (q, restartFourPhaseCoefficientBase (d.alpha q)) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).source)
    (g : Fin 2) :
    ∃ da : ℝ,
      HasDerivAt
        (fun t ↦ restartFourCurrentCertifiedIntrinsicScalarReturn d hd q
          (restartFourCurrentExternalScalarStateCurve
            d q (d.alpha q) g t))
        ![da,
          restartFourNormalCoeff d q (d.alpha q) g,
          d.tangent q (d.alpha q) g 0,
          d.tangent q (d.alpha q) g 1,
          d.tangent q (d.alpha q) g 2,
          if (0 : Fin 2) = g then 1 else 0,
          if (1 : Fin 2) = g then 1 else 0] 0 := by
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
  have hdetCoreQ :=
    restartFourWeightQ_momentGram_det_ne_zero_of_certificate hd hq
  have hregular :=
    restartFourCurrentExternalLineRegularity_of_certificate hd hq g
  have hdata := hdenom (d.alpha q) halphaMem g
  exact
    hasDerivAt_restartFourCurrentCertifiedIntrinsicScalarReturn_external_of_regular
      hd hplus hfactor hcore hdetP hdetQ hdetRaw hdetCoreQ hsource
      hdata.2.1 hdata.2.2.1
      (restartFourCoreRoot_ne_alpha_of_certificate hd hq)
      hdata.2.2.2 hregular.momentGram hregular.monicZero
      hregular.monicEnergy hregular.rawMomentGram hregular.firstMomentGram
      hregular.firstMonicZero

/-- Both exact physical external columns hold uniformly throughout one
parameter neighbourhood of the certified point. -/
theorem restartFourCurrentCertifiedIntrinsicScalarReturn_external_eventually
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ q in nhds d.qStar, ∀ g : Fin 2, ∃ da : ℝ,
      HasDerivAt
        (fun t ↦ restartFourCurrentCertifiedIntrinsicScalarReturn d hd q
          (restartFourCurrentExternalScalarStateCurve
            d q (d.alpha q) g t))
        ![da,
          restartFourNormalCoeff d q (d.alpha q) g,
          d.tangent q (d.alpha q) g 0,
          d.tangent q (d.alpha q) g 1,
          d.tangent q (d.alpha q) g 2,
          if (0 : Fin 2) = g then 1 else 0,
          if (1 : Fin 2) = g then 1 else 0] 0 := by
  filter_upwards [restartFour_eventually_parameter_mem hd,
      restartFourCurrentAlphaCoefficientPoint_eventually_mem_source hd]
      with q hq hsource
  intro g
  exact
    hasDerivAt_restartFourCurrentCertifiedIntrinsicScalarReturn_external_at
      hd hq hsource g

/-- On a two-sided recovery collar, both physical external columns
hold at every nearby `(q,a)`, not just on the critical graph `a = alpha(q)`.
This is the form used when the tube follows a nonconstant Hopf orbit. -/
theorem
    restartFourCurrentCertifiedIntrinsicScalarReturn_external_fixedSheet_eventually
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    ∀ᶠ qa in nhds (d.qStar, d.alpha d.qStar), ∀ g : Fin 2, ∃ da : ℝ,
      HasDerivAt
        (fun t ↦ restartFourCurrentCertifiedIntrinsicScalarReturn d hd qa.1
          (restartFourCurrentExternalScalarStateCurve d qa.1 qa.2 g t))
        ![da,
          restartFourNormalCoeff d qa.1 qa.2 g,
          d.tangent qa.1 qa.2 g 0,
          d.tangent qa.1 qa.2 g 1,
          d.tangent qa.1 qa.2 g 2,
          if (0 : Fin 2) = g then 1 else 0,
          if (1 : Fin 2) = g then 1 else 0] 0 := by
  let p : ℝ × ℝ := (d.qStar, d.alpha d.qStar)
  have hbaseWeights :=
    (hd.2.2.2.2.2.1 d.qStar hd.2.2.2.2.2.2.1).2.2.2.2.2.2.2.1
  have hPpos : ∀ᶠ qa in nhds p, ∀ i : Fin 6,
      0 < restartFourWeightP d qa.1 qa.2 i := by
    rw [Filter.eventually_all]
    intro i
    have hbase : 0 < restartFourWeightP d d.qStar (d.alpha d.qStar) i :=
      lt_trans (by positivity : (0 : ℝ) < 1 / 2 ^ 19) (hbaseWeights i).1
    exact (restartFourWeightP_joint_analyticAt_of_certificate hd i).continuousAt
      |>.tendsto.eventually (Ioi_mem_nhds hbase)
  have hQpos : ∀ᶠ qa in nhds p, ∀ i : Fin 6,
      0 < restartFourWeightQ d qa.1 qa.2 i := by
    rw [Filter.eventually_all]
    intro i
    have hbase : 0 < restartFourWeightQ d d.qStar (d.alpha d.qStar) i :=
      lt_trans (by positivity : (0 : ℝ) < 1 / 2 ^ 19)
        (hbaseWeights i).2.1
    exact (restartFourWeightQ_joint_analyticAt_of_certificate hd i).continuousAt
      |>.tendsto.eventually (Ioi_mem_nhds hbase)
  have hqmem : ∀ᶠ qa in nhds p, qa.1 ∈ restartFourQInterval :=
    continuousAt_fst.tendsto.eventually (by
      simpa only [p] using restartFour_eventually_parameter_mem hd)
  have hamem : ∀ᶠ qa in nhds p, qa.2 ∈ restartFourAlphaInterval := by
    have ht : Tendsto (fun qa : ℝ × ℝ ↦ qa.2) (nhds p)
        (nhds (d.alpha d.qStar)) := continuousAt_snd
    apply Filter.mem_of_superset
      (ht.eventually (isOpen_Ioo.mem_nhds halphaInterior))
    intro qa hqa
    simpa [restartFourAlphaInterval, restartFourAlphaLowerEndpoint,
      restartFourAlphaUpperEndpoint] using ⟨hqa.1.le, hqa.2.le⟩
  have hsource :=
    restartFourCurrentFixedSheetCoefficientPoint_eventually_mem_source hd
  filter_upwards [hPpos, hQpos, hqmem, hamem, hsource]
      with qa hPqa hQqa hq ha hsource
  intro g
  obtain ⟨hminus, hplus, hfactor, _halphaMem, _hcritical,
      _hcriticalUnique, hdenom, _hweights, _hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
      _hderivLower, _hderivUpper⟩ := hd.2.2.2.2.2.1 qa.1 hq
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d qa.1) :=
    (hminus.1.comp hcoreIndex).injective
  let coreNode : Fin 4 → Fin 6 := Fin.castAdd 2
  let fullNode : Fin 4 → Fin 8 := Fin.castAdd 4
  have hselected : restartFourSelectedSpectrum d qa.1 ∘ fullNode =
      restartFourCoreRoot d qa.1 ∘ coreNode := by
    funext i
    fin_cases i <;> rfl
  have hdetCoreQ : (finiteMomentGram 4 (restartFourCoreRoot d qa.1)
      (restartFourWeightQ d qa.1 qa.2)).det ≠ 0 := by
    apply finiteMomentGram_det_ne_zero_of_positive_subsystem
      (restartFourCoreRoot d qa.1) (restartFourWeightQ d qa.1 qa.2) coreNode
    · exact hcore.comp (Fin.castAdd_injective 4 2)
    · intro i
      exact (hQqa i).le
    · intro i
      exact hQqa (coreNode i)
  have hdetP : (finiteMomentGram 4 (restartFourSelectedSpectrum d qa.1)
      (restartFourEmbeddedWeightP d qa.1 qa.2)).det ≠ 0 := by
    apply finiteMomentGram_det_ne_zero_of_positive_subsystem
      (restartFourSelectedSpectrum d qa.1)
      (restartFourEmbeddedWeightP d qa.1 qa.2) fullNode
    · rw [hselected]
      exact hcore.comp (Fin.castAdd_injective 4 2)
    · intro i
      fin_cases i <;>
        simp [restartFourEmbeddedWeightP] <;>
        first | exact (hPqa 0).le | exact (hPqa 1).le |
          exact (hPqa 2).le | exact (hPqa 3).le |
          exact (hPqa 4).le | exact (hPqa 5).le
    · intro i
      fin_cases i
      · simpa [fullNode, coreNode, restartFourEmbeddedWeightP] using hPqa 0
      · simpa [fullNode, coreNode, restartFourEmbeddedWeightP] using hPqa 1
      · simpa [fullNode, coreNode, restartFourEmbeddedWeightP] using hPqa 2
      · simpa [fullNode, coreNode, restartFourEmbeddedWeightP] using hPqa 3
  have hdetQ : (finiteMomentGram 4 (restartFourSelectedSpectrum d qa.1)
      (restartFourEmbeddedWeightQ d qa.1 qa.2)).det ≠ 0 := by
    apply finiteMomentGram_det_ne_zero_of_positive_subsystem
      (restartFourSelectedSpectrum d qa.1)
      (restartFourEmbeddedWeightQ d qa.1 qa.2) fullNode
    · rw [hselected]
      exact hcore.comp (Fin.castAdd_injective 4 2)
    · intro i
      fin_cases i <;>
        simp [restartFourEmbeddedWeightQ] <;>
        first | exact (hQqa 0).le | exact (hQqa 1).le |
          exact (hQqa 2).le | exact (hQqa 3).le |
          exact (hQqa 4).le | exact (hQqa 5).le
    · intro i
      fin_cases i
      · simpa [fullNode, coreNode, restartFourEmbeddedWeightQ] using hQqa 0
      · simpa [fullNode, coreNode, restartFourEmbeddedWeightQ] using hQqa 1
      · simpa [fullNode, coreNode, restartFourEmbeddedWeightQ] using hQqa 2
      · simpa [fullNode, coreNode, restartFourEmbeddedWeightQ] using hQqa 3
  have hdetRaw : (finiteMomentGram 4 (restartFourSelectedSpectrum d qa.1)
      (degreeFourUnnormalizedNextWeight (restartFourSelectedSpectrum d qa.1)
        (restartFourEmbeddedWeightP d qa.1 qa.2))).det ≠ 0 := by
    rw [restartFourUnnormalizedNextWeightP_eq_C_mul_weightQ
      hfactor hcore hdetP]
    exact restartFour_finiteMomentGram_const_mul_det_ne_zero
      (by norm_num [restartFourC]) hdetQ
  have hxa : ∀ i : Fin 6, restartFourCoreRoot d qa.1 i ≠ qa.2 := by
    intro i hi
    have hz : restartFourWeightP d qa.1 qa.2 i = 0 := by
      simp [restartFourWeightP, hi]
    have hpos := hPqa i
    rw [hz] at hpos
    linarith
  have hdata := hdenom qa.2 ha g
  have hregular :=
    restartFourCurrentExternalLineRegularity_of_fixedSheetRegular g
      hfactor hcore hdetP hdetQ hdetRaw
      (restartFourQ_eval_zero_ne_of_mem hq)
  exact
    hasDerivAt_restartFourCurrentCertifiedIntrinsicScalarReturn_external_of_regular
      hd hplus hfactor hcore hdetP hdetQ hdetRaw hdetCoreQ hsource
      hdata.2.1 hdata.2.2.1 hxa hdata.2.2.2
      hregular.momentGram hregular.monicZero hregular.monicEnergy
      hregular.rawMomentGram hregular.firstMomentGram hregular.firstMonicZero

end

end ProofProject
