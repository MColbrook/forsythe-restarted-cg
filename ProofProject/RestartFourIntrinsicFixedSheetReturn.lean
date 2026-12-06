module

public import ProofProject.RestartFourIntrinsicScalarJointReturn
public import ProofProject.RestartFourAffineFixedPoint

@[expose] public section


/-!
# The fixed sheet of the intrinsic restart-four return

The local intrinsic chart is fixed at the certified base phase. Nonetheless,
for every current spectral parameter on the regular locus it sends the scalar
fixed sheet to the embedded `P` weights. The canonical two-block map
therefore fixes that sheet exactly.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set

local notation "RestartFourState" => (Fin 7 → ℝ)

/-- The `Q` fixed-sheet weights have the same joint regularity as the `P`
weights at the certified point. -/
theorem restartFourWeightQ_joint_analyticAt_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) (i : Fin 6) :
    AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ restartFourWeightQ d qa.1 qa.2 i)
      (d.qStar, d.alpha d.qStar) := by
  have hd' := hd
  rcases (hd.2.2.2.2.2.1 d.qStar hd.2.2.2.2.2.2.1) with
    ⟨hminus, _hplus, _hfactor, _halphaMem, _hcritical,
      _hcriticalUnique, _hdenom, _hweights, _hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
      _hderivLower, _hderivUpper⟩
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro j
    fin_cases j <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d d.qStar) :=
    (hminus.1.comp hcoreIndex).injective
  have hden0 : (restartFourDelta d d.qStar).derivative.eval
      (restartFourCoreRoot d d.qStar i) ≠ 0 :=
    restartFourDelta_derivative_coreRoot_ne_zero hcore i
  have hroot (j : Fin 6) : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ restartFourCoreRoot d qa.1 j)
      (d.qStar, d.alpha d.qStar) := by
    change AnalyticAt ℝ
      ((fun q : ℝ ↦ restartFourCoreRoot d q j) ∘
        fun qa : ℝ × ℝ ↦ qa.1) _
    exact (restartFourCoreRoot_analyticAt_of_certificate hd' j).comp
      (f := fun qa : ℝ × ℝ ↦ qa.1) analyticAt_fst
  have hden : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦
        (restartFourDelta d qa.1).derivative.eval
          (restartFourCoreRoot d qa.1 i))
      (d.qStar, d.alpha d.qStar) := by
    rw [show (fun qa : ℝ × ℝ ↦
        (restartFourDelta d qa.1).derivative.eval
          (restartFourCoreRoot d qa.1 i)) =
      fun qa ↦ ∏ j ∈ (Finset.univ.erase i),
        (restartFourCoreRoot d qa.1 i - restartFourCoreRoot d qa.1 j) by
      funext qa
      simpa only [restartFourDelta, Lagrange.nodal,
        eval_prod, eval_sub, eval_X, eval_C] using
        (Lagrange.eval_nodal_derivative_eval_node_eq
          (R := ℝ) (s := (Finset.univ : Finset (Fin 6)))
          (v := restartFourCoreRoot d qa.1) (Finset.mem_univ i))]
    apply Finset.analyticAt_fun_prod
    intro j _
    exact (hroot i).sub (hroot j)
  have hPeval : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦
        restartFourP.eval (restartFourCoreRoot d qa.1 i))
      (d.qStar, d.alpha d.qStar) := by
    have hp : AnalyticAt ℝ (fun x : ℝ ↦ restartFourP.eval x)
        (restartFourCoreRoot d d.qStar i) :=
      AnalyticOnNhd.eval_polynomial restartFourP _ (Set.mem_univ _)
    change AnalyticAt ℝ
      ((fun x : ℝ ↦ restartFourP.eval x) ∘
        fun qa : ℝ × ℝ ↦ restartFourCoreRoot d qa.1 i) _
    exact hp.comp (f := fun qa : ℝ × ℝ ↦
      restartFourCoreRoot d qa.1 i) (hroot i)
  unfold restartFourWeightQ
  dsimp only
  exact (((hroot i).sub analyticAt_snd).mul hPeval).div hden hden0

@[simp]
theorem restartFourIntrinsicScalarToRawState_fixedSheet
    (d : RestartFourAlgebraicData) (q₀ q a : ℝ) :
    restartFourIntrinsicScalarToRawState d q₀ q
        (restartFourAffineFixedSheetState (restartFourCriticalB d q) a) =
      restartFourIntrinsicLeadingEquilibrium d q₀ a := by
  funext i
  fin_cases i <;>
    simp [restartFourIntrinsicScalarToRawState,
      restartFourAffineFixedSheetState,
      restartFourIntrinsicLeadingEquilibrium,
      restartFourIntrinsicStateOfPhaseExternal,
      restartFourPhaseIntrinsicBase]

/-- On the local intrinsic target, the scalar chart sends every fixed-sheet
state to the embedded `P`-phase weight at the current parameter. -/
theorem restartFourIntrinsicScalarChartToWeight_fixedSheet
    {d : RestartFourAlgebraicData} {q₀ a₀ q a : ℝ}
    (hq₀ : q₀ ∈ restartFourQInterval)
    (hfactor₀ : restartFourFminus q₀ =
      restartFourH d q₀ * restartFourDelta d q₀)
    (hcore₀ : Function.Injective (restartFourCoreRoot d q₀))
    (hdetQ₀ :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourWeightQ d q₀ a₀)).det ≠ 0)
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQₐ :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourWeightQ d q₀ a)).det ≠ 0)
    (hc : restartFourPhaseCoefficientBase a ∈
      (restartFourPhaseCoordinateHomeomorph
        hq₀ hfactor₀ hcore₀ hdetQ₀).source) :
    restartFourIntrinsicScalarChartToWeight
        hq₀ hfactor₀ hcore₀ hdetQ₀ q
          (restartFourAffineFixedSheetState (restartFourCriticalB d q) a) =
      restartFourEmbeddedWeightP d q a := by
  have hinverse :
      restartFourPhaseCoordinateInverse
          hq₀ hfactor₀ hcore₀ hdetQ₀
          (restartFourPhaseIntrinsicBase d q₀ a) =
        restartFourPhaseCoefficientBase a := by
    have hmap : restartFourPhaseCoordinateMap d q₀
        (restartFourPhaseCoefficientBase a) =
          restartFourPhaseIntrinsicBase d q₀ a := by
      simpa [restartFourPhaseIntrinsicBase] using
        (restartFourPhaseCoordinateMap_base
          hfactor₀ hcore₀ hdetQₐ)
    rw [← hmap]
    exact restartFourPhaseCoordinateInverse_left_inv
      hq₀ hfactor₀ hcore₀ hdetQ₀ hc
  have hweight :=
    (restartFourPhaseCoefficientWeight_P_eq_weightP
      (a := a) hfactor hcore).2
  have hphase : restartFourIntrinsicPhaseState
      (restartFourIntrinsicLeadingEquilibrium d q₀ a) =
        restartFourPhaseIntrinsicBase d q₀ a := by
    rw [restartFourIntrinsicLeadingEquilibrium]
    exact restartFourIntrinsicPhaseState_stateOfPhaseExternal _ _
  have hcoreWeight :
      restartFourIntrinsicCoreChartToWeight
          hq₀ hfactor₀ hcore₀ hdetQ₀ q
            (restartFourPhaseIntrinsicBase d q₀ a) =
        restartFourWeightP d q a := by
    change restartFourPhaseCoefficientChartToWeight d q
        (restartFourPhaseCoordinateInverse
          hq₀ hfactor₀ hcore₀ hdetQ₀
            (restartFourPhaseIntrinsicBase d q₀ a)) = _
    rw [hinverse]
    change restartFourPhaseCoefficientWeight d q a
      (generalMonicPolynomial 4
        (restartFourPhaseCoefficientBase a).2) = _
    rw [restartFourPhaseCoefficientBase_polynomial]
    exact hweight
  unfold restartFourIntrinsicScalarChartToWeight
  unfold restartFourIntrinsicChartToWeight
  rw [restartFourIntrinsicScalarToRawState_fixedSheet]
  rw [hphase, hcoreWeight]
  funext i
  fin_cases i <;>
    simp [restartFourIntrinsicLeadingEquilibrium,
      restartFourIntrinsicStateOfPhaseExternal,
      restartFourEmbeddedWeightP]

/-- The intrinsic decoder recovers the scalar fixed-sheet state from its
embedded `P` weight on the same regular locus. -/
theorem restartFourIntrinsicScalarWeightToChart_embeddedWeightP
    {d : RestartFourAlgebraicData} {q₀ a₀ q a : ℝ}
    (hq₀ : q₀ ∈ restartFourQInterval)
    (hfactor₀ : restartFourFminus q₀ =
      restartFourH d q₀ * restartFourDelta d q₀)
    (hcore₀ : Function.Injective (restartFourCoreRoot d q₀))
    (hdetQ₀ :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourWeightQ d q₀ a₀)).det ≠ 0)
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQₐ :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourWeightQ d q₀ a)).det ≠ 0)
    (hdetCoreP :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightP d q a)).det ≠ 0)
    (hc : restartFourPhaseCoefficientBase a ∈
      (restartFourPhaseCoordinateHomeomorph
        hq₀ hfactor₀ hcore₀ hdetQ₀).source) :
    restartFourIntrinsicScalarWeightToChart d q₀ q
        (restartFourEmbeddedWeightP d q a) =
      restartFourAffineFixedSheetState (restartFourCriticalB d q) a := by
  let z := restartFourAffineFixedSheetState (restartFourCriticalB d q) a
  let y := restartFourIntrinsicPhaseState
    (restartFourIntrinsicScalarToRawState d q₀ q z)
  let c := restartFourPhaseCoordinateInverse
    hq₀ hfactor₀ hcore₀ hdetQ₀ y
  have hrawState : restartFourIntrinsicScalarToRawState d q₀ q z =
      restartFourIntrinsicLeadingEquilibrium d q₀ a := by
    exact restartFourIntrinsicScalarToRawState_fixedSheet d q₀ q a
  have hy : y = restartFourPhaseIntrinsicBase d q₀ a := by
    dsimp only [y]
    rw [hrawState, restartFourIntrinsicLeadingEquilibrium]
    exact restartFourIntrinsicPhaseState_stateOfPhaseExternal _ _
  have hmap : restartFourPhaseCoordinateMap d q₀
      (restartFourPhaseCoefficientBase a) =
        restartFourPhaseIntrinsicBase d q₀ a := by
    simpa [restartFourPhaseIntrinsicBase] using
      (restartFourPhaseCoordinateMap_base hfactor₀ hcore₀ hdetQₐ)
  have hcEq : c = restartFourPhaseCoefficientBase a := by
    dsimp only [c]
    rw [hy, ← hmap]
    exact restartFourPhaseCoordinateInverse_left_inv
      hq₀ hfactor₀ hcore₀ hdetQ₀ hc
  have hyTarget : y ∈
      (restartFourPhaseCoordinateHomeomorph
        hq₀ hfactor₀ hcore₀ hdetQ₀).target := by
    rw [hy, ← hmap]
    exact (restartFourPhaseCoordinateHomeomorph
      hq₀ hfactor₀ hcore₀ hdetQ₀).map_source hc
  have hPne (i : Fin 6) :
      restartFourP.eval (restartFourCoreRoot d q i) ≠ 0 := by
    have hprod := restartFour_coreRoot_product_eq_C hfactor i
    intro hzero
    rw [hzero, zero_mul] at hprod
    norm_num [restartFourC] at hprod
  have hAeval : ∀ i : Fin 6,
      (generalMonicPolynomial 4 c.2).eval
        (restartFourCoreRoot d q i) ≠ 0 := by
    intro i
    rw [hcEq, restartFourPhaseCoefficientBase_polynomial]
    exact hPne i
  have hraw :
      (∑ i : Fin 6,
        restartFourPhaseCoefficientRawWeight d q c.1
          (generalMonicPolynomial 4 c.2) i) ≠ 0 := by
    rw [hcEq]
    change (∑ i : Fin 6,
      restartFourPhaseCoefficientRawWeight d q a
        (generalMonicPolynomial 4
          (restartFourPhaseCoefficientBase a).2) i) ≠ 0
    rw [restartFourPhaseCoefficientBase_polynomial]
    have hnormalizer :=
      (restartFourPhaseCoefficientWeight_P_eq_weightP
        (a := a) hfactor hcore).1
    intro hzero
    rw [restartFourPhaseCoefficientNormalizer, hzero, inv_zero] at hnormalizer
    norm_num [restartFourC] at hnormalizer
  have hdet :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourPhaseCoefficientChartToWeight d q c)).det ≠ 0 := by
    rw [hcEq]
    change (finiteMomentGram 4 (restartFourCoreRoot d q)
      (restartFourPhaseCoefficientWeight d q a
        (generalMonicPolynomial 4 (restartFourPhaseCoefficientBase a).2))).det
        ≠ 0
    rw [restartFourPhaseCoefficientBase_polynomial,
      (restartFourPhaseCoefficientWeight_P_eq_weightP
        (a := a) hfactor hcore).2]
    exact hdetCoreP
  have hinverse : restartFourIntrinsicWeightToChart d q₀ q
      (restartFourIntrinsicChartToWeight
        hq₀ hfactor₀ hcore₀ hdetQ₀ q
          (restartFourIntrinsicScalarToRawState d q₀ q z)) =
        restartFourIntrinsicScalarToRawState d q₀ q z := by
    exact restartFourIntrinsicWeightToChart_chartToWeight
      hq₀ hfactor₀ hcore₀ hdetQ₀ hcore
      (by simpa only [y] using hyTarget)
      (by simp [z, restartFourIntrinsicScalarToRawState,
        restartFourAffineFixedSheetState])
      (by simpa only [c, y] using hAeval)
      (by simpa only [c, y] using hraw)
      (by simpa only [c, y] using hdet)
  rw [← restartFourIntrinsicScalarChartToWeight_fixedSheet
    hq₀ hfactor₀ hcore₀ hdetQ₀ hfactor hcore hdetQₐ hc]
  unfold restartFourIntrinsicScalarWeightToChart
  unfold restartFourIntrinsicScalarChartToWeight
  rw [hinverse]
  exact restartFourIntrinsicRawToScalarState_scalarToRawState d q₀ q z

/-- Conditional exact fixed-sheet identity for the intrinsic
two-block chart return. -/
theorem restartFourIntrinsicScalarExactChartReturn_fixedSheet
    {d : RestartFourAlgebraicData} {q₀ a₀ q a : ℝ}
    (hq₀ : q₀ ∈ restartFourQInterval)
    (hfactor₀ : restartFourFminus q₀ =
      restartFourH d q₀ * restartFourDelta d q₀)
    (hcore₀ : Function.Injective (restartFourCoreRoot d q₀))
    (hdetQ₀ :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourWeightQ d q₀ a₀)).det ≠ 0)
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQₐ :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourWeightQ d q₀ a)).det ≠ 0)
    (hdetCoreP :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightP d q a)).det ≠ 0)
    (hdetP : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q a)).det ≠ 0)
    (hdetQ : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightQ d q a)).det ≠ 0)
    (hzeroQ : (restartFourQ q).eval 0 ≠ 0)
    (hc : restartFourPhaseCoefficientBase a ∈
      (restartFourPhaseCoordinateHomeomorph
        hq₀ hfactor₀ hcore₀ hdetQ₀).source) :
    restartFourIntrinsicScalarExactChartReturn
        hq₀ hfactor₀ hcore₀ hdetQ₀ q
          (restartFourAffineFixedSheetState (restartFourCriticalB d q) a) =
      restartFourAffineFixedSheetState (restartFourCriticalB d q) a := by
  unfold restartFourIntrinsicScalarExactChartReturn
  unfold restartFourExactChartReturn
  rw [restartFourIntrinsicScalarChartToWeight_fixedSheet
      hq₀ hfactor₀ hcore₀ hdetQ₀ hfactor hcore hdetQₐ hc,
    restartFourSelectedSquaredWeightReturn_embeddedWeightP
      hfactor hcore hdetP hdetQ restartFourP_eval_zero_ne hzeroQ]
  exact restartFourIntrinsicScalarWeightToChart_embeddedWeightP
    hq₀ hfactor₀ hcore₀ hdetQ₀ hfactor hcore hdetQₐ
      hdetCoreP hc

set_option maxHeartbeats 1200000 in
/-- In a joint neighbourhood of the certified point, the intrinsic
return fixes the entire scalar sheet exactly. -/
theorem restartFourCertifiedIntrinsicScalarReturn_eventually_fixedSheet
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ qa in nhds (d.qStar, d.alpha d.qStar),
      restartFourCertifiedIntrinsicScalarReturn d hd qa.1
          (restartFourAffineFixedSheetState
            (restartFourCriticalB d qa.1) qa.2) =
        restartFourAffineFixedSheetState
          (restartFourCriticalB d qa.1) qa.2 := by
  let q₀ := d.qStar
  let a₀ := d.alpha q₀
  let p : ℝ × ℝ := (q₀, a₀)
  let hq₀ : q₀ ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  let hdata₀ := hd.2.2.2.2.2.1 q₀ hq₀
  let hfactor₀ := hdata₀.2.2.1
  let hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  let hcore₀ : Function.Injective (restartFourCoreRoot d q₀) :=
    (hdata₀.1.1.comp hcoreIndex).injective
  let hdetQ₀ :=
    restartFourWeightQ_momentGram_det_ne_zero_of_certificate hd hq₀
  have hbaseWeights := hdata₀.2.2.2.2.2.2.2.1
  have hPpos : ∀ᶠ qa in nhds p, ∀ i : Fin 6,
      0 < restartFourWeightP d qa.1 qa.2 i := by
    rw [Filter.eventually_all]
    intro i
    have hbase : 0 < restartFourWeightP d q₀ a₀ i := by
      exact lt_trans (by positivity : (0 : ℝ) < 1 / 2 ^ 19)
        (hbaseWeights i).1
    have ht :=
      (restartFourWeightP_joint_analyticAt_of_certificate hd i).continuousAt
        |>.tendsto
    simpa only [p, q₀, a₀] using
      ht.eventually (Ioi_mem_nhds hbase)
  have hQpos : ∀ᶠ qa in nhds p, ∀ i : Fin 6,
      0 < restartFourWeightQ d qa.1 qa.2 i := by
    rw [Filter.eventually_all]
    intro i
    have hbase : 0 < restartFourWeightQ d q₀ a₀ i := by
      exact lt_trans (by positivity : (0 : ℝ) < 1 / 2 ^ 19)
        (hbaseWeights i).2.1
    have ht :=
      (restartFourWeightQ_joint_analyticAt_of_certificate hd i).continuousAt
        |>.tendsto
    simpa only [p, q₀, a₀] using
      ht.eventually (Ioi_mem_nhds hbase)
  have hQ₀pos : ∀ᶠ qa in nhds p, ∀ i : Fin 6,
      0 < restartFourWeightQ d q₀ qa.2 i := by
    rw [Filter.eventually_all]
    intro i
    have hline : AnalyticAt ℝ
        (fun qa : ℝ × ℝ ↦ (q₀, qa.2)) p :=
      analyticAt_const.prod analyticAt_snd
    have hanalytic : AnalyticAt ℝ
        (fun qa : ℝ × ℝ ↦ restartFourWeightQ d q₀ qa.2 i) p := by
      change AnalyticAt ℝ
        ((fun qa : ℝ × ℝ ↦ restartFourWeightQ d qa.1 qa.2 i) ∘
          fun qa : ℝ × ℝ ↦ (q₀, qa.2)) p
      exact (restartFourWeightQ_joint_analyticAt_of_certificate hd i).comp
        (f := fun qa : ℝ × ℝ ↦ (q₀, qa.2)) hline
    have hbase : 0 < restartFourWeightQ d q₀ a₀ i := by
      exact lt_trans (by positivity : (0 : ℝ) < 1 / 2 ^ 19)
        (hbaseWeights i).2.1
    exact hanalytic.continuousAt.tendsto.eventually
      (Ioi_mem_nhds hbase)
  have hqmem : ∀ᶠ qa in nhds p,
      qa.1 ∈ restartFourQInterval := by
    have ht : Tendsto (fun qa : ℝ × ℝ ↦ qa.1)
        (nhds p) (nhds q₀) := continuousAt_fst
    exact ht.eventually (by
      simpa only [q₀] using restartFour_eventually_parameter_mem hd)
  have hsource : ∀ᶠ qa in nhds p,
      restartFourPhaseCoefficientBase qa.2 ∈
        (restartFourPhaseCoordinateHomeomorph
          hq₀ hfactor₀ hcore₀ hdetQ₀).source := by
    have hbase : restartFourPhaseCoefficientBase a₀ ∈
        (restartFourPhaseCoordinateHomeomorph
          hq₀ hfactor₀ hcore₀ hdetQ₀).source :=
      restartFourPhaseCoefficientBase_mem_coordinateHomeomorph_source
        hq₀ hfactor₀ hcore₀ hdetQ₀
    have ht : Tendsto
        (fun qa : ℝ × ℝ ↦ restartFourPhaseCoefficientBase qa.2)
        (nhds p)
        (nhds (restartFourPhaseCoefficientBase a₀)) := by
      have hc : ContinuousAt
          (fun qa : ℝ × ℝ ↦ restartFourPhaseCoefficientBase qa.2) p := by
        change ContinuousAt
          (fun qa : ℝ × ℝ ↦
            (qa.2, fun j : Fin 4 ↦ restartFourP.coeff (j : ℕ))) p
        exact continuousAt_snd.prodMk continuousAt_const
      simpa only [p] using hc.tendsto
    exact ht.eventually
      ((restartFourPhaseCoordinateHomeomorph
        hq₀ hfactor₀ hcore₀ hdetQ₀).open_source.mem_nhds hbase)
  filter_upwards [hPpos, hQpos, hQ₀pos, hqmem, hsource]
    with qa hPqa hQqa hQ₀qa hq hc
  have hdata := hd.2.2.2.2.2.1 qa.1 hq
  have hfactor : restartFourFminus qa.1 =
      restartFourH d qa.1 * restartFourDelta d qa.1 := hdata.2.2.1
  have hcore : Function.Injective (restartFourCoreRoot d qa.1) :=
    (hdata.1.1.comp hcoreIndex).injective
  let coreNode : Fin 4 → Fin 6 := Fin.castAdd 2
  have hdetQₐ :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourWeightQ d q₀ qa.2)).det ≠ 0 := by
    apply finiteMomentGram_det_ne_zero_of_positive_subsystem
      (restartFourCoreRoot d q₀)
      (restartFourWeightQ d q₀ qa.2) coreNode
    · exact hcore₀.comp (Fin.castAdd_injective 4 2)
    · intro i
      exact (hQ₀qa i).le
    · intro i
      exact hQ₀qa (coreNode i)
  have hdetCoreP :
      (finiteMomentGram 4 (restartFourCoreRoot d qa.1)
        (restartFourWeightP d qa.1 qa.2)).det ≠ 0 := by
    apply finiteMomentGram_det_ne_zero_of_positive_subsystem
      (restartFourCoreRoot d qa.1)
      (restartFourWeightP d qa.1 qa.2) coreNode
    · exact hcore.comp (Fin.castAdd_injective 4 2)
    · intro i
      exact (hPqa i).le
    · intro i
      exact hPqa (coreNode i)
  let fullNode : Fin 4 → Fin 8 := Fin.castAdd 4
  have hselected : restartFourSelectedSpectrum d qa.1 ∘ fullNode =
      restartFourCoreRoot d qa.1 ∘ coreNode := by
    funext i
    fin_cases i <;> rfl
  have hdetP : (finiteMomentGram 4
      (restartFourSelectedSpectrum d qa.1)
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
  have hdetQ : (finiteMomentGram 4
      (restartFourSelectedSpectrum d qa.1)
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
  have hfixed := restartFourIntrinsicScalarExactChartReturn_fixedSheet
    hq₀ hfactor₀ hcore₀ hdetQ₀ hfactor hcore hdetQₐ
      hdetCoreP hdetP hdetQ (restartFourQ_eval_zero_ne_of_mem hq) hc
  simpa only [q₀, a₀, p,
    restartFourCertifiedIntrinsicScalarReturn] using hfixed

end

end ProofProject
