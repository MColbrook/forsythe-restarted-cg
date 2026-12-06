module

public import ProofProject.RestartFourCurrentRescaledRemainderUniformExact
public import ProofProject.RestartFourCurrentIntrinsicJointReturn

@[expose] public section


/-!
# A uniform regular tube for exact current-chart covariance

The exact logarithmic covariance theorem is stated only on its
regular locus.  This file proves that all of those hypotheses hold uniformly
near the rescaled critical tube.  The only qualification is the necessary
one: external weights are positive away from the limiting scale `t = 0`.
Every discrete scale `t = 1/n`, `n >= 1`, is therefore covered.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourWeight" => (Fin 8 → ℝ)
local notation "RestartFourCoreWeight" => (Fin 6 → ℝ)
local notation "RestartFourRescaledParameter" =>
  ((ℝ × RestartFourState) × ℝ)

/-- The returned eight-weight represented by a physical current-chart
point. -/
def restartFourCurrentReturnedWeight
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (qz : ℝ × RestartFourState) : RestartFourWeight :=
  restartFourSelectedSquaredWeightReturn d qz.1
    (restartFourCurrentIntrinsicScalarChartToWeight hd qz.1 qz.2)

/-- The intermediate (odd-phase) weight after the first of the two canonical blocks. -/
def restartFourCurrentNextWeight
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (qz : ℝ × RestartFourState) : RestartFourWeight :=
  generalSquaredWeightMap 4 (restartFourSelectedSpectrum d qz.1)
    (restartFourCurrentIntrinsicScalarChartToWeight hd qz.1 qz.2)

/-- The returned weight is analytic jointly in the spectral parameter and
physical current-chart state at the certified fixed sheet. -/
theorem restartFourCurrentReturnedWeight_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ (restartFourCurrentReturnedWeight hd)
      (d.qStar, restartFourLeadingEquilibrium d d.qStar) := by
  let q₀ := d.qStar
  let a₀ := d.alpha q₀
  let z₀ := restartFourLeadingEquilibrium d q₀
  let wP := restartFourEmbeddedWeightP d q₀ a₀
  let wQ := restartFourEmbeddedWeightQ d q₀ a₀
  let p : ℝ × RestartFourState := (q₀, z₀)
  have hq₀ : q₀ ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  have hdata := hd.2.2.2.2.2.1 q₀ hq₀
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d q₀) :=
    (hdata.1.1.comp hcoreIndex).injective
  have hfactor : restartFourFminus q₀ =
      restartFourH d q₀ * restartFourDelta d q₀ := hdata.2.2.1
  have hdetP :
      (finiteMomentGram 4 (restartFourSelectedSpectrum d q₀) wP).det ≠ 0 := by
    simpa only [wP] using
      restartFourEmbeddedWeightP_momentGram_det_ne_zero_of_certificate hd hq₀
  have hdetQ :
      (finiteMomentGram 4 (restartFourSelectedSpectrum d q₀) wQ).det ≠ 0 := by
    simpa only [wQ] using
      restartFourEmbeddedWeightQ_momentGram_det_ne_zero_of_certificate hd hq₀
  have hchartBase :
      restartFourCurrentIntrinsicScalarChartToWeight hd q₀ z₀ = wP := by
    simpa only [q₀, a₀, z₀, wP] using
      restartFourCurrentIntrinsicScalarChartToWeight_base hd
  have hchart : AnalyticAt ℝ
      (fun qz : ℝ × RestartFourState ↦
        restartFourCurrentIntrinsicScalarChartToWeight hd qz.1 qz.2) p := by
    simpa only [p, q₀, z₀] using
      restartFourCurrentIntrinsicScalarChartToWeight_joint_analyticAt hd
  have hzeroP :
      (canonicalMonicPolynomial 4
        (restartFourSelectedSpectrum d q₀) wP).eval 0 ≠ 0 := by
    rw [← restartFourP_eq_canonicalMonicPolynomial_embeddedWeightP
      hfactor hcore hdetP]
    exact restartFourP_eval_zero_ne
  have henergyP : canonicalResidualEnergy 4
      (restartFourSelectedSpectrum d q₀) wP ≠ 0 := by
    rw [show canonicalResidualEnergy 4
        (restartFourSelectedSpectrum d q₀) wP =
      (restartFourP.eval 0)⁻¹ ^ 2 * restartFourC by
        simpa only [wP] using
          restartFourCanonicalResidualEnergy_embeddedWeightP
            hfactor hcore hdetP]
    exact mul_ne_zero
      (pow_ne_zero 2 (inv_ne_zero restartFourP_eval_zero_ne))
      (by norm_num [restartFourC])
  have hmap : generalSquaredWeightMap 4
      (restartFourSelectedSpectrum d q₀) wP = wQ := by
    simpa only [wP, wQ] using
      restartFourSquaredWeightMap_embeddedWeightP_eq_weightQ
        hfactor hcore hdetP restartFourP_eval_zero_ne
  have hzeroQ :
      (canonicalMonicPolynomial 4
        (restartFourSelectedSpectrum d q₀) wQ).eval 0 ≠ 0 := by
    rw [← restartFourQ_eq_canonicalMonicPolynomial_embeddedWeightQ
      hfactor hcore hdetQ]
    exact restartFourQ_eval_zero_ne_of_mem hq₀
  have henergyQ : canonicalResidualEnergy 4
      (restartFourSelectedSpectrum d q₀) wQ ≠ 0 := by
    rw [show canonicalResidualEnergy 4
        (restartFourSelectedSpectrum d q₀) wQ =
      ((restartFourQ q₀).eval 0)⁻¹ ^ 2 * restartFourC by
        simpa only [wQ] using
          restartFourCanonicalResidualEnergy_embeddedWeightQ
            hfactor hcore hdetQ]
    exact mul_ne_zero
      (pow_ne_zero 2
        (inv_ne_zero (restartFourQ_eval_zero_ne_of_mem hq₀)))
      (by norm_num [restartFourC])
  have hq : AnalyticAt ℝ
      (fun qz : ℝ × RestartFourState ↦ qz.1) p := analyticAt_fst
  have hlam (i : Fin 8) : AnalyticAt ℝ
      (fun qz : ℝ × RestartFourState ↦
        restartFourSelectedSpectrum d qz.1 i) p := by
    change AnalyticAt ℝ
      ((fun q ↦ restartFourSelectedSpectrum d q i) ∘
        fun qz : ℝ × RestartFourState ↦ qz.1) p
    exact (restartFourSelectedSpectrum_analyticAt_of_certificate hd i).comp
      (f := fun qz : ℝ × RestartFourState ↦ qz.1) hq
  have hw (i : Fin 8) : AnalyticAt ℝ
      (fun qz : ℝ × RestartFourState ↦
        restartFourCurrentIntrinsicScalarChartToWeight hd qz.1 qz.2 i) p := by
    let proj : RestartFourWeight →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ
      (proj ∘ fun qz : ℝ × RestartFourState ↦
        restartFourCurrentIntrinsicScalarChartToWeight hd qz.1 qz.2) p
    exact (proj.analyticAt _).comp hchart
  unfold restartFourCurrentReturnedWeight restartFourSelectedSquaredWeightReturn
  apply analyticAt_generalSquaredWeightReturn_comp 4
    (fun qz : ℝ × RestartFourState ↦
      restartFourSelectedSpectrum d qz.1)
    (fun qz : ℝ × RestartFourState ↦
      restartFourCurrentIntrinsicScalarChartToWeight hd qz.1 qz.2)
    hlam hw
  · simpa only [p, hchartBase] using hdetP
  · simpa only [p, hchartBase] using hzeroP
  · simpa only [p, hchartBase] using henergyP
  · simpa only [p, hchartBase, hmap] using hdetQ
  · simpa only [p, hchartBase, hmap] using hzeroQ
  · simpa only [p, hchartBase, hmap] using henergyQ

/-- The intermediate odd-phase weight is jointly analytic at the certified
fixed sheet. -/
theorem restartFourCurrentNextWeight_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ (restartFourCurrentNextWeight hd)
      (d.qStar, restartFourLeadingEquilibrium d d.qStar) := by
  let q₀ := d.qStar
  let a₀ := d.alpha q₀
  let z₀ := restartFourLeadingEquilibrium d q₀
  let wP := restartFourEmbeddedWeightP d q₀ a₀
  let p : ℝ × RestartFourState := (q₀, z₀)
  have hq₀ : q₀ ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  have hdata := hd.2.2.2.2.2.1 q₀ hq₀
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d q₀) :=
    (hdata.1.1.comp hcoreIndex).injective
  have hfactor : restartFourFminus q₀ =
      restartFourH d q₀ * restartFourDelta d q₀ := hdata.2.2.1
  have hdetP :
      (finiteMomentGram 4 (restartFourSelectedSpectrum d q₀) wP).det ≠ 0 := by
    simpa only [wP] using
      restartFourEmbeddedWeightP_momentGram_det_ne_zero_of_certificate hd hq₀
  have hchartBase :
      restartFourCurrentIntrinsicScalarChartToWeight hd q₀ z₀ = wP := by
    simpa only [q₀, a₀, z₀, wP] using
      restartFourCurrentIntrinsicScalarChartToWeight_base hd
  have hzeroP :
      (canonicalMonicPolynomial 4
        (restartFourSelectedSpectrum d q₀) wP).eval 0 ≠ 0 := by
    rw [← restartFourP_eq_canonicalMonicPolynomial_embeddedWeightP
      hfactor hcore hdetP]
    exact restartFourP_eval_zero_ne
  have henergyP : canonicalResidualEnergy 4
      (restartFourSelectedSpectrum d q₀) wP ≠ 0 := by
    rw [show canonicalResidualEnergy 4
        (restartFourSelectedSpectrum d q₀) wP =
      (restartFourP.eval 0)⁻¹ ^ 2 * restartFourC by
        simpa only [wP] using
          restartFourCanonicalResidualEnergy_embeddedWeightP
            hfactor hcore hdetP]
    exact mul_ne_zero
      (pow_ne_zero 2 (inv_ne_zero restartFourP_eval_zero_ne))
      (by norm_num [restartFourC])
  have hq : AnalyticAt ℝ
      (fun qz : ℝ × RestartFourState ↦ qz.1) p := analyticAt_fst
  have hlam (i : Fin 8) : AnalyticAt ℝ
      (fun qz : ℝ × RestartFourState ↦
        restartFourSelectedSpectrum d qz.1 i) p := by
    change AnalyticAt ℝ
      ((fun q ↦ restartFourSelectedSpectrum d q i) ∘
        fun qz : ℝ × RestartFourState ↦ qz.1) p
    exact (restartFourSelectedSpectrum_analyticAt_of_certificate hd i).comp
      (f := fun qz : ℝ × RestartFourState ↦ qz.1) hq
  have hchart : AnalyticAt ℝ
      (fun qz : ℝ × RestartFourState ↦
        restartFourCurrentIntrinsicScalarChartToWeight hd qz.1 qz.2) p := by
    simpa only [p, q₀, z₀] using
      restartFourCurrentIntrinsicScalarChartToWeight_joint_analyticAt hd
  have hw (i : Fin 8) : AnalyticAt ℝ
      (fun qz : ℝ × RestartFourState ↦
        restartFourCurrentIntrinsicScalarChartToWeight hd qz.1 qz.2 i) p := by
    let proj : RestartFourWeight →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ
      (proj ∘ fun qz : ℝ × RestartFourState ↦
        restartFourCurrentIntrinsicScalarChartToWeight hd qz.1 qz.2) p
    exact (proj.analyticAt _).comp hchart
  unfold restartFourCurrentNextWeight
  apply analyticAt_generalSquaredWeightMap_comp 4
    (fun qz : ℝ × RestartFourState ↦
      restartFourSelectedSpectrum d qz.1)
    (fun qz : ℝ × RestartFourState ↦
      restartFourCurrentIntrinsicScalarChartToWeight hd qz.1 qz.2)
    hlam hw
  · simpa only [p, hchartBase] using hdetP
  · simpa only [p, hchartBase] using hzeroP
  · simpa only [p, hchartBase] using henergyP

@[simp] theorem restartFourCurrentNextWeight_base
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    restartFourCurrentNextWeight hd
        (d.qStar, restartFourLeadingEquilibrium d d.qStar) =
      restartFourEmbeddedWeightQ d d.qStar (d.alpha d.qStar) := by
  have hq : d.qStar ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  have hdata := hd.2.2.2.2.2.1 d.qStar hq
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d d.qStar) :=
    (hdata.1.1.comp hcoreIndex).injective
  have hdetP :=
    restartFourEmbeddedWeightP_momentGram_det_ne_zero_of_certificate hd hq
  unfold restartFourCurrentNextWeight
  rw [restartFourCurrentIntrinsicScalarChartToWeight_base hd]
  exact restartFourSquaredWeightMap_embeddedWeightP_eq_weightQ
    hdata.2.2.1 hcore hdetP restartFourP_eval_zero_ne

/-- The returned weight has total mass one throughout a neighborhood
of the certified physical current-chart point. -/
theorem restartFourCurrentReturnedWeight_sum_eventually
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ qz in nhds
        (d.qStar, restartFourLeadingEquilibrium d d.qStar),
      ∑ i, restartFourCurrentReturnedWeight hd qz i = 1 := by
  let q₀ := d.qStar
  let a₀ := d.alpha q₀
  let z₀ := restartFourLeadingEquilibrium d q₀
  let wQ := restartFourEmbeddedWeightQ d q₀ a₀
  let p : ℝ × RestartFourState := (q₀, z₀)
  let odd := restartFourCurrentNextWeight hd
  have hq₀ : q₀ ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  have hdata := hd.2.2.2.2.2.1 q₀ hq₀
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d q₀) :=
    (hdata.1.1.comp hcoreIndex).injective
  have hfactor : restartFourFminus q₀ =
      restartFourH d q₀ * restartFourDelta d q₀ := hdata.2.2.1
  have hdetQ :
      (finiteMomentGram 4 (restartFourSelectedSpectrum d q₀) wQ).det ≠ 0 := by
    simpa only [wQ] using
      restartFourEmbeddedWeightQ_momentGram_det_ne_zero_of_certificate hd hq₀
  have hzeroQ :
      (canonicalMonicPolynomial 4
        (restartFourSelectedSpectrum d q₀) wQ).eval 0 ≠ 0 := by
    rw [← restartFourQ_eq_canonicalMonicPolynomial_embeddedWeightQ
      hfactor hcore hdetQ]
    exact restartFourQ_eval_zero_ne_of_mem hq₀
  have henergyQ : canonicalResidualEnergy 4
      (restartFourSelectedSpectrum d q₀) wQ ≠ 0 := by
    rw [show canonicalResidualEnergy 4
        (restartFourSelectedSpectrum d q₀) wQ =
      ((restartFourQ q₀).eval 0)⁻¹ ^ 2 * restartFourC by
        simpa only [wQ] using
          restartFourCanonicalResidualEnergy_embeddedWeightQ
            hfactor hcore hdetQ]
    exact mul_ne_zero
      (pow_ne_zero 2
        (inv_ne_zero (restartFourQ_eval_zero_ne_of_mem hq₀)))
      (by norm_num [restartFourC])
  have hq : AnalyticAt ℝ
      (fun qz : ℝ × RestartFourState ↦ qz.1) p := analyticAt_fst
  have hlam (i : Fin 8) : AnalyticAt ℝ
      (fun qz : ℝ × RestartFourState ↦
        restartFourSelectedSpectrum d qz.1 i) p := by
    change AnalyticAt ℝ
      ((fun q ↦ restartFourSelectedSpectrum d q i) ∘
        fun qz : ℝ × RestartFourState ↦ qz.1) p
    exact (restartFourSelectedSpectrum_analyticAt_of_certificate hd i).comp
      (f := fun qz : ℝ × RestartFourState ↦ qz.1) hq
  have hodd : AnalyticAt ℝ odd p := by
    simpa only [odd, p, q₀, z₀] using
      restartFourCurrentNextWeight_analyticAt hd
  have hoddCoord (i : Fin 8) : AnalyticAt ℝ
      (fun qz : ℝ × RestartFourState ↦ odd qz i) p := by
    let proj : RestartFourWeight →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ odd) p
    exact (proj.analyticAt _).comp hodd
  have hoddBase : odd p = wQ := by
    simpa only [odd, p, q₀, z₀, wQ] using
      restartFourCurrentNextWeight_base hd
  have henergy : AnalyticAt ℝ
      (fun qz : ℝ × RestartFourState ↦
        canonicalResidualEnergy 4
          (restartFourSelectedSpectrum d qz.1) (odd qz)) p :=
    analyticAt_canonicalResidualEnergy_comp 4
      (fun qz : ℝ × RestartFourState ↦
        restartFourSelectedSpectrum d qz.1) odd hlam hoddCoord
      (by simpa only [p, hoddBase] using hdetQ)
      (by simpa only [p, hoddBase] using hzeroQ)
  have eenergy : ∀ᶠ qz in nhds p,
      canonicalResidualEnergy 4
        (restartFourSelectedSpectrum d qz.1) (odd qz) ≠ 0 := by
    apply henergy.continuousAt.eventually_ne
    simpa only [p, hoddBase] using henergyQ
  change ∀ᶠ qz in nhds p, _
  filter_upwards [eenergy] with qz he
  simpa only [restartFourCurrentReturnedWeight,
    restartFourSelectedSquaredWeightReturn,
    restartFourCurrentNextWeight, odd] using
      (generalSquaredWeightMap_sum he)

/-- External returned-weight entries are exactly the two external scalar
coordinates of the certified current return. -/
theorem restartFourCurrentReturnedWeight_external
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (qz : ℝ × RestartFourState) (g : Fin 2) :
    restartFourCurrentReturnedWeight hd qz
        (restartFourSelectedExternalIndex g) =
      restartFourCurrentCertifiedIntrinsicScalarReturn d hd qz.1 qz.2
        (restartFourScalarExternalIndex g) := by
  fin_cases g <;> rfl

@[simp] theorem restartFourCurrentReturnedWeight_base
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    restartFourCurrentReturnedWeight hd
        (d.qStar, restartFourLeadingEquilibrium d d.qStar) =
      restartFourEmbeddedWeightP d d.qStar (d.alpha d.qStar) := by
  have hq : d.qStar ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  have hdata := hd.2.2.2.2.2.1 d.qStar hq
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d d.qStar) :=
    (hdata.1.1.comp hcoreIndex).injective
  have hdetP :=
    restartFourEmbeddedWeightP_momentGram_det_ne_zero_of_certificate hd hq
  have hdetQ :=
    restartFourEmbeddedWeightQ_momentGram_det_ne_zero_of_certificate hd hq
  unfold restartFourCurrentReturnedWeight
  rw [restartFourCurrentIntrinsicScalarChartToWeight_base hd]
  exact restartFourSelectedSquaredWeightReturn_embeddedWeightP
    hdata.2.2.1 hcore hdetP hdetQ restartFourP_eval_zero_ne
      (restartFourQ_eval_zero_ne_of_mem hq)

/-- The open core-decoder conditions appearing in exact logarithmic chart
covariance.  Positivity and mass-one normalization of the two external
coordinates are recorded separately below, since positivity necessarily
degenerates at the limiting scale `t = 0`. -/
structure RestartFourCurrentExactChartCoreRegularData
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (w : RestartFourWeight) : Prop where
  core_injective : Function.Injective (restartFourCoreRoot d q)
  remaining_ne : 1 - w 6 - w 7 ≠ 0
  gram_det_ne :
    (finiteMomentGram 4 (restartFourCoreRoot d q)
      (restartFourIntrinsicNormalizeCoreWeight w)).det ≠ 0
  recovered_scale_ne :
    degreeFourRecoveredScale (restartFourCoreRoot d q)
      (restartFourIntrinsicNormalizeCoreWeight w) ≠ 0
  recovered_eval_ne : ∀ i : Fin 6,
    (degreeFourRecoveredPolynomial (restartFourCoreRoot d q)
      (restartFourIntrinsicNormalizeCoreWeight w)).eval
        (restartFourCoreRoot d q i) ≠ 0
  phase_source :
    (q, restartFourPhaseWeightToCoefficientChart d q
      (restartFourIntrinsicNormalizeCoreWeight w)) ∈
        (restartFourPhaseCoordinateJointHomeomorph hd).source

set_option maxHeartbeats 2400000 in
/-- All non-positivity regular-locus hypotheses of exact current-chart
covariance hold on one neighborhood of the returned fixed-sheet weight. -/
theorem restartFourCurrentExactChartCoreRegular_eventually
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ qw in nhds
        (d.qStar,
          restartFourEmbeddedWeightP d d.qStar (d.alpha d.qStar)),
      RestartFourCurrentExactChartCoreRegularData d hd qw.1 qw.2 := by
  let q₀ := d.qStar
  let a₀ := d.alpha q₀
  let wp := restartFourWeightP d q₀ a₀
  let wP := restartFourEmbeddedWeightP d q₀ a₀
  let c₀ := restartFourPhaseCoefficientBase a₀
  let p : ℝ × RestartFourWeight := (q₀, wP)
  let core : (ℝ × RestartFourWeight) → RestartFourCoreWeight :=
    fun qw ↦ restartFourIntrinsicNormalizeCoreWeight qw.2
  have hq₀ : q₀ ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  have hdata := hd.2.2.2.2.2.1 q₀ hq₀
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore₀ : Function.Injective (restartFourCoreRoot d q₀) :=
    (hdata.1.1.comp hcoreIndex).injective
  have hfactor : restartFourFminus q₀ =
      restartFourH d q₀ * restartFourDelta d q₀ := hdata.2.2.1
  have hdet₀ :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀) wp).det ≠ 0 :=
    restartFourWeightP_momentGram_det_ne_zero_of_certificate hd hq₀
  have hnormalize : AnalyticAt ℝ core p := by
    change AnalyticAt ℝ
      (restartFourIntrinsicNormalizeCoreWeight ∘ Prod.snd) p
    exact (restartFourIntrinsicNormalizeCoreWeight_analyticAt_embeddedWeightP
      d q₀ a₀).comp_of_eq analyticAt_snd rfl
  have hnormalizeBase : core p = wp := by
    dsimp only [core, p, wP, wp]
    exact restartFourIntrinsicNormalizeCoreWeight_embeddedWeightP d q₀ a₀
  have hq : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦ qw.1) p := analyticAt_fst
  have hlam (i : Fin 6) : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        restartFourCoreRoot d qw.1 i) p := by
    change AnalyticAt ℝ
      ((fun q ↦ restartFourCoreRoot d q i) ∘
        fun qw : ℝ × RestartFourWeight ↦ qw.1) p
    exact (restartFourCoreRoot_analyticAt_of_certificate hd i).comp
      (f := fun qw : ℝ × RestartFourWeight ↦ qw.1) hq
  have hw (i : Fin 6) : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦ core qw i) p := by
    let proj : RestartFourCoreWeight →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ core) p
    exact (proj.analyticAt _).comp hnormalize
  have adet : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        (finiteMomentGram 4 (restartFourCoreRoot d qw.1)
          (core qw)).det) p :=
    analyticAt_finiteMomentGram_comp_det 4
      (fun qw : ℝ × RestartFourWeight ↦
        restartFourCoreRoot d qw.1) core hlam hw
  have aeval (i : Fin 6) : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        (canonicalMonicPolynomial 4 (restartFourCoreRoot d qw.1)
          (core qw)).eval (restartFourCoreRoot d qw.1 i)) p :=
    analyticAt_canonicalMonicPolynomial_comp_eval 4
      (fun qw : ℝ × RestartFourWeight ↦
        restartFourCoreRoot d qw.1) core
      (fun qw : ℝ × RestartFourWeight ↦
        restartFourCoreRoot d qw.1 i) hlam hw (hlam i)
      (by simpa only [hnormalizeBase] using hdet₀)
  have ascale : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        degreeFourRecoveredScale (restartFourCoreRoot d qw.1)
          (core qw)) p := by
    unfold degreeFourRecoveredScale degreeFourRecoveredPolynomial
    apply Finset.univ.analyticAt_fun_sum
    intro i _hi
    exact ((hw i).mul (aeval i)).mul ((hlam i).pow 4)
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  have hPeval (i : Fin 6) :
      restartFourP.eval (restartFourCoreRoot d q₀ i) ≠ 0 := by
    intro hp
    have hprod := restartFour_coreRoot_product_eq_C hfactor i
    rw [hp, zero_mul] at hprod
    exact hC hprod.symm
  have hnormalizer :=
    (restartFourPhaseCoefficientWeight_P_eq_weightP
      (a := a₀) hfactor hcore₀).1
  have hweight :=
    (restartFourPhaseCoefficientWeight_P_eq_weightP
      (a := a₀) hfactor hcore₀).2
  have hdetPhase :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourPhaseCoefficientWeight d q₀ a₀ restartFourP)).det ≠ 0 := by
    rw [hweight]
    exact hdet₀
  have hscaleEq := restartFourPhaseCoefficientWeight_recoveredScale
    hcore₀ restartFourP_isMonicOfDegree hPeval hdetPhase
  have hscale₀ :
      degreeFourRecoveredScale (restartFourCoreRoot d q₀) wp ≠ 0 := by
    dsimp only [wp]
    rw [← hweight, hscaleEq, hnormalizer]
    exact hC
  have hcanonical₀ : canonicalMonicPolynomial 4
      (restartFourCoreRoot d q₀) wp = restartFourP := by
    dsimp only [wp]
    rw [← hweight]
    exact (restartFourPhasePolynomial_eq_canonicalMonicPolynomial
      hcore₀ restartFourP_isMonicOfDegree hPeval hdetPhase).symm
  have hremaining : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        1 - qw.2 6 - qw.2 7) p := by
    have hcoord (i : Fin 8) : AnalyticAt ℝ
        (fun qw : ℝ × RestartFourWeight ↦ qw.2 i) p := by
      let proj : RestartFourWeight →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) i
      change AnalyticAt ℝ (proj ∘ Prod.snd) p
      exact (proj.analyticAt _).comp analyticAt_snd
    exact (analyticAt_const.sub (hcoord 6)).sub (hcoord 7)
  have eremaining : ∀ᶠ qw in nhds p,
      1 - qw.2 6 - qw.2 7 ≠ 0 := by
    apply hremaining.continuousAt.eventually_ne
    simp [p, wP, restartFourEmbeddedWeightP]
  have edet : ∀ᶠ qw in nhds p,
      (finiteMomentGram 4 (restartFourCoreRoot d qw.1)
        (core qw)).det ≠ 0 := by
    apply adet.continuousAt.eventually_ne
    simpa only [p, hnormalizeBase] using hdet₀
  have escale : ∀ᶠ qw in nhds p,
      degreeFourRecoveredScale (restartFourCoreRoot d qw.1)
        (core qw) ≠ 0 := by
    apply ascale.continuousAt.eventually_ne
    simpa only [p, hnormalizeBase] using hscale₀
  have eeval : ∀ᶠ qw in nhds p, ∀ i : Fin 6,
      (degreeFourRecoveredPolynomial (restartFourCoreRoot d qw.1)
        (core qw)).eval (restartFourCoreRoot d qw.1 i) ≠ 0 := by
    rw [eventually_all]
    intro i
    apply (aeval i).continuousAt.eventually_ne
    simpa only [p, hnormalizeBase, degreeFourRecoveredPolynomial,
      hcanonical₀] using hPeval i
  have ecoefficient : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        restartFourPhaseWeightToCoefficientChart d qw.1 (core qw)) p := by
    exact (restartFourPhaseWeightToCoefficientChart_joint_analyticAt_of_certificate
      hd).comp_of_eq (hq.prod hnormalize) (by
        apply Prod.ext
        · rfl
        · exact hnormalizeBase)
  have ecoefficientBase :
      restartFourPhaseWeightToCoefficientChart d p.1 (core p) = c₀ := by
    rw [hnormalizeBase]
    simpa only [p, q₀, wp, c₀, a₀] using
      restartFourPhaseWeightToCoefficientChart_weightP_of_certificate hd
  have esource : ∀ᶠ qw in nhds p,
      (qw.1, restartFourPhaseWeightToCoefficientChart d qw.1 (core qw)) ∈
        (restartFourPhaseCoordinateJointHomeomorph hd).source := by
    have ht : Tendsto
        (fun qw : ℝ × RestartFourWeight ↦
          (qw.1, restartFourPhaseWeightToCoefficientChart d qw.1 (core qw)))
        (nhds p) (nhds (q₀, c₀)) := by
      have ha := (hq.prod ecoefficient).continuousAt
      have hbase :
        ((fun qw : ℝ × RestartFourWeight ↦
          (qw.1, restartFourPhaseWeightToCoefficientChart d qw.1 (core qw))) p) =
            (q₀, c₀) := by
          apply Prod.ext
          · rfl
          · exact ecoefficientBase
      rw [← hbase]
      exact ha
    exact ht.eventually
      ((restartFourPhaseCoordinateJointHomeomorph hd).open_source.mem_nhds
        (restartFourPhaseCoordinateJointBase_mem_source hd))
  have eqmem : ∀ᶠ qw in nhds p, qw.1 ∈ restartFourQInterval :=
    continuousAt_fst.eventually (restartFour_eventually_parameter_mem hd)
  change ∀ᶠ qw in nhds p, _
  filter_upwards [eqmem, eremaining, edet, escale, eeval, esource] with
      qw hqmem hrem hdet hscale heval hsource
  exact {
    core_injective := restartFourCoreRoot_injective_of_certificate hd hqmem
    remaining_ne := hrem
    gram_det_ne := hdet
    recovered_scale_ne := hscale
    recovered_eval_ne := heval
    phase_source := hsource }

/-- The external entries represented by a rescaled logarithmic point are a
positive amplitude times `t²` and an exponential. -/
theorem restartFourCurrentRescaledPhysicalPoint_external
    (d : RestartFourAlgebraicData)
    (pt : RestartFourRescaledParameter) (g : Fin 2) :
    (restartFourCurrentRescaledPhysicalPoint d pt).2
        (restartFourScalarExternalIndex g) =
      pt.2 ^ 2 *
        (d.amplitude pt.1.1 g *
          Real.exp (pt.1.2 (restartFourScalarExternalIndex g))) := by
  fin_cases g <;>
    simp [restartFourCurrentRescaledPhysicalPoint,
      restartFourCurrentPhysicalWeightedScaleInput,
      restartFourCurrentRescaledWeightedInput,
      restartFourCurrentRescaledPassive,
      restartFourCurrentQAFromOffset,
      restartFourCurrentRescaledExternalDirection,
      restartFourCurrentParametricPhysicalState,
      restartFourScalarExternalIndex]

/-- The complete regularity package required by exact logarithmic chart
covariance. -/
structure RestartFourCurrentExactChartRegularData
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (w : RestartFourWeight) : Prop
    extends RestartFourCurrentExactChartCoreRegularData d hd q w where
  amplitude_pos : ∀ g : Fin 2, 0 < d.amplitude q g
  weight_sum : ∑ i, w i = 1
  external_pos : 0 < w 6 ∧ 0 < w 7

set_option maxHeartbeats 2400000 in
/-- One uniform rescaled neighborhood supplies every hypothesis of exact
current logarithmic chart covariance at every nonzero scale. -/
theorem restartFourCurrentExactChartRegular_eventually_rescaled
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ pt in nhds
        ((d.qStar, restartFourLeadingEquilibrium d d.qStar), 0),
      pt.2 ≠ 0 →
        RestartFourCurrentExactChartRegularData d hd
          (restartFourCurrentRescaledPhysicalPoint d pt).1
          (restartFourCurrentReturnedWeight hd
            (restartFourCurrentRescaledPhysicalPoint d pt)) := by
  let base : RestartFourRescaledParameter :=
    ((d.qStar, restartFourLeadingEquilibrium d d.qStar), 0)
  let physical := restartFourCurrentRescaledPhysicalPoint d
  let returned : RestartFourRescaledParameter → RestartFourWeight :=
    fun pt ↦ restartFourCurrentReturnedWeight hd (physical pt)
  have hphysical : AnalyticAt ℝ physical base := by
    simpa only [physical, base] using
      restartFourCurrentRescaledPhysicalPoint_analyticAt hd
  have hphysicalBase : physical base =
      (d.qStar, restartFourLeadingEquilibrium d d.qStar) := by
    simpa only [physical, base] using
      restartFourCurrentRescaledPhysicalPoint_base d
  have hphysicalTendsto : Tendsto physical (nhds base)
      (nhds (d.qStar, restartFourLeadingEquilibrium d d.qStar)) := by
    rw [← hphysicalBase]
    exact hphysical.continuousAt
  have hreturned : AnalyticAt ℝ returned base := by
    change AnalyticAt ℝ
      (restartFourCurrentReturnedWeight hd ∘ physical) base
    exact (restartFourCurrentReturnedWeight_analyticAt hd).comp_of_eq
      hphysical hphysicalBase
  have hreturnedBase : returned base =
      restartFourEmbeddedWeightP d d.qStar (d.alpha d.qStar) := by
    dsimp only [returned]
    rw [hphysicalBase]
    exact restartFourCurrentReturnedWeight_base hd
  have hpairTendsto : Tendsto
      (fun pt ↦ ((physical pt).1, returned pt)) (nhds base)
      (nhds (d.qStar,
        restartFourEmbeddedWeightP d d.qStar (d.alpha d.qStar))) := by
    have ha : AnalyticAt ℝ
        (fun pt ↦ ((physical pt).1, returned pt)) base :=
      (analyticAt_fst.comp hphysical).prod hreturned
    have hb : ((physical base).1, returned base) =
        (d.qStar,
          restartFourEmbeddedWeightP d d.qStar (d.alpha d.qStar)) := by
      rw [hphysicalBase, hreturnedBase]
    rw [← hb]
    exact ha.continuousAt
  have ecore : ∀ᶠ pt in nhds base,
      RestartFourCurrentExactChartCoreRegularData d hd
        (physical pt).1 (returned pt) :=
    hpairTendsto.eventually
      (restartFourCurrentExactChartCoreRegular_eventually hd)
  have esum : ∀ᶠ pt in nhds base,
      ∑ i, returned pt i = 1 :=
    hphysicalTendsto.eventually
      (restartFourCurrentReturnedWeight_sum_eventually hd)
  have edynamic : ∀ᶠ pt in nhds base,
      (∀ g : Fin 2, 0 < d.amplitude pt.1.1 g) ∧
      (∀ h : Fin 2,
        restartFourCurrentCertifiedIntrinsicScalarReturn d hd
            (physical pt).1 (physical pt).2
            (restartFourScalarExternalIndex h) =
          (physical pt).2 (restartFourScalarExternalIndex h) *
            restartFourCurrentPhysicalExternalMultiplier d hd
              (physical pt).1 (physical pt).2 h) ∧
      (∀ h : Fin 2, 0 <
        restartFourCurrentPhysicalExternalMultiplier d hd
          (physical pt).1 (physical pt).2 h) := by
    simpa only [base, physical] using
      restartFourCurrentRescaledPhysicalPoint_eventually_regular hd
  change ∀ᶠ pt in nhds base, _
  filter_upwards [ecore, esum, edynamic] with pt hcore hsum hdynamic
  intro ht
  have hinput (g : Fin 2) :
      0 < (physical pt).2 (restartFourScalarExternalIndex g) := by
    rw [show physical pt = restartFourCurrentRescaledPhysicalPoint d pt by rfl,
      restartFourCurrentRescaledPhysicalPoint_external]
    exact mul_pos (sq_pos_of_ne_zero ht)
      (mul_pos (by
        simpa only [restartFourCurrentRescaledPhysicalPoint_fst]
          using hdynamic.1 g) (Real.exp_pos _))
  have houtput (g : Fin 2) :
      0 < returned pt (restartFourSelectedExternalIndex g) := by
    rw [show returned pt = restartFourCurrentReturnedWeight hd (physical pt) by rfl,
      restartFourCurrentReturnedWeight_external, hdynamic.2.1 g]
    exact mul_pos (hinput g) (hdynamic.2.2 g)
  refine {
    toRestartFourCurrentExactChartCoreRegularData := hcore
    amplitude_pos := ?_
    weight_sum := hsum
    external_pos := ?_ }
  · intro g
    simpa only [restartFourCurrentRescaledPhysicalPoint_fst, physical] using
      hdynamic.1 g
  · constructor
    · simpa [restartFourSelectedExternalIndex] using houtput 0
    · simpa [restartFourSelectedExternalIndex] using houtput 1

/-- Final exact shadowing construction form: throughout one rescaled neighborhood,
every represented discrete scale satisfies returned-weight
covariance. No regularity hypotheses remain at the call site. -/
theorem restartFourCurrentExactLogRescaledReturn_weight_covariance_eventually
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ pt in nhds
        ((d.qStar, restartFourLeadingEquilibrium d d.qStar), 0),
      ∀ (n : ℕ), 1 ≤ n → pt.2 = (n : ℝ)⁻¹ →
        restartFourCurrentIntrinsicLogChartToWeight hd pt.1.1
            (restartFourLogChartScale d pt.1.1 (n + 1)
              (restartFourCurrentExactLogRescaledReturn d hd
                pt.1.1 n pt.1.2)) =
          restartFourSelectedSquaredWeightReturn d pt.1.1
            (restartFourCurrentIntrinsicLogChartToWeight hd pt.1.1
              (restartFourLogChartScale d pt.1.1 n pt.1.2)) := by
  let base : RestartFourRescaledParameter :=
    ((d.qStar, restartFourLeadingEquilibrium d d.qStar), 0)
  filter_upwards [restartFourCurrentExactChartRegular_eventually_rescaled hd]
      with pt hregular
  intro n hn ht
  have ht0 : pt.2 ≠ 0 := by
    rw [ht]
    positivity
  have hdata := hregular ht0
  let w := restartFourSelectedSquaredWeightReturn d pt.1.1
    (restartFourCurrentIntrinsicLogChartToWeight hd pt.1.1
      (restartFourLogChartScale d pt.1.1 n pt.1.2))
  have hw : restartFourCurrentReturnedWeight hd
      (restartFourCurrentRescaledPhysicalPoint d pt) = w := by
    rw [show pt = ((pt.1.1, pt.1.2), (n : ℝ)⁻¹) by
      apply Prod.ext
      · rfl
      · exact ht]
    rw [restartFourCurrentRescaledPhysicalPoint_discrete d pt.1.1 hn pt.1.2]
    rfl
  have hdata' : RestartFourCurrentExactChartRegularData d hd pt.1.1 w := by
    simpa only [restartFourCurrentRescaledPhysicalPoint_fst, hw] using hdata
  exact restartFourCurrentExactLogRescaledReturn_weight_covariance hd
    hdata'.amplitude_pos hdata'.core_injective n pt.1.2
    hdata'.weight_sum hdata'.external_pos hdata'.remaining_ne
    hdata'.gram_det_ne hdata'.recovered_scale_ne
    hdata'.recovered_eval_ne hdata'.phase_source

end

end ProofProject
