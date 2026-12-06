module

public import ProofProject.RestartFourIntrinsicScalarJointDecoder

@[expose] public section


/-!
# Joint analyticity of the intrinsic restart-four return

This packages the certificate-selected intrinsic chart and composes it with
the two-block squared-weight map and the joint decoder.
-/

namespace ProofProject

noncomputable section

open Polynomial

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourWeight" => (Fin 8 → ℝ)

/-- The intrinsic scalar return with all regular-locus witnesses
selected canonically from the algebraic certificate. -/
def restartFourCertifiedIntrinsicScalarReturn
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (z : RestartFourState) : RestartFourState :=
  let q₀ := d.qStar
  let a₀ := d.alpha q₀
  let hq₀ : q₀ ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  let hdata := hd.2.2.2.2.2.1 q₀ hq₀
  let hfactor₀ := hdata.2.2.1
  let hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  let hcore₀ : Function.Injective (restartFourCoreRoot d q₀) :=
    (hdata.1.1.comp hcoreIndex).injective
  let hdetQ₀ :=
    restartFourWeightQ_momentGram_det_ne_zero_of_certificate hd hq₀
  restartFourIntrinsicScalarExactChartReturn
    hq₀ hfactor₀ hcore₀ hdetQ₀ q z

/-- The certificate-selected intrinsic return fixes the critical
equilibrium at the certified parameter. -/
theorem restartFourCertifiedIntrinsicScalarReturn_equilibrium
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    restartFourCertifiedIntrinsicScalarReturn d hd d.qStar
        (restartFourLeadingEquilibrium d d.qStar) =
      restartFourLeadingEquilibrium d d.qStar := by
  let q₀ := d.qStar
  let a₀ := d.alpha q₀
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
  have hdetCoreP :=
    restartFourWeightP_momentGram_det_ne_zero_of_certificate hd hq₀
  have hdetCoreQ :=
    restartFourWeightQ_momentGram_det_ne_zero_of_certificate hd hq₀
  have hdetP :=
    restartFourEmbeddedWeightP_momentGram_det_ne_zero_of_certificate hd hq₀
  have hdetQ :=
    restartFourEmbeddedWeightQ_momentGram_det_ne_zero_of_certificate hd hq₀
  have hzeroQ : (restartFourQ q₀).eval 0 ≠ 0 :=
    restartFourQ_eval_zero_ne_of_mem hq₀
  rw [restartFourCertifiedIntrinsicScalarReturn]
  exact restartFourIntrinsicScalarExactChartReturn_equilibrium
    hq₀ hfactor hcore hdetCoreP hdetCoreQ hdetP hdetQ
      restartFourP_eval_zero_ne hzeroQ rfl

set_option maxHeartbeats 800000 in
/-- The intrinsic scalar return is jointly analytic in the spectral
parameter and scalar state at the certified critical equilibrium. -/
theorem restartFourCertifiedIntrinsicScalarReturn_joint_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ
      (fun qz : ℝ × RestartFourState ↦
        restartFourCertifiedIntrinsicScalarReturn d hd qz.1 qz.2)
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
  have hdetCoreQ :=
    restartFourWeightQ_momentGram_det_ne_zero_of_certificate hd hq₀
  have hdetP :
      (finiteMomentGram 4 (restartFourSelectedSpectrum d q₀) wP).det ≠ 0 := by
    simpa only [wP] using
      restartFourEmbeddedWeightP_momentGram_det_ne_zero_of_certificate hd hq₀
  have hdetQ :
      (finiteMomentGram 4 (restartFourSelectedSpectrum d q₀) wQ).det ≠ 0 := by
    simpa only [wQ] using
      restartFourEmbeddedWeightQ_momentGram_det_ne_zero_of_certificate hd hq₀
  have hchartBase :
      restartFourIntrinsicScalarChartToWeight
          hq₀ hfactor hcore hdetCoreQ q₀ z₀ = wP := by
    exact restartFourIntrinsicScalarChartToWeight_base
      hq₀ hfactor hcore hdetCoreQ rfl
  have hchart : AnalyticAt ℝ
      (fun qz : ℝ × RestartFourState ↦
        restartFourIntrinsicScalarChartToWeight
          hq₀ hfactor hcore hdetCoreQ qz.1 qz.2) p := by
    exact restartFourIntrinsicScalarChartToWeight_joint_analyticAt
      hq₀ hfactor hcore hdetCoreQ rfl
      (restartFourCriticalB_analyticAt_of_certificate hd)
      (restartFourPhaseCoefficientChartToWeight_joint_analyticAt_of_certificate hd)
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
        restartFourIntrinsicScalarChartToWeight
          hq₀ hfactor hcore hdetCoreQ qz.1 qz.2 i) p := by
    let proj : RestartFourWeight →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ
      (proj ∘ fun qz : ℝ × RestartFourState ↦
        restartFourIntrinsicScalarChartToWeight
          hq₀ hfactor hcore hdetCoreQ qz.1 qz.2) p
    exact (proj.analyticAt _).comp hchart
  have hreturn : AnalyticAt ℝ
      (fun qz : ℝ × RestartFourState ↦
        restartFourSelectedSquaredWeightReturn d qz.1
          (restartFourIntrinsicScalarChartToWeight
            hq₀ hfactor hcore hdetCoreQ qz.1 qz.2)) p := by
    unfold restartFourSelectedSquaredWeightReturn
    apply analyticAt_generalSquaredWeightReturn_comp 4
      (fun qz : ℝ × RestartFourState ↦
        restartFourSelectedSpectrum d qz.1)
      (fun qz : ℝ × RestartFourState ↦
        restartFourIntrinsicScalarChartToWeight
          hq₀ hfactor hcore hdetCoreQ qz.1 qz.2)
      hlam hw
    · simpa only [p, hchartBase] using hdetP
    · simpa only [p, hchartBase] using hzeroP
    · simpa only [p, hchartBase] using henergyP
    · simpa only [p, hchartBase, hmap] using hdetQ
    · simpa only [p, hchartBase, hmap] using hzeroQ
    · simpa only [p, hchartBase, hmap] using henergyQ
  have hreturnBase :
      restartFourSelectedSquaredWeightReturn d q₀ wP = wP := by
    exact restartFourSelectedSquaredWeightReturn_embeddedWeightP
      hfactor hcore hdetP hdetQ restartFourP_eval_zero_ne
        (restartFourQ_eval_zero_ne_of_mem hq₀)
  have hdecoder : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        restartFourIntrinsicScalarWeightToChart d q₀ qw.1 qw.2)
      (q₀, wP) := by
    simpa only [q₀, a₀, wP] using
      restartFourIntrinsicScalarWeightToChart_joint_analyticAt_of_certificate hd
  have hpair : AnalyticAt ℝ
      (fun qz : ℝ × RestartFourState ↦
        (qz.1, restartFourSelectedSquaredWeightReturn d qz.1
          (restartFourIntrinsicScalarChartToWeight
            hq₀ hfactor hcore hdetCoreQ qz.1 qz.2))) p :=
    hq.prod hreturn
  have hfull := hdecoder.comp_of_eq hpair (by
    apply Prod.ext
    · rfl
    · rw [show p.1 = q₀ by rfl, show p.2 = z₀ by rfl,
        hchartBase]
      exact hreturnBase)
  change AnalyticAt ℝ
    (fun qz : ℝ × RestartFourState ↦
      restartFourIntrinsicScalarWeightToChart d q₀ qz.1
        (restartFourSelectedSquaredWeightReturn d qz.1
          (restartFourIntrinsicScalarChartToWeight
            hq₀ hfactor hcore hdetCoreQ qz.1 qz.2))) p at hfull
  simpa only [p, q₀, z₀,
    restartFourCertifiedIntrinsicScalarReturn,
    restartFourIntrinsicScalarExactChartReturn,
    restartFourExactChartReturn] using hfull

end

end ProofProject
