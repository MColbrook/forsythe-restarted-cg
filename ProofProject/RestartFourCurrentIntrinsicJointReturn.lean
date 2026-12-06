module

public import ProofProject.RestartFourCurrentIntrinsicAnalyticity
public import ProofProject.RestartFourIntrinsicFixedSheetBaseCertificate

@[expose] public section


/-!
# Joint analyticity of the current-parameter intrinsic return

This is the return: both directions of the intrinsic chart use
the phase-coordinate map at the current spectral parameter.
-/

namespace ProofProject

noncomputable section

open Polynomial

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourWeight" => (Fin 8 → ℝ)

set_option maxHeartbeats 1200000 in
/-- The intrinsic scalar return is jointly analytic at the
certified critical equilibrium. -/
theorem restartFourCurrentCertifiedIntrinsicScalarReturn_joint_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ
      (fun qz : ℝ × RestartFourState ↦
        restartFourCurrentCertifiedIntrinsicScalarReturn d hd qz.1 qz.2)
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
  have hreturn : AnalyticAt ℝ
      (fun qz : ℝ × RestartFourState ↦
        restartFourSelectedSquaredWeightReturn d qz.1
          (restartFourCurrentIntrinsicScalarChartToWeight
            hd qz.1 qz.2)) p := by
    unfold restartFourSelectedSquaredWeightReturn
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
  have hreturnBase :
      restartFourSelectedSquaredWeightReturn d q₀ wP = wP := by
    exact restartFourSelectedSquaredWeightReturn_embeddedWeightP
      hfactor hcore hdetP hdetQ restartFourP_eval_zero_ne
        (restartFourQ_eval_zero_ne_of_mem hq₀)
  have hdecoder : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        restartFourCurrentIntrinsicScalarWeightToChart d qw.1 qw.2)
      (q₀, wP) := by
    simpa only [q₀, a₀, wP] using
      restartFourCurrentIntrinsicScalarWeightToChart_joint_analyticAt hd
  have hpair : AnalyticAt ℝ
      (fun qz : ℝ × RestartFourState ↦
        (qz.1, restartFourSelectedSquaredWeightReturn d qz.1
          (restartFourCurrentIntrinsicScalarChartToWeight
            hd qz.1 qz.2))) p :=
    hq.prod hreturn
  have hfull := hdecoder.comp_of_eq hpair (by
    apply Prod.ext
    · rfl
    · rw [show p.1 = q₀ by rfl, show p.2 = z₀ by rfl,
        hchartBase]
      exact hreturnBase)
  change AnalyticAt ℝ
    (fun qz : ℝ × RestartFourState ↦
      restartFourCurrentIntrinsicScalarWeightToChart d qz.1
        (restartFourSelectedSquaredWeightReturn d qz.1
          (restartFourCurrentIntrinsicScalarChartToWeight
            hd qz.1 qz.2))) p at hfull
  simpa only [p, q₀, z₀,
    restartFourCurrentCertifiedIntrinsicScalarReturn,
    restartFourExactChartReturn] using hfull

end

end ProofProject
