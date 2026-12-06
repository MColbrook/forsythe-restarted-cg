module

public import ProofProject.RestartFourCertifiedFixedSheet

@[expose] public section


/-!
# Local regularity of the restart-four affine return

The simplified counterexample construction uses the affine weight
chart. This file discharges the regularity assumptions of that chart at the
certified fixed-sheet equilibrium directly from the specified algebraic
certificate.
-/

namespace ProofProject

noncomputable section

open Polynomial

local notation "RestartFourState" => (Fin 7 → ℝ)

/-- The two-block canonical return in the affine chart is analytic at
the certified fixed-sheet equilibrium. -/
theorem restartFourAffineExactChartReturn_analyticAt_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    AnalyticAt ℝ
      (fun c : RestartFourState ↦
        restartFourExactChartReturn d q
          (restartFourAffineChartToWeight d q (restartFourCriticalB d q))
          (restartFourAffineWeightToChart d q (restartFourCriticalB d q)) c)
      (restartFourLeadingEquilibrium d q) := by
  rcases (hd.2.2.2.2.2.1 q hq) with
    ⟨hminus, _hplus, hfactor, _halphaMem, _hcritical,
      _hcriticalUnique, _hdenom, _hweights, _hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
      _hderivLower, _hderivUpper⟩
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d q) :=
    (hminus.1.comp hcoreIndex).injective
  let wP := restartFourEmbeddedWeightP d q (d.alpha q)
  let wQ := restartFourEmbeddedWeightQ d q (d.alpha q)
  have hchart :
      restartFourAffineChartToWeight d q (restartFourCriticalB d q)
          (restartFourLeadingEquilibrium d q) = wP := by
    simpa only [wP] using
      restartFourAffineChartToWeight_leadingEquilibrium d q
  have hdetP :
      (finiteMomentGram 4 (restartFourSelectedSpectrum d q) wP).det ≠ 0 := by
    simpa only [wP] using
      restartFourEmbeddedWeightP_momentGram_det_ne_zero_of_certificate hd hq
  have hdetQ :
      (finiteMomentGram 4 (restartFourSelectedSpectrum d q) wQ).det ≠ 0 := by
    simpa only [wQ] using
      restartFourEmbeddedWeightQ_momentGram_det_ne_zero_of_certificate hd hq
  have hzeroP :
      (canonicalMonicPolynomial 4 (restartFourSelectedSpectrum d q) wP).eval 0
        ≠ 0 := by
    rw [← restartFourP_eq_canonicalMonicPolynomial_embeddedWeightP
      hfactor hcore hdetP]
    exact restartFourP_eval_zero_ne
  have henergyP :
      canonicalResidualEnergy 4 (restartFourSelectedSpectrum d q) wP ≠ 0 := by
    rw [show canonicalResidualEnergy 4 (restartFourSelectedSpectrum d q) wP =
        (restartFourP.eval 0)⁻¹ ^ 2 * restartFourC by
      simpa only [wP] using
        restartFourCanonicalResidualEnergy_embeddedWeightP
          hfactor hcore hdetP]
    exact mul_ne_zero
      (pow_ne_zero 2 (inv_ne_zero restartFourP_eval_zero_ne))
      (by norm_num [restartFourC])
  have hmap :
      generalSquaredWeightMap 4 (restartFourSelectedSpectrum d q) wP = wQ := by
    simpa only [wP, wQ] using
      restartFourSquaredWeightMap_embeddedWeightP_eq_weightQ
        hfactor hcore hdetP restartFourP_eval_zero_ne
  have hzeroQ :
      (canonicalMonicPolynomial 4 (restartFourSelectedSpectrum d q) wQ).eval 0
        ≠ 0 := by
    rw [← restartFourQ_eq_canonicalMonicPolynomial_embeddedWeightQ
      hfactor hcore hdetQ]
    exact restartFourQ_eval_zero_ne_of_mem hq
  have henergyQ :
      canonicalResidualEnergy 4 (restartFourSelectedSpectrum d q) wQ ≠ 0 := by
    rw [show canonicalResidualEnergy 4 (restartFourSelectedSpectrum d q) wQ =
        ((restartFourQ q).eval 0)⁻¹ ^ 2 * restartFourC by
      simpa only [wQ] using
        restartFourCanonicalResidualEnergy_embeddedWeightQ
          hfactor hcore hdetQ]
    exact mul_ne_zero
      (pow_ne_zero 2 (inv_ne_zero (restartFourQ_eval_zero_ne_of_mem hq)))
      (by norm_num [restartFourC])
  apply restartFourAffineExactChartReturn_analyticAt
  · simpa only [hchart] using hdetP
  · simpa only [hchart] using hzeroP
  · simpa only [hchart] using henergyP
  · simpa only [hchart, hmap] using hdetQ
  · simpa only [hchart, hmap] using hzeroQ
  · simpa only [hchart, hmap] using henergyQ

end

end ProofProject
