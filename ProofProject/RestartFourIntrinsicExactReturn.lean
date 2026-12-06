module

public import ProofProject.RestartFourIntrinsicScalarAnalyticity

@[expose] public section


/-!
# The two-block return in intrinsic scalar coordinates

The phase inverse is fixed at the certified base sheet `q₀`; the selected
spectrum and coefficient-to-weight formula still use the current parameter
`q`. This is the exact chart return, not an affine simplex surrogate.
-/

namespace ProofProject

noncomputable section

open Polynomial

local notation "RestartFourState" => (Fin 7 → ℝ)

/-- The selected two-block squared-weight return conjugated by the
translated intrinsic chart. -/
def restartFourIntrinsicScalarExactChartReturn
    {d : RestartFourAlgebraicData} {q₀ a₀ : ℝ}
    (hq₀ : q₀ ∈ restartFourQInterval)
    (hfactor₀ : restartFourFminus q₀ =
      restartFourH d q₀ * restartFourDelta d q₀)
    (hcore₀ : Function.Injective (restartFourCoreRoot d q₀))
    (hdetQ₀ :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourWeightQ d q₀ a₀)).det ≠ 0)
    (q : ℝ) (z : RestartFourState) : RestartFourState :=
  restartFourExactChartReturn d q
    (restartFourIntrinsicScalarChartToWeight
      hq₀ hfactor₀ hcore₀ hdetQ₀ q)
    (restartFourIntrinsicScalarWeightToChart d q₀ q) z

/-- At the base parameter, the intrinsic return fixes the certified
scalar equilibrium. -/
theorem restartFourIntrinsicScalarExactChartReturn_equilibrium
    {d : RestartFourAlgebraicData} {q₀ a₀ : ℝ}
    (hq₀ : q₀ ∈ restartFourQInterval)
    (hfactor₀ : restartFourFminus q₀ =
      restartFourH d q₀ * restartFourDelta d q₀)
    (hcore₀ : Function.Injective (restartFourCoreRoot d q₀))
    (hdetCoreP₀ :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourWeightP d q₀ a₀)).det ≠ 0)
    (hdetCoreQ₀ :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourWeightQ d q₀ a₀)).det ≠ 0)
    (hdetP₀ :
      (finiteMomentGram 4 (restartFourSelectedSpectrum d q₀)
        (restartFourEmbeddedWeightP d q₀ a₀)).det ≠ 0)
    (hdetQ₀ :
      (finiteMomentGram 4 (restartFourSelectedSpectrum d q₀)
        (restartFourEmbeddedWeightQ d q₀ a₀)).det ≠ 0)
    (hzeroP : restartFourP.eval 0 ≠ 0)
    (hzeroQ : (restartFourQ q₀).eval 0 ≠ 0)
    (halpha : d.alpha q₀ = a₀) :
    restartFourIntrinsicScalarExactChartReturn
        hq₀ hfactor₀ hcore₀ hdetCoreQ₀ q₀
          (restartFourLeadingEquilibrium d q₀) =
      restartFourLeadingEquilibrium d q₀ := by
  unfold restartFourIntrinsicScalarExactChartReturn
  unfold restartFourExactChartReturn
  rw [restartFourIntrinsicScalarChartToWeight_base
      hq₀ hfactor₀ hcore₀ hdetCoreQ₀ halpha,
    restartFourSelectedSquaredWeightReturn_embeddedWeightP
      hfactor₀ hcore₀ hdetP₀ hdetQ₀ hzeroP hzeroQ,
    restartFourIntrinsicScalarWeightToChart_base
      hq₀ hfactor₀ hcore₀ hdetCoreP₀ hdetCoreQ₀ halpha]

/-- The intrinsic return is analytic at its base equilibrium. -/
theorem restartFourIntrinsicScalarExactChartReturn_analyticAt_equilibrium
    {d : RestartFourAlgebraicData} {q₀ a₀ : ℝ}
    (hq₀ : q₀ ∈ restartFourQInterval)
    (hfactor₀ : restartFourFminus q₀ =
      restartFourH d q₀ * restartFourDelta d q₀)
    (hcore₀ : Function.Injective (restartFourCoreRoot d q₀))
    (hdetCoreP₀ :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourWeightP d q₀ a₀)).det ≠ 0)
    (hdetCoreQ₀ :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourWeightQ d q₀ a₀)).det ≠ 0)
    (hdetP₀ :
      (finiteMomentGram 4 (restartFourSelectedSpectrum d q₀)
        (restartFourEmbeddedWeightP d q₀ a₀)).det ≠ 0)
    (hdetQ₀ :
      (finiteMomentGram 4 (restartFourSelectedSpectrum d q₀)
        (restartFourEmbeddedWeightQ d q₀ a₀)).det ≠ 0)
    (hzeroP : restartFourP.eval 0 ≠ 0)
    (hzeroQ : (restartFourQ q₀).eval 0 ≠ 0)
    (halpha : d.alpha q₀ = a₀) :
    AnalyticAt ℝ
      (restartFourIntrinsicScalarExactChartReturn
        hq₀ hfactor₀ hcore₀ hdetCoreQ₀ q₀)
      (restartFourLeadingEquilibrium d q₀) := by
  let z₀ := restartFourLeadingEquilibrium d q₀
  let wP := restartFourEmbeddedWeightP d q₀ a₀
  let wQ := restartFourEmbeddedWeightQ d q₀ a₀
  have hchartBase :
      restartFourIntrinsicScalarChartToWeight
          hq₀ hfactor₀ hcore₀ hdetCoreQ₀ q₀ z₀ = wP := by
    exact restartFourIntrinsicScalarChartToWeight_base
      hq₀ hfactor₀ hcore₀ hdetCoreQ₀ halpha
  have hchart := restartFourIntrinsicScalarChartToWeight_analyticAt_base
    hq₀ hfactor₀ hcore₀ hdetCoreQ₀ halpha
  have hcanonicalP : canonicalMonicPolynomial 4
      (restartFourSelectedSpectrum d q₀) wP = restartFourP := by
    symm
    exact restartFourP_eq_canonicalMonicPolynomial_embeddedWeightP
      hfactor₀ hcore₀ hdetP₀
  have henergyP : canonicalResidualEnergy 4
      (restartFourSelectedSpectrum d q₀) wP ≠ 0 := by
    rw [show canonicalResidualEnergy 4
        (restartFourSelectedSpectrum d q₀) wP =
      (restartFourP.eval 0)⁻¹ ^ 2 * restartFourC by
        simpa only [wP] using
          restartFourCanonicalResidualEnergy_embeddedWeightP
            hfactor₀ hcore₀ hdetP₀]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hzeroP))
      (by norm_num [restartFourC])
  have hmap : generalSquaredWeightMap 4
      (restartFourSelectedSpectrum d q₀) wP = wQ := by
    simpa only [wP, wQ] using
      restartFourSquaredWeightMap_embeddedWeightP_eq_weightQ
        hfactor₀ hcore₀ hdetP₀ hzeroP
  have hcanonicalQ : canonicalMonicPolynomial 4
      (restartFourSelectedSpectrum d q₀) wQ = restartFourQ q₀ := by
    symm
    exact restartFourQ_eq_canonicalMonicPolynomial_embeddedWeightQ
      hfactor₀ hcore₀ hdetQ₀
  have henergyQ : canonicalResidualEnergy 4
      (restartFourSelectedSpectrum d q₀) wQ ≠ 0 := by
    rw [show canonicalResidualEnergy 4
        (restartFourSelectedSpectrum d q₀) wQ =
      ((restartFourQ q₀).eval 0)⁻¹ ^ 2 * restartFourC by
        simpa only [wQ] using
          restartFourCanonicalResidualEnergy_embeddedWeightQ
            hfactor₀ hcore₀ hdetQ₀]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hzeroQ))
      (by norm_num [restartFourC])
  have hreturn : AnalyticAt ℝ
      (fun w : Fin 8 → ℝ ↦
        restartFourSelectedSquaredWeightReturn d q₀ w) wP := by
    unfold restartFourSelectedSquaredWeightReturn
    apply analyticAt_generalSquaredWeightReturn 4
      (restartFourSelectedSpectrum d q₀)
    · exact hdetP₀
    · rw [hcanonicalP]
      exact hzeroP
    · exact henergyP
    · rw [hmap]
      exact hdetQ₀
    · rw [hmap, hcanonicalQ]
      exact hzeroQ
    · rw [hmap]
      exact henergyQ
  have hreturnAt : AnalyticAt ℝ
      (fun w : Fin 8 → ℝ ↦ restartFourSelectedSquaredWeightReturn d q₀ w)
      (restartFourIntrinsicScalarChartToWeight
        hq₀ hfactor₀ hcore₀ hdetCoreQ₀ q₀ z₀) := by
    rw [hchartBase]
    exact hreturn
  have hreturned : AnalyticAt ℝ
      (fun z : RestartFourState ↦
        restartFourSelectedSquaredWeightReturn d q₀
          (restartFourIntrinsicScalarChartToWeight
            hq₀ hfactor₀ hcore₀ hdetCoreQ₀ q₀ z)) z₀ := by
    change AnalyticAt ℝ
      ((fun w : Fin 8 → ℝ ↦ restartFourSelectedSquaredWeightReturn d q₀ w) ∘
        restartFourIntrinsicScalarChartToWeight
          hq₀ hfactor₀ hcore₀ hdetCoreQ₀ q₀) z₀
    exact hreturnAt.comp hchart
  have htwoBlockBase :
      restartFourSelectedSquaredWeightReturn d q₀
          (restartFourIntrinsicScalarChartToWeight
            hq₀ hfactor₀ hcore₀ hdetCoreQ₀ q₀ z₀) = wP := by
    rw [hchartBase]
    exact restartFourSelectedSquaredWeightReturn_embeddedWeightP
      hfactor₀ hcore₀ hdetP₀ hdetQ₀ hzeroP hzeroQ
  have hdecoder :=
    restartFourIntrinsicScalarWeightToChart_analyticAt_base
      hq₀ hfactor₀ hcore₀ hdetCoreP₀ hdetCoreQ₀ halpha
  have hdecoderAt : AnalyticAt ℝ
      (restartFourIntrinsicScalarWeightToChart d q₀ q₀)
      (restartFourSelectedSquaredWeightReturn d q₀
        (restartFourIntrinsicScalarChartToWeight
          hq₀ hfactor₀ hcore₀ hdetCoreQ₀ q₀ z₀)) := by
    rw [htwoBlockBase]
    exact hdecoder
  change AnalyticAt ℝ
    ((restartFourIntrinsicScalarWeightToChart d q₀ q₀) ∘
      (fun z : RestartFourState ↦
        restartFourSelectedSquaredWeightReturn d q₀
          (restartFourIntrinsicScalarChartToWeight
            hq₀ hfactor₀ hcore₀ hdetCoreQ₀ q₀ z))) z₀
  exact hdecoderAt.comp
    (f := fun z : RestartFourState ↦
      restartFourSelectedSquaredWeightReturn d q₀
        (restartFourIntrinsicScalarChartToWeight
          hq₀ hfactor₀ hcore₀ hdetCoreQ₀ q₀ z)) hreturned

/-- The certificate makes the four-by-four core `P` moment Gram matrix
invertible. -/
theorem restartFourWeightP_momentGram_det_ne_zero_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    (finiteMomentGram 4 (restartFourCoreRoot d q)
      (restartFourWeightP d q (d.alpha q))).det ≠ 0 := by
  rcases (hd.2.2.2.2.2.1 q hq) with
    ⟨hminus, _hplus, _hfactor, _halphaMem, _hcritical,
      _hcriticalUnique, _hdenom, hweights, _hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
      _hderivLower, _hderivUpper⟩
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d q) :=
    (hminus.1.comp hcoreIndex).injective
  let node : Fin 4 → Fin 6 := Fin.castAdd 2
  apply finiteMomentGram_det_ne_zero_of_positive_subsystem
    (restartFourCoreRoot d q)
    (restartFourWeightP d q (d.alpha q)) node
  · exact hcore.comp (Fin.castAdd_injective 4 2)
  · intro i
    exact le_of_lt <| lt_trans (by positivity : (0 : ℝ) < 1 / 2 ^ 19)
      (hweights i).1
  · intro i
    exact lt_trans (by positivity : (0 : ℝ) < 1 / 2 ^ 19)
      (hweights (node i)).1

/-- The certificate makes the four-by-four core `Q` moment Gram matrix
invertible. -/
theorem restartFourWeightQ_momentGram_det_ne_zero_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    (finiteMomentGram 4 (restartFourCoreRoot d q)
      (restartFourWeightQ d q (d.alpha q))).det ≠ 0 := by
  rcases (hd.2.2.2.2.2.1 q hq) with
    ⟨hminus, _hplus, _hfactor, _halphaMem, _hcritical,
      _hcriticalUnique, _hdenom, hweights, _hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
      _hderivLower, _hderivUpper⟩
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d q) :=
    (hminus.1.comp hcoreIndex).injective
  let node : Fin 4 → Fin 6 := Fin.castAdd 2
  apply finiteMomentGram_det_ne_zero_of_positive_subsystem
    (restartFourCoreRoot d q)
    (restartFourWeightQ d q (d.alpha q)) node
  · exact hcore.comp (Fin.castAdd_injective 4 2)
  · intro i
    exact le_of_lt <| lt_trans (by positivity : (0 : ℝ) < 1 / 2 ^ 19)
      (hweights i).2.1
  · intro i
    exact lt_trans (by positivity : (0 : ℝ) < 1 / 2 ^ 19)
      (hweights (node i)).2.1

/-- Certificate-specialized exact fixed point and analyticity of the intrinsic return at the Hopf base. -/
theorem restartFourIntrinsicScalarExactChartReturn_base_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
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
    let hdetCoreQ₀ :=
      restartFourWeightQ_momentGram_det_ne_zero_of_certificate hd hq₀
    restartFourIntrinsicScalarExactChartReturn
        hq₀ hfactor₀ hcore₀ hdetCoreQ₀ q₀
          (restartFourLeadingEquilibrium d q₀) =
        restartFourLeadingEquilibrium d q₀ ∧
      AnalyticAt ℝ
        (restartFourIntrinsicScalarExactChartReturn
          hq₀ hfactor₀ hcore₀ hdetCoreQ₀ q₀)
        (restartFourLeadingEquilibrium d q₀) := by
  dsimp only
  let hq₀ : d.qStar ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  let hdata := hd.2.2.2.2.2.1 d.qStar hq₀
  let hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  let hcore₀ : Function.Injective (restartFourCoreRoot d d.qStar) :=
    (hdata.1.1.comp hcoreIndex).injective
  let hfactor₀ := hdata.2.2.1
  let hdetCoreP₀ :=
    restartFourWeightP_momentGram_det_ne_zero_of_certificate hd hq₀
  let hdetCoreQ₀ :=
    restartFourWeightQ_momentGram_det_ne_zero_of_certificate hd hq₀
  let hdetP₀ :=
    restartFourEmbeddedWeightP_momentGram_det_ne_zero_of_certificate hd hq₀
  let hdetQ₀ :=
    restartFourEmbeddedWeightQ_momentGram_det_ne_zero_of_certificate hd hq₀
  constructor
  · exact restartFourIntrinsicScalarExactChartReturn_equilibrium
      hq₀ hfactor₀ hcore₀ hdetCoreP₀ hdetCoreQ₀ hdetP₀ hdetQ₀
        restartFourP_eval_zero_ne
        (restartFourQ_eval_zero_ne_of_mem hq₀) rfl
  · exact restartFourIntrinsicScalarExactChartReturn_analyticAt_equilibrium
      hq₀ hfactor₀ hcore₀ hdetCoreP₀ hdetCoreQ₀ hdetP₀ hdetQ₀
        restartFourP_eval_zero_ne
        (restartFourQ_eval_zero_ne_of_mem hq₀) rfl

end

end ProofProject
