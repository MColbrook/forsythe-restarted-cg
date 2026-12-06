module

public import ProofProject.RestartFourCurrentExternalScalarJetCertified

@[expose] public section


/-!
# The external multiplier jet in the current scalar chart

The phase-coordinate calculation identifies the differential of the
two-block external multiplier. Here it is transported through the current inverse chart. The result is the exact logarithmic jet
`ell_h U + D_h(B)` in the scalar coordinates used by the specified leading
field.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

local notation "RestartFourState" => (Fin 7 → ℝ)

set_option maxHeartbeats 6000000

/-- Analyticity of the intrinsic external multiplier at an arbitrary
regular fixed-sheet coefficient point. -/
theorem restartFourPhaseExternalMultiplier_analyticAt_base
    {d : RestartFourAlgebraicData} {q a : ℝ} (h : Fin 2)
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0) :
    AnalyticAt ℝ (restartFourPhaseExternalMultiplier d q h)
      (restartFourPhaseCoefficientBase a) := by
  let c₀ := restartFourPhaseCoefficientBase a
  let x := restartFourExternalRoot d q h
  let bcoeff := restartFourPhasePartnerLowerCoefficients d q
  let phase := restartFourPhaseCoordinateMap d q
  have hA : AnalyticAt ℝ
      (fun c : RestartFourPhaseCoefficientState ↦
        (generalMonicPolynomial 4 c.2).eval x) c₀ := by
    simp only [generalMonicPolynomial_eval, generalMonicEval,
      lowerPolynomialEval]
    apply analyticAt_const.add
    apply Finset.univ.analyticAt_fun_sum
    intro j _hj
    let proj : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    have hc : AnalyticAt ℝ
        (fun c : RestartFourPhaseCoefficientState ↦ c.2 j) c₀ := by
      change AnalyticAt ℝ (proj ∘ Prod.snd) c₀
      exact (proj.analyticAt _).comp analyticAt_snd
    exact hc.mul analyticAt_const
  have hb : AnalyticAt ℝ bcoeff c₀ := by
    simpa only [bcoeff, c₀] using
      restartFourPhasePartnerLowerCoefficients_analyticAt_base
        (d := d) (q := q) (a := a) hfactor hcore hdetQ
  have hB : AnalyticAt ℝ
      (fun c : RestartFourPhaseCoefficientState ↦
        (generalMonicPolynomial 4 (bcoeff c)).eval x) c₀ := by
    simp only [generalMonicPolynomial_eval, generalMonicEval,
      lowerPolynomialEval]
    apply analyticAt_const.add
    apply Finset.univ.analyticAt_fun_sum
    intro j _hj
    let proj : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    have hc : AnalyticAt ℝ
        (fun c : RestartFourPhaseCoefficientState ↦ bcoeff c j) c₀ := by
      change AnalyticAt ℝ (proj ∘ bcoeff) c₀
      exact (proj.analyticAt _).comp hb
    exact hc.mul analyticAt_const
  have hphase : AnalyticAt ℝ phase c₀ := by
    simpa only [phase, c₀] using
      restartFourPhaseCoordinateMap_analyticAt_base
        (d := d) (q := q) (a := a) hfactor hcore hdetQ
  have hCcoord : AnalyticAt ℝ
      (fun c : RestartFourPhaseCoefficientState ↦ (phase c).2 1) c₀ := by
    let proj : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) 1
    change AnalyticAt ℝ (proj ∘ Prod.snd ∘ phase) c₀
    exact (proj.analyticAt _).comp (analyticAt_snd.comp hphase)
  have hphaseBase : phase c₀ =
      (a, ![0, restartFourC, (restartFourH d q).coeff 0,
        (restartFourH d q).coeff 1]) := by
    simpa only [phase, c₀] using
      restartFourPhaseCoordinateMap_base
        (d := d) (q := q) (a := a) hfactor hcore hdetQ
  have hCne : (phase c₀).2 1 ≠ 0 := by
    rw [hphaseBase]
    norm_num [restartFourC]
  have hquot := (hA.mul hB).div hCcoord hCne
  have hsq := hquot.pow 2
  have hfun : restartFourPhaseExternalMultiplier d q h = fun c ↦
      (((generalMonicPolynomial 4 c.2).eval x *
          (generalMonicPolynomial 4 (bcoeff c)).eval x) /
        (phase c).2 1) ^ 2 := by
    funext c
    simp [restartFourPhaseExternalMultiplier,
      restartFourPhaseCoefficientPartner_eq_generalMonicPolynomial,
      bcoeff, phase, x]
  rw [hfun]
  exact hsq

/-- The external multiplier expressed in the current scalar chart
at the certified parameter. -/
def restartFourCurrentScalarExternalMultiplier
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (h : Fin 2) (z : RestartFourState) : ℝ :=
  restartFourPhaseExternalMultiplier d d.qStar h
    (restartFourCurrentPhaseCoordinateInverse hd d.qStar
      (restartFourIntrinsicPhaseState
        (restartFourCurrentIntrinsicScalarToRawState d d.qStar z)))

/-- The current-chart multiplier is analytic at the certified scalar fixed
sheet. -/
theorem restartFourCurrentScalarExternalMultiplier_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) (h : Fin 2) :
    AnalyticAt ℝ (restartFourCurrentScalarExternalMultiplier d hd h)
      (restartFourLeadingEquilibrium d d.qStar) := by
  let q := d.qStar
  let a := d.alpha q
  let z₀ := restartFourLeadingEquilibrium d q
  let c₀ := restartFourPhaseCoefficientBase a
  let phaseState : RestartFourState → RestartFourPhaseCoefficientState :=
    fun z ↦ restartFourIntrinsicPhaseState
      (restartFourCurrentIntrinsicScalarToRawState d q z)
  let joint : RestartFourState →
      ℝ × RestartFourPhaseCoefficientState := fun z ↦ (q, phaseState z)
  let coeff : RestartFourState → RestartFourPhaseCoefficientState := fun z ↦
    restartFourCurrentPhaseCoordinateInverse hd q (phaseState z)
  have hq : q ∈ restartFourQInterval := by
    simpa only [q] using hd.2.2.2.2.2.2.1
  have hdata := hd.2.2.2.2.2.1 q hq
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d q) :=
    (hdata.1.1.comp hcoreIndex).injective
  have hdetQ := restartFourWeightQ_momentGram_det_ne_zero_of_certificate hd hq
  have hphaseState : AnalyticAt ℝ phaseState z₀ := by
    apply AnalyticAt.prod
    · let proj : RestartFourState →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) 0
      change AnalyticAt ℝ proj z₀
      exact proj.analyticAt z₀
    · apply AnalyticAt.pi
      intro i
      fin_cases i
      · let proj : RestartFourState →L[ℝ] ℝ :=
          ContinuousLinearMap.proj (R := ℝ) 1
        change AnalyticAt ℝ proj z₀
        exact proj.analyticAt z₀
      · exact analyticAt_const.add
          ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 7)).analyticAt z₀)
          |>.sub analyticAt_const
      · exact analyticAt_const.add
          ((ContinuousLinearMap.proj (R := ℝ) (3 : Fin 7)).analyticAt z₀)
          |>.sub analyticAt_const
      · exact analyticAt_const.add
          ((ContinuousLinearMap.proj (R := ℝ) (4 : Fin 7)).analyticAt z₀)
          |>.sub analyticAt_const
  have hjoint : AnalyticAt ℝ joint z₀ :=
    analyticAt_const.prod hphaseState
  have hjointBase : joint z₀ =
      restartFourPhaseCoordinateJointMap d (q, c₀) := by
    change (q, restartFourIntrinsicPhaseState
      (restartFourCurrentIntrinsicScalarToRawState d q z₀)) = _
    rw [restartFourCurrentIntrinsicScalarToRawState_equilibrium]
    rw [restartFourIntrinsicLeadingEquilibrium,
      restartFourIntrinsicPhaseState_stateOfPhaseExternal]
    simpa only [q, a, c₀] using
      (restartFourPhaseCoordinateJointMap_base_eq_intrinsicBase hd).symm
  have hcoeff : AnalyticAt ℝ coeff z₀ := by
    exact (restartFourCurrentPhaseCoordinateInverse_joint_analyticAt_base hd
      ).comp_of_eq hjoint (by simpa only [joint, coeff] using hjointBase)
  have hcoeffBase : coeff z₀ = c₀ := by
    change restartFourCurrentPhaseCoordinateInverse hd q (phaseState z₀) = c₀
    have hj := congrArg Prod.snd hjointBase
    have hmap : phaseState z₀ =
        restartFourPhaseCoordinateMap d q c₀ := by
      simpa only [restartFourPhaseCoordinateJointMap] using hj
    rw [hmap]
    simpa only [q, a, c₀] using
      restartFourCurrentPhaseCoordinateInverse_apply_map_base hd
  have hmultiplier := restartFourPhaseExternalMultiplier_analyticAt_base h
    hdata.2.2.1 hcore hdetQ
  change AnalyticAt ℝ
    ((restartFourPhaseExternalMultiplier d q h) ∘ coeff) z₀
  exact hmultiplier.comp_of_eq hcoeff hcoeffBase

/-- Complete weight-one differential of the current external multiplier.
This is exactly the last line of two-restart expansion before taking the logarithm (the
base multiplier is one, so the logarithmic derivative is identical). -/
theorem fderiv_restartFourCurrentScalarExternalMultiplier_apply
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) (h : Fin 2)
    (u deltaC deltaH0 deltaH1 : ℝ) :
    (fderiv ℝ (restartFourCurrentScalarExternalMultiplier d hd h)
      (restartFourLeadingEquilibrium d d.qStar))
        ![0, u, deltaC, deltaH0, deltaH1, 0, 0] =
      restartFourEll d d.qStar (d.alpha d.qStar) h * u +
        restartFourDApply d d.qStar h ![deltaC, deltaH0, deltaH1] := by
  let q := d.qStar
  let a := d.alpha q
  let c₀ := restartFourPhaseCoefficientBase a
  let target : RestartFourPhaseCoefficientState :=
    (0, ![u, deltaC, deltaH0, deltaH1])
  have hq : q ∈ restartFourQInterval := by
    simpa only [q] using hd.2.2.2.2.2.2.1
  have hdata := hd.2.2.2.2.2.1 q hq
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d q) :=
    (hdata.1.1.comp hcoreIndex).injective
  have hdetQ := restartFourWeightQ_momentGram_det_ne_zero_of_certificate hd hq
  let L := restartFourPhaseCoordinateLinearEquiv hq hdata.2.2.1 hcore hdetQ
  let v : RestartFourPhaseCoefficientState := L.symm target
  have hv : (fderiv ℝ (restartFourPhaseCoordinateMap d q) c₀) v =
      target := by
    rw [← restartFourPhaseCoordinateLinearEquiv_toContinuousLinearMap
      hq hdata.2.2.1 hcore hdetQ]
    simp [L, v]
  let line : ℝ → RestartFourPhaseCoefficientState := fun s ↦ c₀ + s • v
  let phaseCurve : ℝ → RestartFourPhaseCoefficientState :=
    restartFourPhaseCoordinateMap d q ∘ line
  let scalarCurve : ℝ → RestartFourState := fun s ↦
    restartFourCurrentIntrinsicRawToScalarState d q
      (restartFourIntrinsicStateOfPhaseExternal (phaseCurve s) ![0, 0])
  let base := restartFourLeadingEquilibrium d q
  let direction : RestartFourState :=
    ![0, u, deltaC, deltaH0, deltaH1, 0, 0]
  have hline : HasDerivAt line v 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add c₀
  have hlineZero : line 0 = c₀ := by simp [line]
  have hphase : HasDerivAt phaseCurve target 0 := by
    have ht := (restartFourPhaseCoordinateMap_analyticAt_base
      hdata.2.2.1 hcore hdetQ).differentiableAt.hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 hline hlineZero.symm
    rw [hv] at ht
    simpa only [phaseCurve] using ht
  have hpacked := hasDerivAt_restartFourIntrinsicStateOfPhaseExternal_zero
    hphase (by rfl)
  have hscalar : HasDerivAt scalarCurve direction 0 := by
    have ht := hasDerivAt_restartFourCurrentIntrinsicRawToScalarState
      (d := d) (q := q) hpacked (by rfl)
    convert ht using 1
    ext i
    fin_cases i <;> simp [direction, target]
  have hscalarZero : scalarCurve 0 = base := by
    have hphaseBase := restartFourPhaseCoordinateMap_base
      (d := d) (q := q) (a := a) hdata.2.2.1 hcore hdetQ
    funext i
    fin_cases i <;>
      simp [scalarCurve, phaseCurve, line, c₀, base, q, a,
        restartFourLeadingEquilibrium,
        restartFourCurrentIntrinsicRawToScalarState,
        restartFourIntrinsicStateOfPhaseExternal, hphaseBase,
        restartFourPhaseIntrinsicBase]
  have hsource : (q, c₀) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).source := by
    simpa only [q, a, c₀] using
      restartFourPhaseCoordinateJointBase_mem_source hd
  have hinverse :=
    restartFourCurrentPhaseCoordinateInverse_eventually_leftInv_line_of_source
      hd hsource v
  have heq :
      (fun s ↦ restartFourCurrentScalarExternalMultiplier d hd h
        (scalarCurve s)) =ᶠ[nhds 0]
      fun s ↦ restartFourPhaseExternalMultiplier d q h (line s) := by
    filter_upwards [hinverse] with s hs
    have hraw : restartFourCurrentIntrinsicScalarToRawState d q
        (scalarCurve s) =
      restartFourIntrinsicStateOfPhaseExternal (phaseCurve s) ![0, 0] := by
      simp [scalarCurve]
    have hphaseState : restartFourIntrinsicPhaseState
        (restartFourCurrentIntrinsicScalarToRawState d q (scalarCurve s)) =
      restartFourPhaseCoordinateMap d q (line s) := by
      rw [hraw, restartFourIntrinsicPhaseState_stateOfPhaseExternal]
      rfl
    unfold restartFourCurrentScalarExternalMultiplier
    change restartFourPhaseExternalMultiplier d q h
        (restartFourCurrentPhaseCoordinateInverse hd q
          (restartFourIntrinsicPhaseState
            (restartFourCurrentIntrinsicScalarToRawState d q
              (scalarCurve s)))) =
      restartFourPhaseExternalMultiplier d q h (line s)
    rw [hphaseState]
    exact congrArg (restartFourPhaseExternalMultiplier d q h) hs
  have hxa : restartFourExternalRoot d q h ≠ a :=
    (hdata.2.2.2.2.2.2.1 a hdata.2.2.2.1 h).1
  have hexplicit := hasDerivAt_restartFourPhaseExternalMultiplier_of_phaseJet
    hq hdata.2.1 hdata.2.2.1 hcore hdetQ hxa hv
  have hactualExplicit : HasDerivAt
      (fun s ↦ restartFourCurrentScalarExternalMultiplier d hd h
        (scalarCurve s))
      (restartFourEll d q a h * u +
        restartFourDApply d q h ![deltaC, deltaH0, deltaH1]) 0 :=
    hexplicit.congr_of_eventuallyEq heq
  have hdiff : DifferentiableAt ℝ
      (restartFourCurrentScalarExternalMultiplier d hd h) base := by
    simpa only [base, q] using
      (restartFourCurrentScalarExternalMultiplier_analyticAt hd h).differentiableAt
  have hchain : HasDerivAt
      (fun s ↦ restartFourCurrentScalarExternalMultiplier d hd h
        (scalarCurve s))
      ((fderiv ℝ (restartFourCurrentScalarExternalMultiplier d hd h) base)
        direction) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hscalar hscalarZero.symm
  have hunique := hchain.unique hactualExplicit
  simpa only [q, a, base, direction] using hunique

end

end ProofProject
