module

public import ProofProject.CenteredAnalyticHopfFamily
public import ProofProject.RestartFourLeadingRegularity
public import ProofProject.ParameterizedStateDerivative

@[expose] public section


/-!
# The local restart-four state-derivative family

The global centered germ used for Picard shooting has, near the Hopf point,
the exact certified scalar-Jacobian family. This module gives that bridge
at the level of parameterized state derivatives.
-/

namespace ProofProject

noncomputable section

open Filter

private theorem restartFourLeadingZeroCoefficientRegularity_at
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    RestartFourLeadingCoefficientRegularity d (fun _ => 0)
      (fun _ _ => 0) q (d.alpha q) := by
  rcases hd with ⟨_hminusAnalytic, _hplusAnalytic, _halphaAnalytic,
    _hamplitudeAnalytic, htangentAnalytic, hall, _hqStar,
    _hleftMargin, _hrightMargin, _hunique, _htrace, _hconstant,
    _homegaLower, _homegaUpper, _hcrossing, _hvisible⟩
  let a := d.alpha q
  rcases hall q hq with
    ⟨_hminus, _hplus, _hfactor, haMem, _hcritical, _hcriticalUnique,
      hdenom, _hweights, _hsumP, _hsumQ, _hampZero, _hampOne,
      _hexternal, _hdiscriminant, _hcharpoly, _hderivLower,
      _hderivUpper⟩
  have htangentAt : AnalyticAt ℝ
      (fun qa : ℝ × ℝ => d.tangent qa.1 qa.2) (q, a) :=
    htangentAnalytic (q, a) ⟨hq, haMem⟩
  have hqa : AnalyticAt ℝ (fun x : ℝ => (q, x)) a := by
    fun_prop
  have htangentComp : AnalyticAt ℝ
      (fun x : ℝ => d.tangent q x) a := by
    change AnalyticAt ℝ
      ((fun qa : ℝ × ℝ => d.tangent qa.1 qa.2) ∘
        fun x : ℝ => (q, x)) a
    exact htangentAt.comp hqa
  refine
    { beta := by fun_prop
      qTwo := by intro j; fun_prop
      kappa := by
        unfold restartFourKappa restartFourDelta
        fun_prop
      normal := ?_
      tangent := ?_
      ell := ?_ }
  · intro g
    have hxne : restartFourExternalRoot d q g ≠ a := (hdenom a haMem g).1
    have hpne : restartFourP.eval a ≠ 0 := (hdenom a haMem g).2.1
    have hqne : (restartFourQ q).eval a ≠ 0 := (hdenom a haMem g).2.2.1
    let x := restartFourExternalRoot d q g
    have hden : DifferentiableAt ℝ (fun y : ℝ => x - y) a :=
      (differentiableAt_const (c := x)).sub differentiableAt_id
    have hdenne : x - a ≠ 0 := sub_ne_zero.mpr hxne
    have hp : DifferentiableAt ℝ (fun y : ℝ => restartFourP.eval y) a :=
      (restartFourP.hasDerivAt a).differentiableAt
    have hqpoly : DifferentiableAt ℝ
        (fun y : ℝ => (restartFourQ q).eval y) a :=
      ((restartFourQ q).hasDerivAt a).differentiableAt
    have hdiff : DifferentiableAt ℝ
        (fun y => restartFourNormalCoeff d q y g) a := by
      have hfirst : DifferentiableAt ℝ
          (fun y : ℝ => (4 * restartFourP.eval x) / (x - y)) a :=
        differentiableAt_const (c := 4 * restartFourP.eval x) |>.div
          hden hdenne
      have hsecond : DifferentiableAt ℝ
          (fun y : ℝ => restartFourP.eval x / restartFourP.eval y -
            (restartFourQ q).eval x / (restartFourQ q).eval y) a :=
        (differentiableAt_const (c := restartFourP.eval x) |>.div hp hpne).sub
          (differentiableAt_const (c := (restartFourQ q).eval x) |>.div
            hqpoly hqne)
      have hcalc := hfirst.mul hsecond
      apply hcalc.congr_of_eventuallyEq
      filter_upwards [] with y
      rfl
    exact hdiff.hasDerivAt
  · intro g j
    let projg : (Fin 2 → Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
      ContinuousLinearMap.proj (R := ℝ) g
    let projj : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    have hg : AnalyticAt ℝ (fun x : ℝ => d.tangent q x g) a := by
      change AnalyticAt ℝ (projg ∘ fun x : ℝ => d.tangent q x) a
      exact (projg.analyticAt (d.tangent q a)).comp htangentComp
    have hgj : AnalyticAt ℝ (fun x : ℝ => d.tangent q x g j) a := by
      change AnalyticAt ℝ (projj ∘ fun x : ℝ => d.tangent q x g) a
      exact (projj.analyticAt (d.tangent q a g)).comp
        (f := fun x : ℝ => d.tangent q x g) hg
    exact hgj.differentiableAt.hasDerivAt
  · intro g
    have hxne : restartFourExternalRoot d q g ≠ a := (hdenom a haMem g).1
    let x := restartFourExternalRoot d q g
    let delta := restartFourDelta d q
    have hden : DifferentiableAt ℝ (fun y : ℝ => x - y) a :=
      (differentiableAt_const (c := x)).sub differentiableAt_id
    have hdenne : x - a ≠ 0 := sub_ne_zero.mpr hxne
    have hdelta : DifferentiableAt ℝ (fun y : ℝ => delta.eval y) a :=
      (delta.hasDerivAt a).differentiableAt
    have hdiff : DifferentiableAt ℝ
        (fun y => restartFourEll d q y g) a := by
      have hnum : DifferentiableAt ℝ
          (fun y : ℝ => delta.eval x - delta.eval y) a :=
        differentiableAt_const (c := delta.eval x) |>.sub hdelta
      have hfrac : DifferentiableAt ℝ
          (fun y : ℝ => (delta.eval x - delta.eval y) / (x - y)) a :=
        hnum.div hden hdenne
      have hcalc :=
        differentiableAt_const (c := (-2 / restartFourC : ℝ)) |>.mul hfrac
      apply hcalc.congr_of_eventuallyEq
      filter_upwards [] with y
      dsimp only [restartFourEll, x, delta]
      simp only [Pi.mul_apply]
      ring
    exact hdiff

/-- State derivative of the actual centered leading family at every nearby
parameter in the certified interval. -/
theorem centeredRestartFourStateFDeriv_eq_scalarJacobian
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {mu : ℝ} (hmu : d.qStar + mu ∈ restartFourQInterval) :
    parameterizedStateFDeriv
        (centeredAnalyticHopfField
          (restartFourAnalyticVisibleHopfFamilySeed d hd)) mu =
      ((restartFourScalarJacobian d (d.qStar + mu)).toLin').toContinuousLinearMap := by
  let q := d.qStar + mu
  have hd' := hd
  rcases hd' with ⟨_hminusAnalytic, _hplusAnalytic, _halphaAnalytic,
    _hamplitudeAnalytic, _htangentAnalytic, hall, _hqStar,
    _hleftMargin, _hrightMargin, _hunique, _htrace, _hconstant,
    _homegaLower, _homegaUpper, _hcrossing, _hvisible⟩
  rcases hall q hmu with
    ⟨_hminus, _hplus, _hfactor, _halphaMem, hcritical,
      _hcriticalUnique, _hdenom, _hweights, _hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
      _hderivLower, _hderivUpper⟩
  have hfield := restartFourLeadingField_hasFDerivAt_equilibrium
    (beta := fun _ => 0) (qTwo := fun _ _ => 0) hcritical
      (restartFourLeadingZeroCoefficientRegularity_at hd hmu)
  have htranslate : HasFDerivAt
      (fun x : Fin 7 → ℝ => restartFourLeadingEquilibrium d q + x)
      (1 : (Fin 7 → ℝ) →L[ℝ] (Fin 7 → ℝ)) 0 :=
    (hasFDerivAt_id (𝕜 := ℝ) (0 : Fin 7 → ℝ)).const_add
      (restartFourLeadingEquilibrium d q)
  have hfield' : HasFDerivAt
      (restartFourLeadingField d (fun _ => 0) (fun _ _ => 0) q)
      ((restartFourScalarJacobian d q).toLin').toContinuousLinearMap
      (restartFourLeadingEquilibrium d q + 0) := by
    simpa using hfield
  have hcomp := hfield'.comp (0 : Fin 7 → ℝ) htranslate
  have hcomp' : HasFDerivAt
      (fun x : Fin 7 → ℝ =>
        restartFourLeadingField d (fun _ => 0) (fun _ _ => 0) q
          (restartFourLeadingEquilibrium d q + x))
      ((restartFourScalarJacobian d q).toLin').toContinuousLinearMap 0 := by
    apply hcomp.congr_fderiv
    exact ContinuousLinearMap.comp_id _
  change fderiv ℝ
      (fun x : Fin 7 → ℝ =>
        restartFourLeadingField d (fun _ => 0) (fun _ _ => 0) q
          (restartFourLeadingEquilibrium d q + x)) 0 = _
  exact hcomp'.fderiv

/-- On a parameter neighbourhood of zero, the centered state derivative is
the certified scalar-Jacobian family. -/
theorem centeredRestartFourStateFDeriv_eventuallyEq_scalarJacobian
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    parameterizedStateFDeriv
        (centeredAnalyticHopfField
          (restartFourAnalyticVisibleHopfFamilySeed d hd)) =ᶠ[nhds 0]
      (fun mu =>
        ((restartFourScalarJacobian d (d.qStar + mu)).toLin').toContinuousLinearMap) := by
  have htend : Tendsto (fun mu : ℝ => d.qStar + mu)
      (nhds 0) (nhds d.qStar) := by
    have hc : Tendsto (fun _ : ℝ => d.qStar)
        (nhds 0) (nhds d.qStar) := tendsto_const_nhds
    have hi : Tendsto (fun mu : ℝ => mu) (nhds 0) (nhds 0) :=
      tendsto_id
    simpa using hc.add hi
  filter_upwards [htend.eventually (restartFour_eventually_parameter_mem hd)]
    with mu hmu
  exact centeredRestartFourStateFDeriv_eq_scalarJacobian hd hmu

/-- The globally extended field used by shooting has the same local exact
state-derivative family. -/
theorem globalCenteredRestartFourStateFDeriv_eventuallyEq_scalarJacobian
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    parameterizedStateFDeriv
        (globalCenteredAnalyticHopfField
          (restartFourAnalyticVisibleHopfFamilySeed d hd)) =ᶠ[nhds 0]
      (fun mu =>
        ((restartFourScalarJacobian d (d.qStar + mu)).toLin').toContinuousLinearMap) := by
  exact (eventuallyEq_parameterizedStateFDeriv_of_eventuallyEq
      (globalCenteredAnalyticHopfField
        (restartFourAnalyticVisibleHopfFamilySeed d hd))
      (centeredAnalyticHopfField
        (restartFourAnalyticVisibleHopfFamilySeed d hd))
      (globalCenteredAnalyticHopfField_eventuallyEq
        (restartFourAnalyticVisibleHopfFamilySeed d hd))).trans
    (centeredRestartFourStateFDeriv_eventuallyEq_scalarJacobian hd)

end

end ProofProject
