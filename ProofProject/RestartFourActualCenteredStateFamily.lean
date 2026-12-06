module

public import ProofProject.RestartFourActualLeadingHopfFamily
public import ProofProject.RestartFourCenteredStateFamily
public import ProofProject.ParameterizedStateDerivative

@[expose] public section


/-!
# State derivatives of the centered restart-four family

The analytic `beta(q,a) u²` and `qTwo(q,a,j) u²` terms vanish to second
order in the intrinsic-normal coordinate on the equilibrium face. This file
records, uniformly in the external parameter, that they do not change the
state-derivative family used by the Hopf construction.
-/

namespace ProofProject

noncomputable section

open Filter Set

/-- Pointwise coefficient regularity at any parameter in the specified collar.
The two quadratic coefficients are the only additional inputs. -/
theorem restartFourLeadingCoefficientRegularity_at_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} (hq : q ∈ restartFourQInterval)
    {beta : ℝ → ℝ} {qTwo : ℝ → Fin 3 → ℝ}
    (hbeta : DifferentiableAt ℝ beta (d.alpha q))
    (hqTwo : ∀ j : Fin 3,
      DifferentiableAt ℝ (fun a ↦ qTwo a j) (d.alpha q)) :
    RestartFourLeadingCoefficientRegularity d beta qTwo q (d.alpha q) := by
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
      (fun qa : ℝ × ℝ ↦ d.tangent qa.1 qa.2) (q, a) :=
    htangentAnalytic (q, a) ⟨hq, haMem⟩
  have hqa : AnalyticAt ℝ (fun x : ℝ ↦ (q, x)) a := by
    fun_prop
  have htangentComp : AnalyticAt ℝ
      (fun x : ℝ ↦ d.tangent q x) a := by
    change AnalyticAt ℝ
      ((fun qa : ℝ × ℝ ↦ d.tangent qa.1 qa.2) ∘
        fun x : ℝ ↦ (q, x)) a
    exact htangentAt.comp hqa
  refine
    { beta := by simpa only [a] using hbeta
      qTwo := by
        intro j
        simpa only [a] using hqTwo j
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
    have hden : DifferentiableAt ℝ (fun y : ℝ ↦ x - y) a :=
      (differentiableAt_const (c := x)).sub differentiableAt_id
    have hdenne : x - a ≠ 0 := sub_ne_zero.mpr hxne
    have hp : DifferentiableAt ℝ
        (fun y : ℝ ↦ restartFourP.eval y) a :=
      (restartFourP.hasDerivAt a).differentiableAt
    have hqpoly : DifferentiableAt ℝ
        (fun y : ℝ ↦ (restartFourQ q).eval y) a :=
      ((restartFourQ q).hasDerivAt a).differentiableAt
    have hdiff : DifferentiableAt ℝ
        (fun y ↦ restartFourNormalCoeff d q y g) a := by
      have hfirst : DifferentiableAt ℝ
          (fun y : ℝ ↦ (4 * restartFourP.eval x) / (x - y)) a :=
        differentiableAt_const (c := 4 * restartFourP.eval x) |>.div
          hden hdenne
      have hsecond : DifferentiableAt ℝ
          (fun y : ℝ ↦ restartFourP.eval x / restartFourP.eval y -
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
    have hg : AnalyticAt ℝ (fun x : ℝ ↦ d.tangent q x g) a := by
      change AnalyticAt ℝ (projg ∘ fun x : ℝ ↦ d.tangent q x) a
      exact (projg.analyticAt (d.tangent q a)).comp htangentComp
    have hgj : AnalyticAt ℝ (fun x : ℝ ↦ d.tangent q x g j) a := by
      change AnalyticAt ℝ (projj ∘ fun x : ℝ ↦ d.tangent q x g) a
      exact (projj.analyticAt (d.tangent q a g)).comp
        (f := fun x : ℝ ↦ d.tangent q x g) hg
    exact hgj.differentiableAt.hasDerivAt
  · intro g
    have hxne : restartFourExternalRoot d q g ≠ a := (hdenom a haMem g).1
    let x := restartFourExternalRoot d q g
    let delta := restartFourDelta d q
    have hden : DifferentiableAt ℝ (fun y : ℝ ↦ x - y) a :=
      (differentiableAt_const (c := x)).sub differentiableAt_id
    have hdenne : x - a ≠ 0 := sub_ne_zero.mpr hxne
    have hdelta : DifferentiableAt ℝ (fun y : ℝ ↦ delta.eval y) a :=
      (delta.hasDerivAt a).differentiableAt
    have hdiff : DifferentiableAt ℝ
        (fun y ↦ restartFourEll d q y g) a := by
      have hnum : DifferentiableAt ℝ
          (fun y : ℝ ↦ delta.eval x - delta.eval y) a :=
        differentiableAt_const (c := delta.eval x) |>.sub hdelta
      have hfrac : DifferentiableAt ℝ
          (fun y : ℝ ↦ (delta.eval x - delta.eval y) / (x - y)) a :=
        hnum.div hden hdenne
      have hcalc :=
        differentiableAt_const (c := (-2 / restartFourC : ℝ)) |>.mul hfrac
      apply hcalc.congr_of_eventuallyEq
      filter_upwards [] with y
      dsimp only [restartFourEll, x, delta]
      simp only [Pi.mul_apply]
      ring
    exact hdiff

/-- At every certified parameter where the two quadratic coefficient slices
are differentiable, the centered family has the specified scalar
Jacobian as its state derivative. -/
theorem centeredRestartFourStateFDerivWithQuadratic_eq_scalarJacobian
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin 3 → ℝ)
    (hbeta₀ : AnalyticAt ℝ beta (d.qStar, d.alpha d.qStar))
    (hqTwo₀ : ∀ j : Fin 3,
      AnalyticAt ℝ (fun qa ↦ qTwo qa j)
        (d.qStar, d.alpha d.qStar))
    {mu : ℝ} (hmu : d.qStar + mu ∈ restartFourQInterval)
    (hbeta : DifferentiableAt ℝ
      (fun a ↦ beta (d.qStar + mu, a)) (d.alpha (d.qStar + mu)))
    (hqTwo : ∀ j : Fin 3, DifferentiableAt ℝ
      (fun a ↦ qTwo (d.qStar + mu, a) j) (d.alpha (d.qStar + mu))) :
    parameterizedStateFDeriv
        (centeredAnalyticHopfField
          (restartFourAnalyticVisibleHopfFamilySeedWithQuadratic
            d hd beta qTwo hbeta₀ hqTwo₀)) mu =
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
  have hreg := restartFourLeadingCoefficientRegularity_at_of_certificate
    hd hmu hbeta hqTwo
  have hfield := restartFourLeadingField_hasFDerivAt_equilibrium
    hcritical hreg
  have htranslate : HasFDerivAt
      (fun x : Fin 7 → ℝ ↦ restartFourLeadingEquilibrium d q + x)
      (1 : (Fin 7 → ℝ) →L[ℝ] (Fin 7 → ℝ)) 0 :=
    (hasFDerivAt_id (𝕜 := ℝ) (0 : Fin 7 → ℝ)).const_add
      (restartFourLeadingEquilibrium d q)
  have hfield' : HasFDerivAt
      (restartFourLeadingField d
        (fun a ↦ beta (q, a)) (fun a j ↦ qTwo (q, a) j) q)
      ((restartFourScalarJacobian d q).toLin').toContinuousLinearMap
      (restartFourLeadingEquilibrium d q + 0) := by
    simpa [q] using hfield
  have hcomp := hfield'.comp (0 : Fin 7 → ℝ) htranslate
  have hcomp' : HasFDerivAt
      (fun x : Fin 7 → ℝ ↦
        restartFourLeadingField d
          (fun a ↦ beta (q, a)) (fun a j ↦ qTwo (q, a) j) q
          (restartFourLeadingEquilibrium d q + x))
      ((restartFourScalarJacobian d q).toLin').toContinuousLinearMap 0 := by
    apply hcomp.congr_fderiv
    exact ContinuousLinearMap.comp_id _
  change fderiv ℝ
      (fun x : Fin 7 → ℝ ↦
        restartFourLeadingField d
          (fun a ↦ beta (q, a)) (fun a j ↦ qTwo (q, a) j) q
          (restartFourLeadingEquilibrium d q + x)) 0 = _
  exact hcomp'.fderiv

/-- A convenient name for the global centered representative of the leading germ. -/
def restartFourCertifiedCenteredFieldWithQuadratic
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin 3 → ℝ)
    (hbeta : AnalyticAt ℝ beta (d.qStar, d.alpha d.qStar))
    (hqTwo : ∀ j : Fin 3,
      AnalyticAt ℝ (fun qa ↦ qTwo qa j)
        (d.qStar, d.alpha d.qStar)) :
    ℝ × (Fin 7 → ℝ) → (Fin 7 → ℝ) :=
  globalCenteredAnalyticHopfField
    (restartFourAnalyticVisibleHopfFamilySeedWithQuadratic
      d hd beta qTwo hbeta hqTwo)

theorem restartFourCertifiedCenteredFieldWithQuadratic_contDiff_two
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin 3 → ℝ)
    (hbeta : AnalyticAt ℝ beta (d.qStar, d.alpha d.qStar))
    (hqTwo : ∀ j : Fin 3,
      AnalyticAt ℝ (fun qa ↦ qTwo qa j)
        (d.qStar, d.alpha d.qStar)) :
    ContDiff ℝ 2
      (restartFourCertifiedCenteredFieldWithQuadratic
        d hd beta qTwo hbeta hqTwo) := by
  exact (globalCenteredAnalyticHopfField_contDiff
    (restartFourAnalyticVisibleHopfFamilySeedWithQuadratic
      d hd beta qTwo hbeta hqTwo)).of_le (by norm_num)

@[simp] theorem restartFourCertifiedCenteredFieldWithQuadratic_zero
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin 3 → ℝ)
    (hbeta : AnalyticAt ℝ beta (d.qStar, d.alpha d.qStar))
    (hqTwo : ∀ j : Fin 3,
      AnalyticAt ℝ (fun qa ↦ qTwo qa j)
        (d.qStar, d.alpha d.qStar))
    (mu : ℝ) :
    restartFourCertifiedCenteredFieldWithQuadratic
      d hd beta qTwo hbeta hqTwo (mu, 0) = 0 := by
  simp [restartFourCertifiedCenteredFieldWithQuadratic]

/-- The globalized field has exactly the scalar-Jacobian state
derivative family on a neighbourhood of the Hopf parameter. -/
theorem globalCenteredRestartFourStateFDerivWithQuadratic_eventuallyEq_scalarJacobian
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin 3 → ℝ)
    (hbeta : AnalyticAt ℝ beta (d.qStar, d.alpha d.qStar))
    (hqTwo : ∀ j : Fin 3,
      AnalyticAt ℝ (fun qa ↦ qTwo qa j)
        (d.qStar, d.alpha d.qStar)) :
    parameterizedStateFDeriv
        (restartFourCertifiedCenteredFieldWithQuadratic
          d hd beta qTwo hbeta hqTwo) =ᶠ[nhds 0]
      (fun mu ↦
        ((restartFourScalarJacobian d (d.qStar + mu)).toLin').toContinuousLinearMap) := by
  have hd' := hd
  rcases hd' with ⟨_hminusAnalytic, _hplusAnalytic, halphaAnalytic,
    _hamplitudeAnalytic, _htangentAnalytic, _hall, hqStar,
    _hleftMargin, _hrightMargin, _hunique, _htrace, _hconstant,
    _homegaLower, _homegaUpper, _hcrossing, _hvisible⟩
  have halpha : AnalyticAt ℝ d.alpha d.qStar :=
    halphaAnalytic d.qStar hqStar
  have hqaTend : Tendsto
      (fun mu : ℝ ↦ (d.qStar + mu, d.alpha (d.qStar + mu)))
      (nhds 0) (nhds (d.qStar, d.alpha d.qStar)) := by
    have hq : Tendsto (fun mu : ℝ ↦ d.qStar + mu)
        (nhds 0) (nhds d.qStar) := by
      have hc : Tendsto (fun _ : ℝ ↦ d.qStar)
          (nhds 0) (nhds d.qStar) := tendsto_const_nhds
      simpa using hc.add tendsto_id
    exact hq.prodMk_nhds (halpha.continuousAt.tendsto.comp hq)
  have hbEvent : ∀ᶠ mu in nhds 0,
      AnalyticAt ℝ beta (d.qStar + mu, d.alpha (d.qStar + mu)) :=
    hqaTend.eventually hbeta.eventually_analyticAt
  have hqEvent : ∀ᶠ mu in nhds 0, ∀ j : Fin 3,
      AnalyticAt ℝ (fun qa ↦ qTwo qa j)
        (d.qStar + mu, d.alpha (d.qStar + mu)) := by
    have h0 := hqaTend.eventually (hqTwo 0).eventually_analyticAt
    have h1 := hqaTend.eventually (hqTwo 1).eventually_analyticAt
    have h2 := hqaTend.eventually (hqTwo 2).eventually_analyticAt
    filter_upwards [h0, h1, h2] with mu hm0 hm1 hm2
    intro j
    fin_cases j <;> assumption
  have hqMem : ∀ᶠ mu in nhds 0,
      d.qStar + mu ∈ restartFourQInterval := by
    have htend : Tendsto (fun mu : ℝ ↦ d.qStar + mu)
        (nhds 0) (nhds d.qStar) := by
      have hc : Tendsto (fun _ : ℝ ↦ d.qStar)
          (nhds 0) (nhds d.qStar) := tendsto_const_nhds
      simpa using hc.add tendsto_id
    exact htend.eventually (restartFour_eventually_parameter_mem hd)
  have hcentered : parameterizedStateFDeriv
      (centeredAnalyticHopfField
        (restartFourAnalyticVisibleHopfFamilySeedWithQuadratic
          d hd beta qTwo hbeta hqTwo)) =ᶠ[nhds 0]
      (fun mu ↦
        ((restartFourScalarJacobian d (d.qStar + mu)).toLin').toContinuousLinearMap) := by
    filter_upwards [hbEvent, hqEvent, hqMem] with mu hb hqt hmem
    have hline : AnalyticAt ℝ
        (fun a : ℝ ↦ (d.qStar + mu, a)) (d.alpha (d.qStar + mu)) := by
      fun_prop
    exact centeredRestartFourStateFDerivWithQuadratic_eq_scalarJacobian
      hd beta qTwo hbeta hqTwo hmem
        (hb.comp hline).differentiableAt
        (fun j ↦ ((hqt j).comp hline).differentiableAt)
  exact (eventuallyEq_parameterizedStateFDeriv_of_eventuallyEq
      (restartFourCertifiedCenteredFieldWithQuadratic
        d hd beta qTwo hbeta hqTwo)
      (centeredAnalyticHopfField
        (restartFourAnalyticVisibleHopfFamilySeedWithQuadratic
          d hd beta qTwo hbeta hqTwo))
      (globalCenteredAnalyticHopfField_eventuallyEq
        (restartFourAnalyticVisibleHopfFamilySeedWithQuadratic
          d hd beta qTwo hbeta hqTwo))).trans hcentered

/-- At the Hopf base, the global field has exactly the specified scalar
Jacobian. -/
theorem restartFourCertifiedCenteredFieldWithQuadratic_state_fderiv
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin 3 → ℝ)
    (hbeta : AnalyticAt ℝ beta (d.qStar, d.alpha d.qStar))
    (hqTwo : ∀ j : Fin 3,
      AnalyticAt ℝ (fun qa ↦ qTwo qa j)
        (d.qStar, d.alpha d.qStar)) :
    fderiv ℝ
        (fun x : Fin 7 → ℝ ↦
          restartFourCertifiedCenteredFieldWithQuadratic
            d hd beta qTwo hbeta hqTwo (0, x)) 0 =
      (Module.End.toContinuousLinearMap (Fin 7 → ℝ))
        (restartFourScalarJacobian d d.qStar).toLin' := by
  have h :=
    (globalCenteredRestartFourStateFDerivWithQuadratic_eventuallyEq_scalarJacobian
      hd beta qTwo hbeta hqTwo).self_of_nhds
  have hcontinuous :
      LinearMap.toContinuousLinearMap
          (restartFourScalarJacobian d d.qStar).toLin' =
        (Module.End.toContinuousLinearMap (Fin 7 → ℝ))
          (restartFourScalarJacobian d d.qStar).toLin' := by
    ext y
    rfl
  rw [← hcontinuous]
  simpa [parameterizedStateFDeriv] using h

end

end ProofProject
