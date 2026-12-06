module

public import ProofProject.RestartFourLeadingJacobian

@[expose] public section


/-!
# Regularity of the restart-four leading coefficients

The specified algebraic certificate supplies analytic root, critical, amplitude,
and tangent branches.  This module extracts the pointwise differentiability
needed to identify the nonlinear leading-field derivative at the selected
Hopf equilibrium.
-/

namespace ProofProject

noncomputable section

open Set

/-- Pointwise analytic regularity of every scalar coefficient in the leading
field. -/
structure RestartFourLeadingCoefficientAnalyticity
    (d : RestartFourAlgebraicData)
    (beta : ℝ → ℝ) (qTwo : ℝ → Fin 3 → ℝ)
    (q a : ℝ) : Prop where
  beta : AnalyticAt ℝ beta a
  qTwo : ∀ j : Fin 3, AnalyticAt ℝ (fun x ↦ qTwo x j) a
  kappa : AnalyticAt ℝ (restartFourKappa d q) a
  normal : ∀ g : Fin 2,
    AnalyticAt ℝ (fun x ↦ restartFourNormalCoeff d q x g) a
  tangent : ∀ g : Fin 2, ∀ j : Fin 3,
    AnalyticAt ℝ (fun x ↦ d.tangent q x g j) a
  ell : ∀ g : Fin 2,
    AnalyticAt ℝ (fun x ↦ restartFourEll d q x g) a

/-- The analytic fields in a specified certificate supply analytic leading
coefficients at the selected equilibrium. -/
theorem restartFourLeadingCoefficientAnalyticity_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {beta : ℝ → ℝ} {qTwo : ℝ → Fin 3 → ℝ}
    (hbeta : AnalyticAt ℝ beta (d.alpha d.qStar))
    (hqTwo : ∀ j : Fin 3,
      AnalyticAt ℝ (fun a ↦ qTwo a j) (d.alpha d.qStar)) :
    RestartFourLeadingCoefficientAnalyticity d beta qTwo d.qStar
      (d.alpha d.qStar) := by
  rcases hd with ⟨_hminusAnalytic, _hplusAnalytic, _halphaAnalytic,
    _hamplitudeAnalytic, htangentAnalytic, hall, hqStar,
    _hleftMargin, _hrightMargin, _hunique, _htrace, _hconstant,
    _homegaLower, _homegaUpper, _hcrossing, _hvisible⟩
  let q := d.qStar
  let a := d.alpha q
  rcases hall q hqStar with
    ⟨_hminus, _hplus, _hfactor, haMem, _hcritical, _hcriticalUnique,
      hdenom, _hweights, _hsumP, _hsumQ, _hampZero, _hampOne,
      _hexternal, _hdiscriminant, _hcharpoly, _hderivLower,
      _hderivUpper⟩
  have htangentAt : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ d.tangent qa.1 qa.2) (q, a) :=
    htangentAnalytic (q, a) ⟨hqStar, haMem⟩
  have hqa : AnalyticAt ℝ (fun x : ℝ ↦ (q, x)) a := by
    fun_prop
  have htangentComp : AnalyticAt ℝ
      (fun x : ℝ ↦ d.tangent q x) a := by
    change AnalyticAt ℝ
      ((fun qa : ℝ × ℝ ↦ d.tangent qa.1 qa.2) ∘
        fun x : ℝ ↦ (q, x)) a
    exact htangentAt.comp hqa
  refine
    { beta := by simpa only [q, a] using hbeta
      qTwo := by
        intro j
        simpa only [q, a] using hqTwo j
      kappa := by
        let delta := restartFourDelta d q
        have hdelta : AnalyticAt ℝ (fun x : ℝ ↦ delta.eval x) a :=
          AnalyticOnNhd.eval_polynomial delta a (mem_univ a)
        have hC : restartFourC ≠ 0 := by
          norm_num [restartFourC]
        change AnalyticAt ℝ
          ((fun x : ℝ ↦ 2 * delta.eval x) / fun _ : ℝ ↦ restartFourC) a
        exact (analyticAt_const.mul hdelta).div analyticAt_const hC
      normal := ?_
      tangent := ?_
      ell := ?_ }
  · intro g
    have hxne : restartFourExternalRoot d q g ≠ a := (hdenom a haMem g).1
    have hpne : restartFourP.eval a ≠ 0 := (hdenom a haMem g).2.1
    have hqne : (restartFourQ q).eval a ≠ 0 := (hdenom a haMem g).2.2.1
    let x := restartFourExternalRoot d q g
    have hden : AnalyticAt ℝ (fun y : ℝ ↦ x - y) a :=
      analyticAt_const.sub analyticAt_id
    have hp : AnalyticAt ℝ (fun y : ℝ ↦ restartFourP.eval y) a :=
      AnalyticOnNhd.eval_polynomial restartFourP a (mem_univ a)
    have hq : AnalyticAt ℝ (fun y : ℝ ↦ (restartFourQ q).eval y) a :=
      AnalyticOnNhd.eval_polynomial (restartFourQ q) a (mem_univ a)
    have hfirst : AnalyticAt ℝ
        (fun y : ℝ ↦ (4 * restartFourP.eval x) / (x - y)) a :=
      analyticAt_const.div hden (sub_ne_zero.mpr hxne)
    have hsecond : AnalyticAt ℝ
        (fun y : ℝ ↦ restartFourP.eval x / restartFourP.eval y -
          (restartFourQ q).eval x / (restartFourQ q).eval y) a :=
      (analyticAt_const.div hp hpne).sub
        (analyticAt_const.div hq hqne)
    change AnalyticAt ℝ
      ((fun y : ℝ ↦ (4 * restartFourP.eval x) / (x - y)) *
        fun y : ℝ ↦ restartFourP.eval x / restartFourP.eval y -
          (restartFourQ q).eval x / (restartFourQ q).eval y) a
    exact hfirst.mul hsecond
  · intro g j
    let projg : (Fin 2 → Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
      ContinuousLinearMap.proj (R := ℝ) g
    let projj : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    have hg : AnalyticAt ℝ (fun x : ℝ ↦ d.tangent q x g) a := by
      change AnalyticAt ℝ (projg ∘ fun x : ℝ ↦ d.tangent q x) a
      exact (projg.analyticAt (d.tangent q a)).comp htangentComp
    change AnalyticAt ℝ (projj ∘ fun x : ℝ ↦ d.tangent q x g) a
    exact (projj.analyticAt (d.tangent q a g)).comp
      (f := fun x : ℝ ↦ d.tangent q x g) hg
  · intro g
    have hxne : restartFourExternalRoot d q g ≠ a := (hdenom a haMem g).1
    let x := restartFourExternalRoot d q g
    let delta := restartFourDelta d q
    have hden : AnalyticAt ℝ (fun y : ℝ ↦ x - y) a :=
      analyticAt_const.sub analyticAt_id
    have hdelta : AnalyticAt ℝ (fun y : ℝ ↦ delta.eval y) a :=
      AnalyticOnNhd.eval_polynomial delta a (mem_univ a)
    have hnum : AnalyticAt ℝ
        (fun y : ℝ ↦ delta.eval x - delta.eval y) a :=
      analyticAt_const.sub hdelta
    change AnalyticAt ℝ
      ((fun y : ℝ ↦ (-2 / restartFourC) *
          (delta.eval x - delta.eval y)) /
        fun y : ℝ ↦ x - y) a
    exact (analyticAt_const.mul hnum).div hden (sub_ne_zero.mpr hxne)

/-- The analytic fields in a specified certificate supply every pointwise
regularity hypothesis used by the scalar leading-field Jacobian theorem.
Only the two quadratic coefficient functions remain as explicit
regularity inputs; they do not affect the equilibrium or its derivative. -/
theorem restartFourLeadingCoefficientRegularity_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {beta : ℝ → ℝ} {qTwo : ℝ → Fin 3 → ℝ}
    (hbeta : DifferentiableAt ℝ beta (d.alpha d.qStar))
    (hqTwo : ∀ j : Fin 3,
      DifferentiableAt ℝ (fun a ↦ qTwo a j) (d.alpha d.qStar)) :
    RestartFourLeadingCoefficientRegularity d beta qTwo d.qStar
      (d.alpha d.qStar) := by
  rcases hd with ⟨_hminusAnalytic, _hplusAnalytic, _halphaAnalytic,
    _hamplitudeAnalytic, htangentAnalytic, hall, hqStar,
    _hleftMargin, _hrightMargin, _hunique, _htrace, _hconstant,
    _homegaLower, _homegaUpper, _hcrossing, _hvisible⟩
  let q := d.qStar
  let a := d.alpha q
  rcases hall q hqStar with
    ⟨_hminus, _hplus, _hfactor, haMem, _hcritical, _hcriticalUnique,
      hdenom, _hweights, _hsumP, _hsumQ, _hampZero, _hampOne,
      _hexternal, _hdiscriminant, _hcharpoly, _hderivLower,
      _hderivUpper⟩
  have htangentAt : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ d.tangent qa.1 qa.2) (q, a) :=
    htangentAnalytic (q, a) ⟨hqStar, haMem⟩
  have hqa : AnalyticAt ℝ (fun x : ℝ ↦ (q, x)) a := by
    fun_prop
  have htangentComp : AnalyticAt ℝ
      (fun x : ℝ ↦ d.tangent q x) a := by
    change AnalyticAt ℝ
      ((fun qa : ℝ × ℝ ↦ d.tangent qa.1 qa.2) ∘
        fun x : ℝ ↦ (q, x)) a
    exact htangentAt.comp hqa
  refine
    { beta := by simpa only [q, a] using hbeta
      qTwo := by
        intro j
        simpa only [q, a] using hqTwo j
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
    have hp : DifferentiableAt ℝ (fun y : ℝ ↦ restartFourP.eval y) a :=
      (restartFourP.hasDerivAt a).differentiableAt
    have hq : DifferentiableAt ℝ
        (fun y : ℝ ↦ (restartFourQ q).eval y) a :=
      ((restartFourQ q).hasDerivAt a).differentiableAt
    have hdiff : DifferentiableAt ℝ
        (fun x ↦ restartFourNormalCoeff d q x g) a := by
      have hfirst : DifferentiableAt ℝ
          (fun y : ℝ ↦ (4 * restartFourP.eval x) / (x - y)) a :=
        differentiableAt_const (c := 4 * restartFourP.eval x) |>.div
          hden hdenne
      have hsecond : DifferentiableAt ℝ
          (fun y : ℝ ↦ restartFourP.eval x / restartFourP.eval y -
            (restartFourQ q).eval x / (restartFourQ q).eval y) a :=
        (differentiableAt_const (c := restartFourP.eval x) |>.div hp hpne).sub
          (differentiableAt_const (c := (restartFourQ q).eval x) |>.div hq hqne)
      have hcalc := hfirst.mul hsecond
      apply hcalc.congr_of_eventuallyEq
      filter_upwards [] with y
      rfl
    simpa only [q, a] using hdiff.hasDerivAt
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
    simpa only [q, a] using hgj.differentiableAt.hasDerivAt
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
        (fun x ↦ restartFourEll d q x g) a := by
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
    simpa only [q, a] using hdiff

/-- Analytic coefficient data make the complete seven-dimensional leading
field analytic at its critical equilibrium. -/
theorem restartFourLeadingField_analyticAt_equilibrium
    {d : RestartFourAlgebraicData}
    {beta : ℝ → ℝ} {qTwo : ℝ → Fin 3 → ℝ}
    {q : ℝ}
    (hreg : RestartFourLeadingCoefficientAnalyticity d beta qTwo q
      (d.alpha q)) :
    AnalyticAt ℝ (restartFourLeadingField d beta qTwo q)
      (restartFourLeadingEquilibrium d q) := by
  let z₀ := restartFourLeadingEquilibrium d q
  have hcoord (j : Fin 7) : AnalyticAt ℝ
      (fun z : Fin 7 → ℝ ↦ z j) z₀ :=
    (ContinuousLinearMap.proj (R := ℝ) j).analyticAt z₀
  have hcomp {f : ℝ → ℝ} (hf : AnalyticAt ℝ f (d.alpha q)) :
      AnalyticAt ℝ (fun z : Fin 7 → ℝ ↦ f (z 0)) z₀ := by
    change AnalyticAt ℝ (f ∘ fun z : Fin 7 → ℝ ↦ z 0) z₀
    exact hf.comp (f := fun z : Fin 7 → ℝ ↦ z 0) (hcoord 0)
  have hkappa := hcomp hreg.kappa
  have hbeta := hcomp hreg.beta
  have hqTwo (j : Fin 3) := hcomp (hreg.qTwo j)
  have hnormal (g : Fin 2) := hcomp (hreg.normal g)
  have htangent (g : Fin 2) (j : Fin 3) := hcomp (hreg.tangent g j)
  have hell (g : Fin 2) := hcomp (hreg.ell g)
  have hexp₀ : AnalyticAt ℝ (fun z : Fin 7 → ℝ ↦ Real.exp (z 5)) z₀ :=
    (hcoord 5).rexp'
  have hexp₁ : AnalyticAt ℝ (fun z : Fin 7 → ℝ ↦ Real.exp (z 6)) z₀ :=
    (hcoord 6).rexp'
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · change AnalyticAt ℝ
      ((fun z : Fin 7 → ℝ ↦ restartFourKappa d q (z 0)) *
        fun z : Fin 7 → ℝ ↦ z 1) z₀
    exact hkappa.mul (hcoord 1)
  · simp only [restartFourLeadingField, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.sum_univ_two]
    exact ((hcoord 1).add (hbeta.mul ((hcoord 1).pow 2))).add
      ((((analyticAt_const.mul hexp₀).mul (hnormal 0))).add
        (((analyticAt_const.mul hexp₁).mul (hnormal 1))))
  · simp only [restartFourLeadingField, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.sum_univ_two]
    exact ((hcoord 2).add ((hqTwo 0).mul ((hcoord 1).pow 2))).add
      ((((analyticAt_const.mul hexp₀).mul (htangent 0 0))).add
        (((analyticAt_const.mul hexp₁).mul (htangent 1 0))))
  · simp only [restartFourLeadingField, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.sum_univ_two]
    exact ((hcoord 3).add ((hqTwo 1).mul ((hcoord 1).pow 2))).add
      ((((analyticAt_const.mul hexp₀).mul (htangent 0 1))).add
        (((analyticAt_const.mul hexp₁).mul (htangent 1 1))))
  · simp only [restartFourLeadingField, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.sum_univ_two]
    exact ((hcoord 4).add ((hqTwo 2).mul ((hcoord 1).pow 2))).add
      ((((analyticAt_const.mul hexp₀).mul (htangent 0 2))).add
        (((analyticAt_const.mul hexp₁).mul (htangent 1 2))))
  · simp only [restartFourLeadingField, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    apply (analyticAt_const.add ((hell 0).mul (hcoord 1))).add
    let x := restartFourExternalRoot d q 0
    let delta := (restartFourDelta d q).eval x
    change AnalyticAt ℝ
      ((fun _ : Fin 7 → ℝ ↦ (-2 / restartFourC)) *
        ((fun _ : Fin 7 → ℝ ↦ delta) *
            (((fun z : Fin 7 → ℝ ↦ z 4) * fun _ ↦ x) +
              fun z : Fin 7 → ℝ ↦ z 3) +
          (fun _ : Fin 7 → ℝ ↦ 2) * fun z : Fin 7 → ℝ ↦ z 2)) z₀
    exact analyticAt_const.mul
      ((analyticAt_const.mul ((hcoord 4).mul analyticAt_const |>.add (hcoord 3))).add
        (analyticAt_const.mul (hcoord 2)))
  · simp only [restartFourLeadingField, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    apply (analyticAt_const.add ((hell 1).mul (hcoord 1))).add
    let x := restartFourExternalRoot d q 1
    let delta := (restartFourDelta d q).eval x
    change AnalyticAt ℝ
      ((fun _ : Fin 7 → ℝ ↦ (-2 / restartFourC)) *
        ((fun _ : Fin 7 → ℝ ↦ delta) *
            (((fun z : Fin 7 → ℝ ↦ z 4) * fun _ ↦ x) +
              fun z : Fin 7 → ℝ ↦ z 3) +
          (fun _ : Fin 7 → ℝ ↦ 2) * fun z : Fin 7 → ℝ ↦ z 2)) z₀
    exact analyticAt_const.mul
      ((analyticAt_const.mul ((hcoord 4).mul analyticAt_const |>.add (hcoord 3))).add
        (analyticAt_const.mul (hcoord 2)))

/-- The specified certificate therefore supplies an analytic nonlinear leading
field at the selected Hopf equilibrium. -/
theorem restartFourLeadingField_zeroQuadratic_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ
      (restartFourLeadingField d (fun _ ↦ 0) (fun _ _ ↦ 0) d.qStar)
      (restartFourLeadingEquilibrium d d.qStar) := by
  apply restartFourLeadingField_analyticAt_equilibrium
  exact restartFourLeadingCoefficientAnalyticity_of_certificate hd
    analyticAt_const (fun _ ↦ analyticAt_const)

/-- In particular, taking the irrelevant quadratic coefficients to be zero
gives a completely certified nonlinear field whose derivative is the specified
Jacobian. -/
theorem restartFourLeadingField_zeroQuadratic_hasFDerivAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    HasFDerivAt
      (restartFourLeadingField d (fun _ ↦ 0) (fun _ _ ↦ 0) d.qStar)
      ((restartFourScalarJacobian d d.qStar).toLin').toContinuousLinearMap
      (restartFourLeadingEquilibrium d d.qStar) := by
  rcases hd with ⟨hminusAnalytic, hplusAnalytic, halphaAnalytic,
    hamplitudeAnalytic, htangentAnalytic, hall, hqStar,
    hleftMargin, hrightMargin, hunique, htrace, hconstant,
    homegaLower, homegaUpper, hcrossing, hvisible⟩
  rcases hall d.qStar hqStar with
    ⟨_hminus, _hplus, _hfactor, _halphaMem, hcritical,
      _hcriticalUnique, _hdenom, _hweights, _hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
      _hderivLower, _hderivUpper⟩
  have hd' : IsRestartFourAlgebraicHopfCertificate d :=
    ⟨hminusAnalytic, hplusAnalytic, halphaAnalytic, hamplitudeAnalytic,
      htangentAnalytic, hall, hqStar, hleftMargin, hrightMargin, hunique,
      htrace, hconstant, homegaLower, homegaUpper, hcrossing, hvisible⟩
  apply restartFourLeadingField_hasFDerivAt_equilibrium hcritical
  exact restartFourLeadingCoefficientRegularity_of_certificate hd'
    (by fun_prop) (fun _ ↦ by fun_prop)

end

end ProofProject
