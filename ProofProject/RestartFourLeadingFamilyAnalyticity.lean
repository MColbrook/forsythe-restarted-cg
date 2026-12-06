module

public import ProofProject.RestartFourNonlinearHopfSeed

@[expose] public section


/-!
# Joint analyticity of the restart-four leading family

The Hopf construction varies the certified parameter.  This module upgrades
the pointwise nonlinear seed to analytic dependence of its scalar
coefficients on `(q,a)` at the selected critical point.
-/

namespace ProofProject

noncomputable section

open Set Polynomial

/-- Joint analytic coefficient data for the zero-quadratic leading family. -/
structure RestartFourLeadingFamilyCoefficientAnalyticity
    (d : RestartFourAlgebraicData) (q a : ℝ) : Prop where
  amplitude : ∀ g : Fin 2,
    AnalyticAt ℝ (fun qa : ℝ × ℝ ↦ d.amplitude qa.1 g) (q, a)
  kappa : AnalyticAt ℝ
    (fun qa : ℝ × ℝ ↦ restartFourKappa d qa.1 qa.2) (q, a)
  normal : ∀ g : Fin 2, AnalyticAt ℝ
    (fun qa : ℝ × ℝ ↦ restartFourNormalCoeff d qa.1 qa.2 g) (q, a)
  tangent : ∀ g : Fin 2, ∀ j : Fin 3, AnalyticAt ℝ
    (fun qa : ℝ × ℝ ↦ d.tangent qa.1 qa.2 g j) (q, a)
  ell : ∀ g : Fin 2, AnalyticAt ℝ
    (fun qa : ℝ × ℝ ↦ restartFourEll d qa.1 qa.2 g) (q, a)
  externalRoot : ∀ g : Fin 2, AnalyticAt ℝ
    (fun qa : ℝ × ℝ ↦ restartFourExternalRoot d qa.1 g) (q, a)
  deltaExternal : ∀ g : Fin 2, AnalyticAt ℝ
    (fun qa : ℝ × ℝ ↦
      (restartFourDelta d qa.1).eval (restartFourExternalRoot d qa.1 g))
      (q, a)

/-- The specified analytic root and critical branches imply joint analyticity of
every coefficient in the selected leading family. -/
theorem restartFourLeadingFamilyCoefficientAnalyticity_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    RestartFourLeadingFamilyCoefficientAnalyticity d d.qStar
      (d.alpha d.qStar) := by
  rcases hd with ⟨hminusAnalytic, hplusAnalytic, _halphaAnalytic,
    hamplitudeAnalytic, htangentAnalytic, hall, hqStar,
    _hleftMargin, _hrightMargin, _hunique, _htrace, _hconstant,
    _homegaLower, _homegaUpper, _hcrossing, _hvisible⟩
  let q := d.qStar
  let a := d.alpha q
  let qa : ℝ × ℝ := (q, a)
  rcases hall q hqStar with
    ⟨_hminus, _hplus, _hfactor, haMem, _hcritical, _hcriticalUnique,
      hdenom, _hweights, _hsumP, _hsumQ, _hampZero, _hampOne,
      _hexternal, _hdiscriminant, _hcharpoly, _hderivLower,
      _hderivUpper⟩
  have hminusAt : AnalyticAt ℝ d.minusRoots q :=
    hminusAnalytic q hqStar
  have hplusAt : AnalyticAt ℝ d.plusRoots q :=
    hplusAnalytic q hqStar
  have hminus (i : Fin 8) : AnalyticAt ℝ
      (fun x : ℝ ↦ d.minusRoots x i) q := by
    let proj : (Fin 8 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ d.minusRoots) q
    exact (proj.analyticAt (d.minusRoots q)).comp hminusAt
  have hplus (i : Fin 8) : AnalyticAt ℝ
      (fun x : ℝ ↦ d.plusRoots x i) q := by
    let proj : (Fin 8 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ d.plusRoots) q
    exact (proj.analyticAt (d.plusRoots q)).comp hplusAt
  have hcore (i : Fin 6) : AnalyticAt ℝ
      (fun x : ℝ ↦ restartFourCoreRoot d x i) q := by
    simpa only [restartFourCoreRoot] using hminus (restartFourCoreIndex i)
  have hexternal (g : Fin 2) : AnalyticAt ℝ
      (fun x : ℝ ↦ restartFourExternalRoot d x g) q := by
    simpa only [restartFourExternalRoot] using hplus (restartFourExternalIndex g)
  have hcorePair (i : Fin 6) : AnalyticAt ℝ
      (fun x : ℝ × ℝ ↦ restartFourCoreRoot d x.1 i) qa := by
    change AnalyticAt ℝ
      ((fun x : ℝ ↦ restartFourCoreRoot d x i) ∘ Prod.fst) qa
    exact (hcore i).comp analyticAt_fst
  have hexternalPair (g : Fin 2) : AnalyticAt ℝ
      (fun x : ℝ × ℝ ↦ restartFourExternalRoot d x.1 g) qa := by
    change AnalyticAt ℝ
      ((fun x : ℝ ↦ restartFourExternalRoot d x g) ∘ Prod.fst) qa
    exact (hexternal g).comp analyticAt_fst
  have hdelta : AnalyticAt ℝ
      (fun x : ℝ × ℝ ↦ (restartFourDelta d x.1).eval x.2) qa := by
    have hprod := Finset.analyticAt_fun_prod Finset.univ fun i _hi ↦
      analyticAt_snd.sub (hcorePair i)
    simpa [restartFourDelta, eval_prod] using hprod
  have hpAt : AnalyticAt ℝ
      (fun x : ℝ × ℝ ↦ restartFourP.eval x.2) qa := by
    have hp : AnalyticAt ℝ (fun y : ℝ ↦ restartFourP.eval y) a :=
      AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) restartFourP a (mem_univ a)
    change AnalyticAt ℝ ((fun y : ℝ ↦ restartFourP.eval y) ∘ Prod.snd) qa
    exact hp.comp (f := fun x : ℝ × ℝ ↦ x.2) analyticAt_snd
  have hqEval : AnalyticAt ℝ
      (fun x : ℝ × ℝ ↦ (restartFourQ x.1).eval x.2) qa := by
    have hfixed : AnalyticAt ℝ
        (fun x : ℝ × ℝ ↦
          ∏ i : Fin 3, (x.2 - restartFourQFixedRoot i)) qa :=
      Finset.analyticAt_fun_prod Finset.univ fun i _hi ↦
        analyticAt_snd.sub analyticAt_const
    have hform := (analyticAt_snd.sub analyticAt_fst).mul hfixed
    simp only [restartFourQ, eval_mul, eval_sub, eval_X, eval_C, eval_prod]
    change AnalyticAt ℝ
      (((fun x : ℝ × ℝ ↦ x.2) - fun x : ℝ × ℝ ↦ x.1) *
        fun x : ℝ × ℝ ↦
          ∏ i : Fin 3, (x.2 - restartFourQFixedRoot i)) qa
    exact hform
  have hdeltaExternal (g : Fin 2) : AnalyticAt ℝ
      (fun x : ℝ × ℝ ↦
        (restartFourDelta d x.1).eval (restartFourExternalRoot d x.1 g)) qa := by
    have hprod := Finset.analyticAt_fun_prod Finset.univ fun i _hi ↦
      (hexternalPair g).sub (hcorePair i)
    simpa [restartFourDelta, eval_prod] using hprod
  have hpExternal (g : Fin 2) : AnalyticAt ℝ
      (fun x : ℝ × ℝ ↦
        restartFourP.eval (restartFourExternalRoot d x.1 g)) qa := by
    have hp : AnalyticAt ℝ (fun y : ℝ ↦ restartFourP.eval y)
        (restartFourExternalRoot d q g) :=
      AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) restartFourP
        (restartFourExternalRoot d q g) (mem_univ _)
    change AnalyticAt ℝ
      ((fun y : ℝ ↦ restartFourP.eval y) ∘
        fun x : ℝ × ℝ ↦ restartFourExternalRoot d x.1 g) qa
    exact hp.comp
      (f := fun x : ℝ × ℝ ↦ restartFourExternalRoot d x.1 g)
      (hexternalPair g)
  have hqExternal (g : Fin 2) : AnalyticAt ℝ
      (fun x : ℝ × ℝ ↦
        (restartFourQ x.1).eval (restartFourExternalRoot d x.1 g)) qa := by
    have hfixed : AnalyticAt ℝ
        (fun x : ℝ × ℝ ↦
          ∏ i : Fin 3,
            (restartFourExternalRoot d x.1 g - restartFourQFixedRoot i)) qa :=
      Finset.analyticAt_fun_prod Finset.univ fun i _hi ↦
        (hexternalPair g).sub analyticAt_const
    have hform := ((hexternalPair g).sub analyticAt_fst).mul hfixed
    simp only [restartFourQ, eval_mul, eval_sub, eval_X, eval_C, eval_prod]
    change AnalyticAt ℝ
      (((fun x : ℝ × ℝ ↦ restartFourExternalRoot d x.1 g) -
          fun x : ℝ × ℝ ↦ x.1) *
        fun x : ℝ × ℝ ↦
          ∏ i : Fin 3,
            (restartFourExternalRoot d x.1 g - restartFourQFixedRoot i)) qa
    exact hform
  refine
    { amplitude := ?_
      kappa := ?_
      normal := ?_
      tangent := ?_
      ell := ?_
      externalRoot := hexternalPair
      deltaExternal := hdeltaExternal }
  · intro g
    have hampAt : AnalyticAt ℝ d.amplitude q :=
      hamplitudeAnalytic q hqStar
    let proj : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) g
    have hg : AnalyticAt ℝ (fun x : ℝ ↦ d.amplitude x g) q := by
      change AnalyticAt ℝ (proj ∘ d.amplitude) q
      exact (proj.analyticAt (d.amplitude q)).comp hampAt
    change AnalyticAt ℝ ((fun x : ℝ ↦ d.amplitude x g) ∘ Prod.fst) qa
    exact hg.comp analyticAt_fst
  · change AnalyticAt ℝ
      ((fun x : ℝ × ℝ ↦ 2 *
          (restartFourDelta d x.1).eval x.2) /
        fun _ : ℝ × ℝ ↦ restartFourC) qa
    have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
    exact (analyticAt_const.mul hdelta).div analyticAt_const hC
  · intro g
    have hxne : restartFourExternalRoot d q g ≠ a := (hdenom a haMem g).1
    have hpne : restartFourP.eval a ≠ 0 := (hdenom a haMem g).2.1
    have hqne : (restartFourQ q).eval a ≠ 0 := (hdenom a haMem g).2.2.1
    have hden := (hexternalPair g).sub analyticAt_snd
    change AnalyticAt ℝ
      (((fun x : ℝ × ℝ ↦ 4 *
              restartFourP.eval (restartFourExternalRoot d x.1 g)) /
            (fun x : ℝ × ℝ ↦ restartFourExternalRoot d x.1 g - x.2)) *
        (((fun x : ℝ × ℝ ↦
                restartFourP.eval (restartFourExternalRoot d x.1 g)) /
              (fun x : ℝ × ℝ ↦ restartFourP.eval x.2)) -
          ((fun x : ℝ × ℝ ↦
                (restartFourQ x.1).eval
                  (restartFourExternalRoot d x.1 g)) /
              (fun x : ℝ × ℝ ↦ (restartFourQ x.1).eval x.2)))) qa
    exact ((analyticAt_const.mul (hpExternal g)).div hden
        (sub_ne_zero.mpr hxne)).mul
      (((hpExternal g).div hpAt hpne).sub
        ((hqExternal g).div hqEval hqne))
  · intro g j
    have htangentAt : AnalyticAt ℝ
        (fun x : ℝ × ℝ ↦ d.tangent x.1 x.2) qa :=
      htangentAnalytic qa ⟨hqStar, haMem⟩
    let projg : (Fin 2 → Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
      ContinuousLinearMap.proj (R := ℝ) g
    let projj : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    have hg : AnalyticAt ℝ
        (fun x : ℝ × ℝ ↦ d.tangent x.1 x.2 g) qa := by
      change AnalyticAt ℝ
        (projg ∘ fun x : ℝ × ℝ ↦ d.tangent x.1 x.2) qa
      exact (projg.analyticAt (d.tangent q a)).comp
        (f := fun x : ℝ × ℝ ↦ d.tangent x.1 x.2) htangentAt
    change AnalyticAt ℝ
      (projj ∘ fun x : ℝ × ℝ ↦ d.tangent x.1 x.2 g) qa
    exact (projj.analyticAt (d.tangent q a g)).comp
      (f := fun x : ℝ × ℝ ↦ d.tangent x.1 x.2 g) hg
  · intro g
    have hxne : restartFourExternalRoot d q g ≠ a := (hdenom a haMem g).1
    have hden := (hexternalPair g).sub analyticAt_snd
    change AnalyticAt ℝ
      (((fun _ : ℝ × ℝ ↦ (-2 / restartFourC)) *
          ((fun x : ℝ × ℝ ↦
              (restartFourDelta d x.1).eval
                (restartFourExternalRoot d x.1 g)) -
            fun x : ℝ × ℝ ↦ (restartFourDelta d x.1).eval x.2)) /
        fun x : ℝ × ℝ ↦ restartFourExternalRoot d x.1 g - x.2) qa
    exact (analyticAt_const.mul ((hdeltaExternal g).sub hdelta)).div
      hden (sub_ne_zero.mpr hxne)

/-- The zero-quadratic scalar leading field, retaining the certified Hopf
parameter as an explicit variable. -/
def restartFourLeadingFamily
    (d : RestartFourAlgebraicData)
    (qz : ℝ × (Fin 7 → ℝ)) : Fin 7 → ℝ :=
  restartFourLeadingField d (fun _ ↦ 0) (fun _ _ ↦ 0) qz.1 qz.2

/-- The complete nonlinear leading family is jointly analytic in the Hopf
parameter and all seven scalar state variables at the selected equilibrium. -/
theorem restartFourLeadingFamily_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ (restartFourLeadingFamily d)
      (d.qStar, restartFourLeadingEquilibrium d d.qStar) := by
  let q := d.qStar
  let z₀ := restartFourLeadingEquilibrium d q
  let qz₀ : ℝ × (Fin 7 → ℝ) := (q, z₀)
  have hreg := restartFourLeadingFamilyCoefficientAnalyticity_of_certificate hd
  have hq : AnalyticAt ℝ
      (fun qz : ℝ × (Fin 7 → ℝ) ↦ qz.1) qz₀ := analyticAt_fst
  have hcoord (j : Fin 7) : AnalyticAt ℝ
      (fun qz : ℝ × (Fin 7 → ℝ) ↦ qz.2 j) qz₀ := by
    let proj : (Fin 7 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    have hp : AnalyticAt ℝ (fun z : Fin 7 → ℝ ↦ z j) z₀ := by
      change AnalyticAt ℝ proj z₀
      exact proj.analyticAt z₀
    change AnalyticAt ℝ
      ((fun z : Fin 7 → ℝ ↦ z j) ∘ Prod.snd) qz₀
    exact hp.comp
      (f := fun qz : ℝ × (Fin 7 → ℝ) ↦ qz.2) analyticAt_snd
  have hqa : AnalyticAt ℝ
      (fun qz : ℝ × (Fin 7 → ℝ) ↦ (qz.1, qz.2 0)) qz₀ :=
    hq.prod (hcoord 0)
  have hcomp {f : ℝ × ℝ → ℝ}
      (hf : AnalyticAt ℝ f (q, d.alpha q)) :
      AnalyticAt ℝ
        (fun qz : ℝ × (Fin 7 → ℝ) ↦ f (qz.1, qz.2 0)) qz₀ := by
    change AnalyticAt ℝ
      (f ∘ fun qz : ℝ × (Fin 7 → ℝ) ↦ (qz.1, qz.2 0)) qz₀
    exact hf.comp
      (f := fun qz : ℝ × (Fin 7 → ℝ) ↦ (qz.1, qz.2 0)) hqa
  have hamp (g : Fin 2) := hcomp (hreg.amplitude g)
  have hkappa := hcomp hreg.kappa
  have hnormal (g : Fin 2) := hcomp (hreg.normal g)
  have htangent (g : Fin 2) (j : Fin 3) := hcomp (hreg.tangent g j)
  have hell (g : Fin 2) := hcomp (hreg.ell g)
  have hexternal (g : Fin 2) := hcomp (hreg.externalRoot g)
  have hdeltaExternal (g : Fin 2) := hcomp (hreg.deltaExternal g)
  have hexp₀ : AnalyticAt ℝ
      (fun qz : ℝ × (Fin 7 → ℝ) ↦ Real.exp (qz.2 5)) qz₀ :=
    (hcoord 5).rexp'
  have hexp₁ : AnalyticAt ℝ
      (fun qz : ℝ × (Fin 7 → ℝ) ↦ Real.exp (qz.2 6)) qz₀ :=
    (hcoord 6).rexp'
  have hnormalTerm₀ : AnalyticAt ℝ
      (((fun qz : ℝ × (Fin 7 → ℝ) ↦ d.amplitude qz.1 0) *
          fun qz ↦ Real.exp (qz.2 5)) *
        fun qz ↦ restartFourNormalCoeff d qz.1 (qz.2 0) 0) qz₀ :=
    (hamp 0).mul hexp₀ |>.mul (hnormal 0)
  have hnormalTerm₁ : AnalyticAt ℝ
      (((fun qz : ℝ × (Fin 7 → ℝ) ↦ d.amplitude qz.1 1) *
          fun qz ↦ Real.exp (qz.2 6)) *
        fun qz ↦ restartFourNormalCoeff d qz.1 (qz.2 0) 1) qz₀ :=
    (hamp 1).mul hexp₁ |>.mul (hnormal 1)
  have htangentTerm₀ (j : Fin 3) : AnalyticAt ℝ
      (((fun qz : ℝ × (Fin 7 → ℝ) ↦ d.amplitude qz.1 0) *
          fun qz ↦ Real.exp (qz.2 5)) *
        fun qz ↦ d.tangent qz.1 (qz.2 0) 0 j) qz₀ :=
    (hamp 0).mul hexp₀ |>.mul (htangent 0 j)
  have htangentTerm₁ (j : Fin 3) : AnalyticAt ℝ
      (((fun qz : ℝ × (Fin 7 → ℝ) ↦ d.amplitude qz.1 1) *
          fun qz ↦ Real.exp (qz.2 6)) *
        fun qz ↦ d.tangent qz.1 (qz.2 0) 1 j) qz₀ :=
    (hamp 1).mul hexp₁ |>.mul (htangent 1 j)
  have hDApply (g : Fin 2) : AnalyticAt ℝ
      (fun qz : ℝ × (Fin 7 → ℝ) ↦
        restartFourDApply d qz.1 g ![qz.2 2, qz.2 3, qz.2 4]) qz₀ := by
    change AnalyticAt ℝ
      ((fun _ : ℝ × (Fin 7 → ℝ) ↦ (-2 / restartFourC)) *
        ((fun qz : ℝ × (Fin 7 → ℝ) ↦
            (restartFourDelta d qz.1).eval
              (restartFourExternalRoot d qz.1 g)) *
            (((fun qz : ℝ × (Fin 7 → ℝ) ↦ qz.2 4) *
                fun qz ↦ restartFourExternalRoot d qz.1 g) +
              fun qz ↦ qz.2 3) +
          (fun _ : ℝ × (Fin 7 → ℝ) ↦ 2) * fun qz ↦ qz.2 2)) qz₀
    exact analyticAt_const.mul
      ((hdeltaExternal g).mul
          (((hcoord 4).mul (hexternal g)).add (hcoord 3)) |>.add
        (analyticAt_const.mul (hcoord 2)))
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · change AnalyticAt ℝ
      ((fun qz : ℝ × (Fin 7 → ℝ) ↦
          restartFourKappa d qz.1 (qz.2 0)) *
        fun qz ↦ qz.2 1) qz₀
    exact hkappa.mul (hcoord 1)
  · simp [restartFourLeadingFamily, restartFourLeadingField,
      Fin.sum_univ_two]
    change AnalyticAt ℝ
      ((fun qz : ℝ × (Fin 7 → ℝ) ↦ qz.2 1) +
        ((((fun qz : ℝ × (Fin 7 → ℝ) ↦ d.amplitude qz.1 0) *
              fun qz ↦ Real.exp (qz.2 5)) *
              fun qz ↦ restartFourNormalCoeff d qz.1 (qz.2 0) 0) +
            ((fun qz : ℝ × (Fin 7 → ℝ) ↦ d.amplitude qz.1 1) *
              fun qz ↦ Real.exp (qz.2 6)) *
              fun qz ↦ restartFourNormalCoeff d qz.1 (qz.2 0) 1)) qz₀
    exact (hcoord 1).add (hnormalTerm₀.add hnormalTerm₁)
  · simp [restartFourLeadingFamily, restartFourLeadingField,
      Fin.sum_univ_two]
    change AnalyticAt ℝ
      ((fun qz : ℝ × (Fin 7 → ℝ) ↦ qz.2 2) +
        ((((fun qz : ℝ × (Fin 7 → ℝ) ↦ d.amplitude qz.1 0) *
              fun qz ↦ Real.exp (qz.2 5)) *
              fun qz ↦ d.tangent qz.1 (qz.2 0) 0 0) +
            ((fun qz : ℝ × (Fin 7 → ℝ) ↦ d.amplitude qz.1 1) *
              fun qz ↦ Real.exp (qz.2 6)) *
              fun qz ↦ d.tangent qz.1 (qz.2 0) 1 0)) qz₀
    exact (hcoord 2).add ((htangentTerm₀ 0).add (htangentTerm₁ 0))
  · simp [restartFourLeadingFamily, restartFourLeadingField,
      Fin.sum_univ_two]
    change AnalyticAt ℝ
      ((fun qz : ℝ × (Fin 7 → ℝ) ↦ qz.2 3) +
        ((((fun qz : ℝ × (Fin 7 → ℝ) ↦ d.amplitude qz.1 0) *
              fun qz ↦ Real.exp (qz.2 5)) *
              fun qz ↦ d.tangent qz.1 (qz.2 0) 0 1) +
            ((fun qz : ℝ × (Fin 7 → ℝ) ↦ d.amplitude qz.1 1) *
              fun qz ↦ Real.exp (qz.2 6)) *
              fun qz ↦ d.tangent qz.1 (qz.2 0) 1 1)) qz₀
    exact (hcoord 3).add ((htangentTerm₀ 1).add (htangentTerm₁ 1))
  · simp [restartFourLeadingFamily, restartFourLeadingField,
      Fin.sum_univ_two]
    change AnalyticAt ℝ
      ((fun qz : ℝ × (Fin 7 → ℝ) ↦ qz.2 4) +
        ((((fun qz : ℝ × (Fin 7 → ℝ) ↦ d.amplitude qz.1 0) *
              fun qz ↦ Real.exp (qz.2 5)) *
              fun qz ↦ d.tangent qz.1 (qz.2 0) 0 2) +
            ((fun qz : ℝ × (Fin 7 → ℝ) ↦ d.amplitude qz.1 1) *
              fun qz ↦ Real.exp (qz.2 6)) *
              fun qz ↦ d.tangent qz.1 (qz.2 0) 1 2)) qz₀
    exact (hcoord 4).add ((htangentTerm₀ 2).add (htangentTerm₁ 2))
  · simp only [restartFourLeadingFamily, restartFourLeadingField,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (analyticAt_const.add ((hell 0).mul (hcoord 1))).add (hDApply 0)
  · simp only [restartFourLeadingFamily, restartFourLeadingField,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (analyticAt_const.add ((hell 1).mul (hcoord 1))).add (hDApply 1)

end

end ProofProject
