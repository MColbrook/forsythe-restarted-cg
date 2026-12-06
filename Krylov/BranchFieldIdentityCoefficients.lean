module
public import ProofProject.RestartFourActualLeadingHopfFamily

@[expose] public section
noncomputable section
open ProofProject Polynomial Set
namespace KrylovAnalysis.QuarticBranch

/- These two proofs follow Colbrook, Stepaniants and Townsend,
`ProofProject.RestartFourLeadingFamilyAnalyticity`, at an arbitrary point of the
certified branch. The normal variables need not equal their equilibrium values. -/
theorem coefficientsAnalyticOnBranch
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) {q : ℝ} (hqStar : q ∈ restartFourQInterval) :
    RestartFourLeadingFamilyCoefficientAnalyticity d q
      (d.alpha q) := by
  rcases hd with ⟨hminusAnalytic, hplusAnalytic, _halphaAnalytic,
    hamplitudeAnalytic, htangentAnalytic, hall, _critical,
    _hleftMargin, _hrightMargin, _hunique, _htrace, _hconstant,
    _homegaLower, _homegaUpper, _hcrossing, _hvisible⟩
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

/-- Joint analyticity of the leading field with its four quadratic coefficients set to zero. -/
theorem zeroQuadraticAnalytic
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) {q : ℝ} (hqMem : q ∈ restartFourQInterval) {z₀ : Fin 7 → ℝ} (hza : z₀ 0 = d.alpha q) :
    AnalyticAt ℝ (restartFourLeadingFamily d)
      (q, z₀) := by
  let qz₀ : ℝ × (Fin 7 → ℝ) := (q, z₀)
  have hreg := coefficientsAnalyticOnBranch hd hqMem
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
    rw [← hza] at hf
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

/-- The corresponding formula with the intrinsic quadratic coefficients. The proof follows `ProofProject.RestartFourActualLeadingHopfFamily`. -/
theorem quadraticFamilyAnalytic
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) {q : ℝ} (hqMem : q ∈ restartFourQInterval) {z : Fin 7 → ℝ} (hza : z 0 = d.alpha q)
    {beta : ℝ × ℝ → ℝ}
    {qTwo : ℝ × ℝ → Fin 3 → ℝ}
    (hbeta : AnalyticAt ℝ beta (q, d.alpha q))
    (hqTwo : ∀ j : Fin 3,
      AnalyticAt ℝ (fun qa ↦ qTwo qa j)
        (q, d.alpha q)) :
    AnalyticAt ℝ (restartFourLeadingFamilyWithQuadratic d beta qTwo)
      (q, z) := by
  let p : ℝ × (Fin 7 → ℝ) :=
    (q, z)
  have hzero := zeroQuadraticAnalytic hd hqMem hza
  have hzeroCoord (i : Fin 7) : AnalyticAt ℝ
      (fun qz : ℝ × (Fin 7 → ℝ) ↦ restartFourLeadingFamily d qz i) p := by
    let proj : (Fin 7 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ restartFourLeadingFamily d) p
    exact (proj.analyticAt (restartFourLeadingFamily d p)).comp
      (f := restartFourLeadingFamily d) (by simpa only [p] using hzero)
  have hq : AnalyticAt ℝ
      (fun qz : ℝ × (Fin 7 → ℝ) ↦ qz.1) p := analyticAt_fst
  have hcoord (i : Fin 7) : AnalyticAt ℝ
      (fun qz : ℝ × (Fin 7 → ℝ) ↦ qz.2 i) p := by
    let proj : (Fin 7 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ Prod.snd) p
    exact (proj.analyticAt p.2).comp analyticAt_snd
  have hqa : AnalyticAt ℝ
      (fun qz : ℝ × (Fin 7 → ℝ) ↦ (qz.1, qz.2 0)) p :=
    hq.prod (hcoord 0)
  have hb : AnalyticAt ℝ
      (fun qz : ℝ × (Fin 7 → ℝ) ↦ beta (qz.1, qz.2 0)) p := by
    change AnalyticAt ℝ
      (beta ∘ fun qz : ℝ × (Fin 7 → ℝ) ↦ (qz.1, qz.2 0)) p
    exact hbeta.comp_of_eq hqa (by
      simp [p, hza])
  have hqt (j : Fin 3) : AnalyticAt ℝ
      (fun qz : ℝ × (Fin 7 → ℝ) ↦ qTwo (qz.1, qz.2 0) j) p := by
    change AnalyticAt ℝ
      ((fun qa ↦ qTwo qa j) ∘
        fun qz : ℝ × (Fin 7 → ℝ) ↦ (qz.1, qz.2 0)) p
    exact (hqTwo j).comp_of_eq hqa (by
      simp [p, hza])
  have huSq : AnalyticAt ℝ
      (fun qz : ℝ × (Fin 7 → ℝ) ↦ (qz.2 1) ^ 2) p :=
    (hcoord 1).pow 2
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · simpa [restartFourLeadingFamilyWithQuadratic,
      restartFourLeadingFamily, restartFourLeadingField] using hzeroCoord 0
  · apply ((hzeroCoord 1).add (hb.mul huSq)).congr
    filter_upwards [] with qz
    simp [restartFourLeadingFamilyWithQuadratic,
      restartFourLeadingFamily, restartFourLeadingField,
      Fin.sum_univ_two]
    ring
  · apply ((hzeroCoord 2).add ((hqt 0).mul huSq)).congr
    filter_upwards [] with qz
    simp [restartFourLeadingFamilyWithQuadratic,
      restartFourLeadingFamily, restartFourLeadingField,
      Fin.sum_univ_two]
    ring
  · apply ((hzeroCoord 3).add ((hqt 1).mul huSq)).congr
    filter_upwards [] with qz
    simp [restartFourLeadingFamilyWithQuadratic,
      restartFourLeadingFamily, restartFourLeadingField,
      Fin.sum_univ_two]
    ring
  · apply ((hzeroCoord 4).add ((hqt 2).mul huSq)).congr
    filter_upwards [] with qz
    simp [restartFourLeadingFamilyWithQuadratic,
      restartFourLeadingFamily, restartFourLeadingField,
      Fin.sum_univ_two]
    ring
  · simpa [restartFourLeadingFamilyWithQuadratic,
      restartFourLeadingFamily, restartFourLeadingField] using hzeroCoord 5
  · simpa [restartFourLeadingFamilyWithQuadratic,
      restartFourLeadingFamily, restartFourLeadingField] using hzeroCoord 6

end KrylovAnalysis.QuarticBranch
