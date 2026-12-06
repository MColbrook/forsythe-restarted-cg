module

public import ProofProject.RestartFourAffineJointAnalyticity

@[expose] public section


/-!
# Joint analyticity of the restart-four affine return

The parameter and affine state vary simultaneously in the shadowing
construction. This module supplies the corresponding local regularity of
the explicit chart, its inverse, and the canonical two-block return.
-/

namespace ProofProject

noncomputable section

open Polynomial

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourWeight" => (Fin 8 → ℝ)

private theorem restartFourCriticalB_analyticAt_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) (j : Fin 3) :
    AnalyticAt ℝ (fun q ↦ restartFourCriticalB d q j) d.qStar := by
  have heqCoord (i : Fin 7) : AnalyticAt ℝ
      (fun q ↦ restartFourLeadingEquilibrium d q i) d.qStar := by
    let proj : RestartFourState →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ restartFourLeadingEquilibrium d) d.qStar
    exact (proj.analyticAt _).comp
      (restartFourLeadingEquilibrium_analyticAt hd)
  fin_cases j
  · simpa [restartFourLeadingEquilibrium] using heqCoord 2
  · simpa [restartFourLeadingEquilibrium] using heqCoord 3
  · simpa [restartFourLeadingEquilibrium] using heqCoord 4

/-- The explicit affine chart varies analytically with both the spectral
parameter and its state at the certified equilibrium. -/
theorem restartFourAffineChartToWeight_joint_analyticAt_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ
      (fun qc : ℝ × RestartFourState ↦
        restartFourAffineChartToWeight d qc.1
          (restartFourCriticalB d qc.1) qc.2)
      (d.qStar, restartFourLeadingEquilibrium d d.qStar) := by
  let p : ℝ × RestartFourState :=
    (d.qStar, restartFourLeadingEquilibrium d d.qStar)
  have hq : AnalyticAt ℝ (fun qc : ℝ × RestartFourState ↦ qc.1) p :=
    analyticAt_fst
  have hadd {f g : ℝ × RestartFourState → ℝ}
      (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p) :
      AnalyticAt ℝ (fun x ↦ f x + g x) p := by
    apply (hf.add hg).congr
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  have hsub {f g : ℝ × RestartFourState → ℝ}
      (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p) :
      AnalyticAt ℝ (fun x ↦ f x - g x) p := by
    apply (hf.sub hg).congr
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  have hc (i : Fin 7) : AnalyticAt ℝ
      (fun qc : ℝ × RestartFourState ↦ qc.2 i) p := by
    let proj : RestartFourState →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ Prod.snd) p
    exact (proj.analyticAt p.2).comp analyticAt_snd
  have hqa : AnalyticAt ℝ
      (fun qc : ℝ × RestartFourState ↦ (qc.1, qc.2 0)) p :=
    hq.prod (hc 0)
  have hp (i : Fin 6) : AnalyticAt ℝ
      (fun qc : ℝ × RestartFourState ↦
        restartFourWeightP d qc.1 (qc.2 0) i) p := by
    change AnalyticAt ℝ
      ((fun qa : ℝ × ℝ ↦ restartFourWeightP d qa.1 qa.2 i) ∘
        fun qc : ℝ × RestartFourState ↦ (qc.1, qc.2 0)) p
    exact (restartFourWeightP_joint_analyticAt_of_certificate hd i).comp_of_eq
      hqa (by simp [p, restartFourLeadingEquilibrium])
  have hb (j : Fin 3) : AnalyticAt ℝ
      (fun qc : ℝ × RestartFourState ↦ restartFourCriticalB d qc.1 j) p := by
    change AnalyticAt ℝ
      ((fun q ↦ restartFourCriticalB d q j) ∘
        fun qc : ℝ × RestartFourState ↦ qc.1) p
    exact (restartFourCriticalB_analyticAt_of_certificate hd j).comp
      (f := fun qc : ℝ × RestartFourState ↦ qc.1) hq
  change AnalyticAt ℝ
    (fun qc : ℝ × RestartFourState ↦
      restartFourAffineChartToWeight d qc.1
        (restartFourCriticalB d qc.1) qc.2) p
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · simpa [restartFourAffineChartToWeight] using hp 0
  · simpa [restartFourAffineChartToWeight] using hadd (hp 1) (hc 1)
  · simpa [restartFourAffineChartToWeight] using
      hadd (hp 2) (hsub (hc 2) (hb 0))
  · simpa [restartFourAffineChartToWeight] using
      hadd (hp 3) (hsub (hc 3) (hb 1))
  · simpa [restartFourAffineChartToWeight] using
      hadd (hp 4) (hsub (hc 4) (hb 2))
  · simpa [restartFourAffineChartToWeight] using
      hsub (hsub (hsub
        (hsub (hsub (hsub (hp 5) (hc 1))
          (hsub (hc 2) (hb 0)))
          (hsub (hc 3) (hb 1)))
          (hsub (hc 4) (hb 2))) (hc 5)) (hc 6)
  · simpa [restartFourAffineChartToWeight] using hc 5
  · simpa [restartFourAffineChartToWeight] using hc 6

/-- The explicit inverse chart varies analytically with both the spectral
parameter and the weight at the certified fixed-sheet weight. -/
theorem restartFourAffineWeightToChart_joint_analyticAt_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        restartFourAffineWeightToChart d qw.1
          (restartFourCriticalB d qw.1) qw.2)
      (d.qStar,
        restartFourEmbeddedWeightP d d.qStar (d.alpha d.qStar)) := by
  let wP := restartFourEmbeddedWeightP d d.qStar (d.alpha d.qStar)
  let p : ℝ × RestartFourWeight := (d.qStar, wP)
  rcases (hd.2.2.2.2.2.1 d.qStar hd.2.2.2.2.2.2.1) with
    ⟨hminus, _hplus, hfactor, _halphaMem, _hcritical,
      _hcriticalUnique, _hdenom, _hweights, _hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
      _hderivLower, _hderivUpper⟩
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d d.qStar) :=
    (hminus.1.comp hcoreIndex).injective
  have hQ0 : (restartFourQ d.qStar).eval
      (restartFourCoreRoot d d.qStar 0) ≠ 0 :=
    restartFourQ_eval_coreRoot_ne_zero hfactor 0
  have hDelta0 : (restartFourDelta d d.qStar).derivative.eval
      (restartFourCoreRoot d d.qStar 0) ≠ 0 :=
    restartFourDelta_derivative_coreRoot_ne_zero hcore 0
  have hq : AnalyticAt ℝ (fun qw : ℝ × RestartFourWeight ↦ qw.1) p :=
    analyticAt_fst
  have hw (i : Fin 8) : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦ qw.2 i) p := by
    let proj : RestartFourWeight →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ Prod.snd) p
    exact (proj.analyticAt p.2).comp analyticAt_snd
  have hroot (i : Fin 6) : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦ restartFourCoreRoot d qw.1 i) p := by
    change AnalyticAt ℝ
      ((fun q ↦ restartFourCoreRoot d q i) ∘
        fun qw : ℝ × RestartFourWeight ↦ qw.1) p
    exact (restartFourCoreRoot_analyticAt_of_certificate hd i).comp
      (f := fun qw : ℝ × RestartFourWeight ↦ qw.1) hq
  have hdelta : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        (restartFourDelta d qw.1).derivative.eval
          (restartFourCoreRoot d qw.1 0)) p := by
    rw [show (fun qw : ℝ × RestartFourWeight ↦
        (restartFourDelta d qw.1).derivative.eval
          (restartFourCoreRoot d qw.1 0)) =
      fun qw ↦ ∏ j ∈ (Finset.univ.erase (0 : Fin 6)),
        (restartFourCoreRoot d qw.1 0 - restartFourCoreRoot d qw.1 j) by
      funext qw
      simpa only [restartFourDelta, Lagrange.nodal, eval_prod, eval_sub,
        eval_X, eval_C] using
        (Lagrange.eval_nodal_derivative_eval_node_eq
          (R := ℝ) (s := (Finset.univ : Finset (Fin 6)))
          (v := restartFourCoreRoot d qw.1) (Finset.mem_univ 0))]
    apply Finset.analyticAt_fun_prod
    intro j _
    exact (hroot 0).sub (hroot j)
  have hQeval : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        (restartFourQ qw.1).eval (restartFourCoreRoot d qw.1 0)) p := by
    simp only [restartFourQ, eval_mul, eval_sub, eval_X, eval_C, eval_prod]
    apply ((hroot 0).sub hq).mul
    apply Finset.analyticAt_fun_prod
    intro j _
    exact (hroot 0).sub analyticAt_const
  have ha : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        restartFourAffineChartRecovery d qw.1 qw.2) p := by
    unfold restartFourAffineChartRecovery
    dsimp only
    exact (hroot 0).sub (((hw 0).mul hdelta).div hQeval hQ0)
  have haBase : restartFourAffineChartRecovery d d.qStar wP =
      d.alpha d.qStar := by
    dsimp only [wP]
    rw [← restartFourAffineChartToWeight_leadingEquilibrium d d.qStar]
    simpa [restartFourLeadingEquilibrium] using
      (restartFourAffineChartRecovery_toWeight
        (d := d) (q := d.qStar)
        (b := restartFourCriticalB d d.qStar) hQ0 hDelta0
        (restartFourLeadingEquilibrium d d.qStar))
  have hqa : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        (qw.1, restartFourAffineChartRecovery d qw.1 qw.2)) p :=
    hq.prod ha
  have hp (i : Fin 6) : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        restartFourWeightP d qw.1
          (restartFourAffineChartRecovery d qw.1 qw.2) i) p := by
    change AnalyticAt ℝ
      ((fun qa : ℝ × ℝ ↦ restartFourWeightP d qa.1 qa.2 i) ∘
        fun qw : ℝ × RestartFourWeight ↦
          (qw.1, restartFourAffineChartRecovery d qw.1 qw.2)) p
    exact (restartFourWeightP_joint_analyticAt_of_certificate hd i).comp_of_eq
      hqa (by simp [p, wP, haBase])
  have hb (j : Fin 3) : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦ restartFourCriticalB d qw.1 j) p := by
    change AnalyticAt ℝ
      ((fun q ↦ restartFourCriticalB d q j) ∘
        fun qw : ℝ × RestartFourWeight ↦ qw.1) p
    exact (restartFourCriticalB_analyticAt_of_certificate hd j).comp
      (f := fun qw : ℝ × RestartFourWeight ↦ qw.1) hq
  have hadd {f g : ℝ × RestartFourWeight → ℝ}
      (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p) :
      AnalyticAt ℝ (fun x ↦ f x + g x) p := by
    apply (hf.add hg).congr
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  have hsub {f g : ℝ × RestartFourWeight → ℝ}
      (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p) :
      AnalyticAt ℝ (fun x ↦ f x - g x) p := by
    apply (hf.sub hg).congr
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  change AnalyticAt ℝ
    (fun qw : ℝ × RestartFourWeight ↦
      restartFourAffineWeightToChart d qw.1
        (restartFourCriticalB d qw.1) qw.2) p
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · simpa [restartFourAffineWeightToChart] using ha
  · simpa [restartFourAffineWeightToChart] using hsub (hw 1) (hp 1)
  · simpa [restartFourAffineWeightToChart] using
      hadd (hb 0) (hsub (hw 2) (hp 2))
  · simpa [restartFourAffineWeightToChart] using
      hadd (hb 1) (hsub (hw 3) (hp 3))
  · simpa [restartFourAffineWeightToChart] using
      hadd (hb 2) (hsub (hw 4) (hp 4))
  · simpa [restartFourAffineWeightToChart] using hw 6
  · simpa [restartFourAffineWeightToChart] using hw 7

/-- The affine-chart two-block return is jointly analytic in the
spectral parameter and state at the certified critical equilibrium. -/
theorem restartFourAffineExactChartReturn_joint_analyticAt_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ
      (fun qc : ℝ × RestartFourState ↦
        restartFourExactChartReturn d qc.1
          (restartFourAffineChartToWeight d qc.1
            (restartFourCriticalB d qc.1))
          (restartFourAffineWeightToChart d qc.1
            (restartFourCriticalB d qc.1)) qc.2)
      (d.qStar, restartFourLeadingEquilibrium d d.qStar) := by
  let wP := restartFourEmbeddedWeightP d d.qStar (d.alpha d.qStar)
  let wQ := restartFourEmbeddedWeightQ d d.qStar (d.alpha d.qStar)
  let p : ℝ × RestartFourState :=
    (d.qStar, restartFourLeadingEquilibrium d d.qStar)
  rcases (hd.2.2.2.2.2.1 d.qStar hd.2.2.2.2.2.2.1) with
    ⟨hminus, _hplus, hfactor, _halphaMem, _hcritical,
      _hcriticalUnique, _hdenom, _hweights, _hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
      _hderivLower, _hderivUpper⟩
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d d.qStar) :=
    (hminus.1.comp hcoreIndex).injective
  have hchartBase :
      restartFourAffineChartToWeight d d.qStar
          (restartFourCriticalB d d.qStar)
          (restartFourLeadingEquilibrium d d.qStar) = wP := by
    simpa only [wP] using
      restartFourAffineChartToWeight_leadingEquilibrium d d.qStar
  have hdetP :
      (finiteMomentGram 4 (restartFourSelectedSpectrum d d.qStar) wP).det ≠ 0 := by
    simpa only [wP] using
      restartFourEmbeddedWeightP_momentGram_det_ne_zero_of_certificate
        hd hd.2.2.2.2.2.2.1
  have hdetQ :
      (finiteMomentGram 4 (restartFourSelectedSpectrum d d.qStar) wQ).det ≠ 0 := by
    simpa only [wQ] using
      restartFourEmbeddedWeightQ_momentGram_det_ne_zero_of_certificate
        hd hd.2.2.2.2.2.2.1
  have hzeroP :
      (canonicalMonicPolynomial 4
        (restartFourSelectedSpectrum d d.qStar) wP).eval 0 ≠ 0 := by
    rw [← restartFourP_eq_canonicalMonicPolynomial_embeddedWeightP
      hfactor hcore hdetP]
    exact restartFourP_eval_zero_ne
  have henergyP : canonicalResidualEnergy 4
      (restartFourSelectedSpectrum d d.qStar) wP ≠ 0 := by
    rw [show canonicalResidualEnergy 4
        (restartFourSelectedSpectrum d d.qStar) wP =
      (restartFourP.eval 0)⁻¹ ^ 2 * restartFourC by
        simpa only [wP] using
          restartFourCanonicalResidualEnergy_embeddedWeightP
            hfactor hcore hdetP]
    exact mul_ne_zero
      (pow_ne_zero 2 (inv_ne_zero restartFourP_eval_zero_ne))
      (by norm_num [restartFourC])
  have hmap : generalSquaredWeightMap 4
      (restartFourSelectedSpectrum d d.qStar) wP = wQ := by
    simpa only [wP, wQ] using
      restartFourSquaredWeightMap_embeddedWeightP_eq_weightQ
        hfactor hcore hdetP restartFourP_eval_zero_ne
  have hzeroQ :
      (canonicalMonicPolynomial 4
        (restartFourSelectedSpectrum d d.qStar) wQ).eval 0 ≠ 0 := by
    rw [← restartFourQ_eq_canonicalMonicPolynomial_embeddedWeightQ
      hfactor hcore hdetQ]
    exact restartFourQ_eval_zero_ne_of_mem hd.2.2.2.2.2.2.1
  have henergyQ : canonicalResidualEnergy 4
      (restartFourSelectedSpectrum d d.qStar) wQ ≠ 0 := by
    rw [show canonicalResidualEnergy 4
        (restartFourSelectedSpectrum d d.qStar) wQ =
      ((restartFourQ d.qStar).eval 0)⁻¹ ^ 2 * restartFourC by
        simpa only [wQ] using
          restartFourCanonicalResidualEnergy_embeddedWeightQ
            hfactor hcore hdetQ]
    exact mul_ne_zero
      (pow_ne_zero 2
        (inv_ne_zero (restartFourQ_eval_zero_ne_of_mem
          hd.2.2.2.2.2.2.1)))
      (by norm_num [restartFourC])
  have hq : AnalyticAt ℝ (fun qc : ℝ × RestartFourState ↦ qc.1) p :=
    analyticAt_fst
  have hlam (i : Fin 8) : AnalyticAt ℝ
      (fun qc : ℝ × RestartFourState ↦
        restartFourSelectedSpectrum d qc.1 i) p := by
    change AnalyticAt ℝ
      ((fun q ↦ restartFourSelectedSpectrum d q i) ∘
        fun qc : ℝ × RestartFourState ↦ qc.1) p
    exact (restartFourSelectedSpectrum_analyticAt_of_certificate hd i).comp
      (f := fun qc : ℝ × RestartFourState ↦ qc.1) hq
  have hchart :=
    restartFourAffineChartToWeight_joint_analyticAt_of_certificate hd
  have hw (i : Fin 8) : AnalyticAt ℝ
      (fun qc : ℝ × RestartFourState ↦
        restartFourAffineChartToWeight d qc.1
          (restartFourCriticalB d qc.1) qc.2 i) p := by
    let proj : RestartFourWeight →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ
      (proj ∘ fun qc : ℝ × RestartFourState ↦
        restartFourAffineChartToWeight d qc.1
          (restartFourCriticalB d qc.1) qc.2) p
    exact (proj.analyticAt _).comp (by simpa only [p] using hchart)
  have hreturn : AnalyticAt ℝ
      (fun qc : ℝ × RestartFourState ↦
        restartFourSelectedSquaredWeightReturn d qc.1
          (restartFourAffineChartToWeight d qc.1
            (restartFourCriticalB d qc.1) qc.2)) p := by
    unfold restartFourSelectedSquaredWeightReturn
    apply analyticAt_generalSquaredWeightReturn_comp 4
      (fun qc : ℝ × RestartFourState ↦
        restartFourSelectedSpectrum d qc.1)
      (fun qc : ℝ × RestartFourState ↦
        restartFourAffineChartToWeight d qc.1
          (restartFourCriticalB d qc.1) qc.2)
      hlam hw
    · simpa only [p, hchartBase] using hdetP
    · simpa only [p, hchartBase] using hzeroP
    · simpa only [p, hchartBase] using henergyP
    · simpa only [p, hchartBase, hmap] using hdetQ
    · simpa only [p, hchartBase, hmap] using hzeroQ
    · simpa only [p, hchartBase, hmap] using henergyQ
  have hreturnBase :
      restartFourSelectedSquaredWeightReturn d d.qStar wP = wP := by
    exact restartFourSelectedSquaredWeightReturn_embeddedWeightP
      hfactor hcore hdetP hdetQ restartFourP_eval_zero_ne
        (restartFourQ_eval_zero_ne_of_mem hd.2.2.2.2.2.2.1)
  have hinverse :=
    restartFourAffineWeightToChart_joint_analyticAt_of_certificate hd
  have hpair : AnalyticAt ℝ
      (fun qc : ℝ × RestartFourState ↦
        (qc.1, restartFourSelectedSquaredWeightReturn d qc.1
          (restartFourAffineChartToWeight d qc.1
            (restartFourCriticalB d qc.1) qc.2))) p :=
    hq.prod hreturn
  have hfull := hinverse.comp_of_eq hpair (by
    apply Prod.ext
    · rfl
    · simpa only [p, hchartBase] using hreturnBase)
  change AnalyticAt ℝ
    (fun qc : ℝ × RestartFourState ↦
      restartFourAffineWeightToChart d qc.1
        (restartFourCriticalB d qc.1)
        (restartFourSelectedSquaredWeightReturn d qc.1
          (restartFourAffineChartToWeight d qc.1
            (restartFourCriticalB d qc.1) qc.2))) p at hfull
  simpa only [p, restartFourExactChartReturn] using hfull

end

end ProofProject
