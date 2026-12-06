module

public import ProofProject.TwoRestartActualQuadraticGerm

@[expose] public section


/-!
# The restart-four configuration with the quadratic coefficients of the exact return
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators

theorem restartFourCoreIndex_injective_actualTwoRestart :
    Function.Injective restartFourCoreIndex := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [restartFourCoreIndex] at hij ⊢

theorem restartFourRemovedIndex_injective_actualTwoRestart :
    Function.Injective restartFourRemovedIndex := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [restartFourRemovedIndex] at hij ⊢

theorem restartFourExternalIndex_injective_actualTwoRestart :
    Function.Injective restartFourExternalIndex := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [restartFourExternalIndex] at hij ⊢

set_option maxHeartbeats 1200000 in
/-- The specified restart-four certificate supplies a carrier
whose complete nonlinear leading field uses the actual current-return
quadratic jet. -/
def restartFourCurrentActualSpectralConfiguration
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    SpectralElevatableHopfConfiguration 4 := by
  have hd' := hd
  let beta := restartFourCurrentActualBeta d hd'
  let qTwo := restartFourCurrentActualQTwo d hd'
  let hbeta := restartFourCurrentActualBeta_analyticAt hd'
  let hqTwo := restartFourCurrentActualQTwo_analyticAt hd'
  let germ := restartFourCurrentActualScalarHopfLeadingGerm d hd'
  refine
    { restart_ge_four := by omega
      parameter := d.qStar
      parameterDomain := restartFourQInterval
      recoveryDomain := restartFourAlphaInterval
      parameter_mem := hd.2.2.2.2.2.2.1
      parameterDomain_mem_nhds := restartFour_eventually_parameter_mem hd'
      P := fun _ ↦ restartFourP
      Q := restartFourQ
      C0 := restartFourC
      C0_pos := by norm_num [restartFourC]
      removedRoot := restartFourRemovedRoot d
      germ := germ
      recovery_mem :=
        ((hd.2.2.2.2.2.1) d.qStar (hd.2.2.2.2.2.2.1)).2.2.2.1
      recoveryDomain_mem_nhds := ?_
      recovery_external_ne := ?_
      P_recovery_ne := ?_
      Q_recovery_ne := ?_
      amplitude_pos := ?_
      P_monic_on := by
        intro q hq
        exact restartFourP_isMonicOfDegree
      Q_monic_on := by
        intro q hq
        exact restartFourQ_isMonicOfDegree q
      factorization_on := ?_
      external_sheet_on := ?_
      coreRoot_injective_on := ?_
      removedRoot_injective_on := ?_
      core_removed_ne_on := ?_
      externalRoot_injective_on := ?_
      core_external_ne_on := ?_
      externalRoot_simple_on := ?_
      phaseP_pos := ?_
      phaseQ_pos := ?_
      evalP_analyticAt := ?_
      evalQ_analyticAt := ?_
      recovery_analyticAt :=
        (hd.2.2.1) d.qStar (hd.2.2.2.2.2.2.1)
      coreRoot_analyticAt := ?_
      removedRoot_analyticAt := ?_
      externalRoot_analyticAt := ?_
      amplitude_analyticAt := ?_
      tangent_analyticAt := ?_
      beta_analyticAt := hbeta
      qTwo_analyticAt := hqTwo
      tangentConstruction_on := ?_
      hopfFamily := restartFourAnalyticVisibleHopfFamilySeedWithQuadratic
        d hd' beta qTwo hbeta hqTwo
      hopf_parameter := rfl
      hopf_visible_recovery := rfl
      hopf_field_eq := ?_
      hopf_equilibrium_eq := ?_
      hopfCharacteristic :=
        restartFourSpectralHopfCharacteristicGermWithQuadratic
          d hd' beta qTwo hbeta hqTwo }
  · apply Filter.mem_of_superset (isOpen_Ioo.mem_nhds halphaInterior)
    intro a ha
    simpa [restartFourAlphaInterval, restartFourAlphaLowerEndpoint,
      restartFourAlphaUpperEndpoint] using ⟨ha.1.le, ha.2.le⟩
  · intro g
    have hdata := (hd.2.2.2.2.2.1) d.qStar (hd.2.2.2.2.2.2.1)
    have halphaMem := hdata.2.2.2.1
    have htangent := hdata.2.2.2.2.2.2.1
    change restartFourExternalRoot d d.qStar g ≠ d.alpha d.qStar
    exact (htangent (d.alpha d.qStar) halphaMem g).1
  · change restartFourP.eval (d.alpha d.qStar) ≠ 0
    have hdata := (hd.2.2.2.2.2.1) d.qStar (hd.2.2.2.2.2.2.1)
    exact (hdata.2.2.2.2.2.2.1
      (d.alpha d.qStar) hdata.2.2.2.1 0).2.1
  · change (restartFourQ d.qStar).eval (d.alpha d.qStar) ≠ 0
    have hdata := (hd.2.2.2.2.2.1) d.qStar (hd.2.2.2.2.2.2.1)
    exact (hdata.2.2.2.2.2.2.1
      (d.alpha d.qStar) hdata.2.2.2.1 0).2.2.1
  · intro g
    have hdata := (hd.2.2.2.2.2.1) d.qStar (hd.2.2.2.2.2.2.1)
    change 0 < d.amplitude d.qStar g
    fin_cases g
    · exact (by positivity : 0 < (1 / (2 : ℝ) ^ 15)).trans
        hdata.2.2.2.2.2.2.2.2.2.2.1
    · exact (by norm_num : 0 < (1 / 4 : ℝ)).trans
        hdata.2.2.2.2.2.2.2.2.2.2.2.1
  · intro q hq
    have hf := ((hd.2.2.2.2.2.1) q hq).2.2.1
    change restartFourP * restartFourQ q - C restartFourC =
      restartFourDelta d q * restartFourH d q
    simpa [restartFourFminus] using hf.trans (mul_comm _ _)
  · intro q hq g
    change restartFourP.eval (restartFourExternalRoot d q g) *
      (restartFourQ q).eval (restartFourExternalRoot d q g) =
        -restartFourC
    have hplus := ((hd.2.2.2.2.2.1) q hq).2.1
    have hfactor : restartFourP * restartFourQ q + C restartFourC =
        ∏ i : Fin 8, (X - C (d.plusRoots q i)) := by
      simpa [restartFourFplus] using hplus.2
    exact eval_mul_eq_neg_C_of_ordered_add_factorization
      hfactor (restartFourExternalIndex g)
  · intro q hq
    change Function.Injective (restartFourCoreRoot d q)
    exact ((hd.2.2.2.2.2.1) q hq).1.1.injective.comp
      restartFourCoreIndex_injective_actualTwoRestart
  · intro q hq
    change Function.Injective (restartFourRemovedRoot d q)
    exact ((hd.2.2.2.2.2.1) q hq).1.1.injective.comp
      restartFourRemovedIndex_injective_actualTwoRestart
  · intro q hq i j
    change d.minusRoots q (restartFourCoreIndex i) ≠
      d.minusRoots q (restartFourRemovedIndex j)
    intro heq
    have hindex := ((hd.2.2.2.2.2.1) q hq).1.1.injective heq
    fin_cases i <;> fin_cases j <;>
      simp [restartFourCoreIndex, restartFourRemovedIndex] at hindex
  · intro q hq
    change Function.Injective (restartFourExternalRoot d q)
    exact ((hd.2.2.2.2.2.1) q hq).2.1.1.injective.comp
      restartFourExternalIndex_injective_actualTwoRestart
  · intro q hq i g heq
    change restartFourCoreRoot d q i = restartFourExternalRoot d q g at heq
    have hminus := ((hd.2.2.2.2.2.1) q hq).1
    have hcoreEval := congrArg
      (fun p : ℝ[X] ↦ p.eval (restartFourCoreRoot d q i)) hminus.2
    have hcoreZero :
        (∏ j : Fin 8, (X - C (d.minusRoots q j))).eval
          (restartFourCoreRoot d q i) = 0 := by
      rw [eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ (restartFourCoreIndex i))
      simp [restartFourCoreRoot]
    have hcore : restartFourP.eval (restartFourCoreRoot d q i) *
        (restartFourQ q).eval (restartFourCoreRoot d q i) = restartFourC := by
      rw [hcoreZero] at hcoreEval
      apply sub_eq_zero.mp
      simpa [restartFourFminus, eval_sub, eval_mul, eval_C] using hcoreEval
    have hplus := ((hd.2.2.2.2.2.1) q hq).2.1
    have hplusFactor : restartFourP * restartFourQ q + C restartFourC =
        ∏ j : Fin 8, (X - C (d.plusRoots q j)) := by
      simpa [restartFourFplus] using hplus.2
    have hext := eval_mul_eq_neg_C_of_ordered_add_factorization
      hplusFactor (restartFourExternalIndex g)
    change restartFourP.eval (restartFourExternalRoot d q g) *
      (restartFourQ q).eval (restartFourExternalRoot d q g) =
        -restartFourC at hext
    rw [heq] at hcore
    have hC : 0 < restartFourC := by norm_num [restartFourC]
    linarith
  · intro q hq g
    change deriv
      (fun t ↦ restartFourP.eval t * (restartFourQ q).eval t)
      (restartFourExternalRoot d q g) ≠ 0
    let root : Fin 8 → ℝ := d.plusRoots q
    let nodal : ℝ[X] := Lagrange.nodal Finset.univ root
    have hplus := ((hd.2.2.2.2.2.1) q hq).2.1
    have hfactor : restartFourP * restartFourQ q + C restartFourC =
        nodal := by
      simpa [nodal, root, Lagrange.nodal, restartFourFplus] using hplus.2
    have hnodalWeight :
        Lagrange.nodalWeight Finset.univ root
          (restartFourExternalIndex g) ≠ 0 :=
      Lagrange.nodalWeight_ne_zero hplus.1.injective.injOn
        (Finset.mem_univ (restartFourExternalIndex g))
    have hnodalDerivative :
        nodal.derivative.eval
          (root (restartFourExternalIndex g)) ≠ 0 := by
      rw [Lagrange.nodalWeight_eq_eval_derivative_nodal
        (s := Finset.univ) (v := root)
        (i := restartFourExternalIndex g)
        (Finset.mem_univ (restartFourExternalIndex g))] at hnodalWeight
      intro hzero
      exact hnodalWeight (by simpa [nodal] using hzero)
    have hpqDerivative :
        (restartFourP * restartFourQ q).derivative = nodal.derivative := by
      have hderivative := congrArg Polynomial.derivative hfactor
      simpa using hderivative
    have hfun :
        (fun t ↦ restartFourP.eval t * (restartFourQ q).eval t) =
          fun t ↦ (restartFourP * restartFourQ q).eval t := by
      funext t
      simp
    rw [hfun, Polynomial.deriv, hpqDerivative]
    simpa [root, restartFourExternalRoot] using hnodalDerivative
  · intro i
    have hw := ((hd.2.2.2.2.2.1) d.qStar
      (hd.2.2.2.2.2.2.1)).2.2.2.2.2.2.2.1 i
    change 0 < scalarHopfPhaseWeightP restartFourQ
      (restartFourCoreRoot d) d.qStar (d.alpha d.qStar) i
    simpa [scalarHopfPhaseWeightP, restartFourWeightP]
      using (show 0 < restartFourWeightP d d.qStar (d.alpha d.qStar) i by
        exact (by positivity : 0 < (1 / (2 : ℝ) ^ 19)).trans hw.1)
  · intro i
    have hw := ((hd.2.2.2.2.2.1) d.qStar
      (hd.2.2.2.2.2.2.1)).2.2.2.2.2.2.2.1 i
    change 0 < scalarHopfPhaseWeightQ (fun _ ↦ restartFourP)
      (restartFourCoreRoot d) d.qStar (d.alpha d.qStar) i
    simpa [scalarHopfPhaseWeightQ, restartFourWeightQ]
      using (show 0 < restartFourWeightQ d d.qStar (d.alpha d.qStar) i by
        exact (by positivity : 0 < (1 / (2 : ℝ) ^ 19)).trans hw.2.1)
  · intro t
    have hfun : parameterizedPolynomialEval (fun _ : ℝ ↦ restartFourP) =
        restartFourParametricEvalP := by
      funext qt
      exact (restartFourParametricEvalP_eq qt.1 qt.2).symm
    rw [hfun]
    exact restartFourParametricEvalP_analyticAt d.qStar t
  · intro t
    have hfun : parameterizedPolynomialEval restartFourQ =
        restartFourParametricEvalQ := by
      funext qt
      exact (restartFourParametricEvalQ_eq qt.1 qt.2).symm
    rw [hfun]
    exact restartFourParametricEvalQ_analyticAt d.qStar t
  · intro i
    have hminusAt : AnalyticAt ℝ d.minusRoots d.qStar :=
      hd.1 d.qStar (hd.2.2.2.2.2.2.1)
    let proj : (Fin 8 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (restartFourCoreIndex i)
    change AnalyticAt ℝ (proj ∘ d.minusRoots) d.qStar
    exact (proj.analyticAt (d.minusRoots d.qStar)).comp hminusAt
  · intro i
    have hminusAt : AnalyticAt ℝ d.minusRoots d.qStar :=
      hd.1 d.qStar (hd.2.2.2.2.2.2.1)
    let proj : (Fin 8 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (restartFourRemovedIndex i)
    change AnalyticAt ℝ (proj ∘ d.minusRoots) d.qStar
    exact (proj.analyticAt (d.minusRoots d.qStar)).comp hminusAt
  · intro g
    have hplusAt : AnalyticAt ℝ d.plusRoots d.qStar :=
      hd.2.1 d.qStar (hd.2.2.2.2.2.2.1)
    let proj : (Fin 8 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (restartFourExternalIndex g)
    change AnalyticAt ℝ (proj ∘ d.plusRoots) d.qStar
    exact (proj.analyticAt (d.plusRoots d.qStar)).comp hplusAt
  · intro g
    have hampAt : AnalyticAt ℝ d.amplitude d.qStar :=
      hd.2.2.2.1 d.qStar (hd.2.2.2.2.2.2.1)
    let proj : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) g
    change AnalyticAt ℝ (proj ∘ d.amplitude) d.qStar
    exact (proj.analyticAt (d.amplitude d.qStar)).comp hampAt
  · intro g j
    have htAt : AnalyticAt ℝ
        (fun qa : ℝ × ℝ ↦ d.tangent qa.1 qa.2)
        (d.qStar, d.alpha d.qStar) :=
      hd.2.2.2.2.1 _ ⟨hd.2.2.2.2.2.2.1,
        ((hd.2.2.2.2.2.1) d.qStar
          (hd.2.2.2.2.2.2.1)).2.2.2.1⟩
    let projg : (Fin 2 → Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
      ContinuousLinearMap.proj (R := ℝ) g
    let projj : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    change AnalyticAt ℝ
      (projj ∘ projg ∘ fun qa : ℝ × ℝ ↦ d.tangent qa.1 qa.2)
        (d.qStar, d.alpha d.qStar)
    exact (projj.analyticAt _).comp ((projg.analyticAt _).comp htAt)
  · intro q hq a ha g
    have ht := ((hd.2.2.2.2.2.1) q hq).2.2.2.2.2.2.1 a ha g
    change IsScalarHopfTangentConstruction (r := 4) (by omega)
      restartFourP (restartFourQ q) restartFourC (restartFourDelta d q)
      a (restartFourExternalRoot d q g) (restartFourNormalCoeff d q a g)
      (d.tangent q a g)
    simpa using
      restartFour_isScalarHopfTangentConstruction d q a g ht.2.2.2
  · change restartFourLeadingFamilyWithQuadratic d beta qTwo = _
    exact (restartFour_currentActual_scalarHopfLeadingField d hd').symm
  · change restartFourLeadingEquilibrium d = _
    dsimp only [germ]
    rw [restartFourCurrentActualScalarHopfLeadingGerm,
      ScalarHopfLeadingGerm.withQuadratic_equilibrium,
      restartFour_scalarHopfEquilibrium]

end

end ProofProject
