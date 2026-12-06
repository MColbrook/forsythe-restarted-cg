module

public import ProofProject.OneStepParametricPhaseWeightJets
public import ProofProject.OneStepScalarFactorConfiguration
public import ProofProject.RestartFourAnalyticTangent

@[expose] public section


/-!
# Actual restart-four bounded roots under parametric elevation

This file instantiates the joint `(q, epsilon)` root continuation with the
certified restart-four scalar family. Both complete bounded sheets are
retained: the partitioned minus sheet supplies `Delta * H`, while the plus
sheet contains the two neutral external nodes. Thus the result is the
bounded-root part of degree elevation for the actual family, not a fixed-chart
substitute.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

/-- Actual joint evaluation map for the fixed restart-four `P`. -/
def restartFourParametricEvalP (qt : ℝ × ℝ) : ℝ :=
  restartFourPScalar qt.2

/-- Actual joint evaluation map for the restart-four family `Q_q`. -/
def restartFourParametricEvalQ (qt : ℝ × ℝ) : ℝ :=
  restartFourQScalar qt.1 qt.2

theorem restartFourParametricEvalP_analyticAt (q t : ℝ) :
    AnalyticAt ℝ restartFourParametricEvalP (q, t) := by
  exact restartFourPScalar_analyticAt_comp analyticAt_snd

theorem restartFourParametricEvalQ_analyticAt (q t : ℝ) :
    AnalyticAt ℝ restartFourParametricEvalQ (q, t) := by
  exact restartFourQScalar_analyticAt_comp analyticAt_fst analyticAt_snd

theorem restartFourParametricEvalP_eq (q t : ℝ) :
    restartFourParametricEvalP (q, t) = restartFourP.eval t := by
  exact restartFourPScalar_eq_eval t

theorem restartFourParametricEvalQ_eq (q t : ℝ) :
    restartFourParametricEvalQ (q, t) = (restartFourQ q).eval t := by
  exact restartFourQScalar_eq_eval q t

/-! ## Simple roots from an ordered complete factorisation -/

theorem eval_mul_eq_neg_C_of_ordered_add_factorization
    {n : ℕ} {P Q : ℝ[X]} {C0 : ℝ} {root : Fin n → ℝ}
    (hfactor : P * Q + C C0 =
      ∏ i : Fin n, (X - C (root i))) (i : Fin n) :
    P.eval (root i) * Q.eval (root i) = -C0 := by
  have h := congrArg (fun p : ℝ[X] ↦ p.eval (root i)) hfactor
  have hzero :
      (∏ j : Fin n, (X - C (root j))).eval (root i) = 0 := by
    rw [eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  rw [hzero] at h
  have h' : P.eval (root i) * Q.eval (root i) + C0 = 0 := by
    simpa only [eval_add, eval_mul, eval_C] using h
  exact eq_neg_of_add_eq_zero_left h'

theorem deriv_eval_mul_ne_zero_of_ordered_add_factorization
    {n : ℕ} {P Q : ℝ[X]} {C0 : ℝ} {root : Fin n → ℝ}
    (hrootInjective : Function.Injective root)
    (hfactor : P * Q + C C0 =
      ∏ i : Fin n, (X - C (root i))) (i : Fin n) :
    deriv (fun t ↦ P.eval t * Q.eval t) (root i) ≠ 0 := by
  let nodal := Lagrange.nodal Finset.univ root
  have hfactor' : P * Q + C C0 = nodal := by
    simpa [nodal, Lagrange.nodal] using hfactor
  have hnodalWeight :
      Lagrange.nodalWeight Finset.univ root i ≠ 0 :=
    Lagrange.nodalWeight_ne_zero hrootInjective.injOn
      (Finset.mem_univ i)
  have hnodalDerivative :
      nodal.derivative.eval (root i) ≠ 0 := by
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal
      (s := Finset.univ) (v := root) (i := i) (Finset.mem_univ i)]
      at hnodalWeight
    intro hzero
    exact hnodalWeight (by simpa [nodal] using hzero)
  have hderivative := congrArg Polynomial.derivative hfactor'
  have hpqDerivative : (P * Q).derivative = nodal.derivative := by
    simpa using hderivative
  have hfun : (fun t ↦ P.eval t * Q.eval t) =
      fun t ↦ (P * Q).eval t := by
    funext t
    simp
  rw [hfun, Polynomial.deriv, hpqDerivative]
  exact hnodalDerivative

/-! ## restart-four sheet branches -/

/-- All eight old minus-sheet roots, in the `Delta`-then-`H` partition,
continued jointly in `(q, epsilon)`. -/
def restartFourParametricMinusElevationRootFamily
    (d : RestartFourAlgebraicData) (q : ℝ)
    (hminus : IsOrderedEightRootFactorization
      (restartFourFminus q) (d.minusRoots q)) :
    ℝ × ℝ → Fin 8 → ℝ :=
  let data := restartFourScalarEqualityFactorConfigurationAt d q hminus
  oneStepParametricElevationOldRootFamily
    restartFourParametricEvalP restartFourParametricEvalQ restartFourC 1 q
    data.root
    (fun i ↦ restartFourParametricEvalP_analyticAt q (data.root i))
    (fun i ↦ restartFourParametricEvalQ_analyticAt q (data.root i))
    (fun i ↦ by
      have hs := data.root_simple i
      change deriv
        (fun t ↦ restartFourP.eval t * (restartFourQ q).eval t)
        (data.root i) ≠ 0 at hs
      simpa only [restartFourParametricEvalP_eq,
        restartFourParametricEvalQ_eq] using hs)

/-- All eight old plus-sheet roots; the selected two external nodes are
obtained by composing with `restartFourExternalIndex`. -/
def restartFourParametricPlusElevationRootFamily
    (d : RestartFourAlgebraicData) (q : ℝ)
    (hplus : IsOrderedEightRootFactorization
      (restartFourFplus q) (d.plusRoots q)) :
    ℝ × ℝ → Fin 8 → ℝ :=
  oneStepParametricElevationOldRootFamily
    restartFourParametricEvalP restartFourParametricEvalQ restartFourC (-1) q
    (d.plusRoots q)
    (fun i ↦ restartFourParametricEvalP_analyticAt q (d.plusRoots q i))
    (fun i ↦ restartFourParametricEvalQ_analyticAt q (d.plusRoots q i))
    (fun i ↦ by
      simpa only [restartFourParametricEvalP_eq,
        restartFourParametricEvalQ_eq] using
        deriv_eval_mul_ne_zero_of_ordered_add_factorization
          hplus.1.injective (by simpa [restartFourFplus] using hplus.2) i)

theorem restartFourParametricMinusElevationRootFamily_analyticAt
    (d : RestartFourAlgebraicData) (q : ℝ)
    (hminus : IsOrderedEightRootFactorization
      (restartFourFminus q) (d.minusRoots q)) :
    AnalyticAt ℝ
      (restartFourParametricMinusElevationRootFamily d q hminus) (q, 0) := by
  let data := restartFourScalarEqualityFactorConfigurationAt d q hminus
  have hsimple : ∀ i,
      deriv (fun t ↦ restartFourParametricEvalP (q, t) *
        restartFourParametricEvalQ (q, t)) (data.root i) ≠ 0 := by
    intro i
    have hs := data.root_simple i
    change deriv
      (fun t ↦ restartFourP.eval t * (restartFourQ q).eval t)
      (data.root i) ≠ 0 at hs
    simpa only [restartFourParametricEvalP_eq,
      restartFourParametricEvalQ_eq] using hs
  exact oneStepParametricElevationOldRootFamily_analyticAt
    restartFourParametricEvalP restartFourParametricEvalQ restartFourC 1 q
    data.root
    (fun i ↦ restartFourParametricEvalP_analyticAt q (data.root i))
    (fun i ↦ restartFourParametricEvalQ_analyticAt q (data.root i))
    hsimple

theorem restartFourParametricPlusElevationRootFamily_analyticAt
    (d : RestartFourAlgebraicData) (q : ℝ)
    (hplus : IsOrderedEightRootFactorization
      (restartFourFplus q) (d.plusRoots q)) :
    AnalyticAt ℝ
      (restartFourParametricPlusElevationRootFamily d q hplus) (q, 0) := by
  apply oneStepParametricElevationOldRootFamily_analyticAt

theorem restartFourParametricMinusElevationRootFamily_base
    (d : RestartFourAlgebraicData) (q : ℝ)
    (hminus : IsOrderedEightRootFactorization
      (restartFourFminus q) (d.minusRoots q)) :
    restartFourParametricMinusElevationRootFamily d q hminus (q, 0) =
      restartFourPartitionedMinusRoot d q := by
  let data := restartFourScalarEqualityFactorConfigurationAt d q hminus
  have hsimple : ∀ i,
      deriv (fun t ↦ restartFourParametricEvalP (q, t) *
        restartFourParametricEvalQ (q, t)) (data.root i) ≠ 0 := by
    intro i
    have hs := data.root_simple i
    change deriv
      (fun t ↦ restartFourP.eval t * (restartFourQ q).eval t)
      (data.root i) ≠ 0 at hs
    simpa only [restartFourParametricEvalP_eq,
      restartFourParametricEvalQ_eq] using hs
  change oneStepParametricElevationOldRootFamily
      restartFourParametricEvalP restartFourParametricEvalQ restartFourC 1 q
      data.root _ _ hsimple (q, 0) = _
  rw [oneStepParametricElevationOldRootFamily_base]
  rfl

theorem restartFourParametricPlusElevationRootFamily_base
    (d : RestartFourAlgebraicData) (q : ℝ)
    (hplus : IsOrderedEightRootFactorization
      (restartFourFplus q) (d.plusRoots q)) :
    restartFourParametricPlusElevationRootFamily d q hplus (q, 0) =
      d.plusRoots q := by
  apply oneStepParametricElevationOldRootFamily_base

theorem restartFourParametricMinusElevationRootFamily_eventually_eq_zero
    (d : RestartFourAlgebraicData) (q : ℝ)
    (hminus : IsOrderedEightRootFactorization
      (restartFourFminus q) (d.minusRoots q)) :
    ∀ᶠ qe in nhds (q, 0), ∀ i,
      oneStepParametricElevationSheetResidual
        restartFourParametricEvalP restartFourParametricEvalQ
        restartFourC 1
        (qe, restartFourParametricMinusElevationRootFamily d q hminus qe i) =
      0 := by
  let data := restartFourScalarEqualityFactorConfigurationAt d q hminus
  have hsimple : ∀ i,
      deriv (fun t ↦ restartFourParametricEvalP (q, t) *
        restartFourParametricEvalQ (q, t)) (data.root i) ≠ 0 := by
    intro i
    have hs := data.root_simple i
    change deriv
      (fun t ↦ restartFourP.eval t * (restartFourQ q).eval t)
      (data.root i) ≠ 0 at hs
    simpa only [restartFourParametricEvalP_eq,
      restartFourParametricEvalQ_eq] using hs
  have hroot : ∀ i,
      restartFourParametricEvalP (q, data.root i) *
        restartFourParametricEvalQ (q, data.root i) =
          (1 : ℝ) * restartFourC := by
    intro i
    rw [restartFourParametricEvalP_eq, restartFourParametricEvalQ_eq,
      one_mul]
    exact data.root_eq i
  simpa [restartFourParametricMinusElevationRootFamily, data] using
    (oneStepParametricElevationOldRootFamily_eventually_eq_zero
      (evalP := restartFourParametricEvalP)
      (evalQ := restartFourParametricEvalQ)
      (C0 := restartFourC) (sheet := (1 : ℝ)) (q := q)
      (root := data.root)
      (fun i ↦ restartFourParametricEvalP_analyticAt q (data.root i))
      (fun i ↦ restartFourParametricEvalQ_analyticAt q (data.root i))
      hroot hsimple)

theorem restartFourParametricPlusElevationRootFamily_eventually_eq_zero
    (d : RestartFourAlgebraicData) (q : ℝ)
    (hplus : IsOrderedEightRootFactorization
      (restartFourFplus q) (d.plusRoots q)) :
    ∀ᶠ qe in nhds (q, 0), ∀ i,
      oneStepParametricElevationSheetResidual
        restartFourParametricEvalP restartFourParametricEvalQ
        restartFourC (-1)
        (qe, restartFourParametricPlusElevationRootFamily d q hplus qe i) =
      0 := by
  have hfactor : restartFourP * restartFourQ q + C restartFourC =
      ∏ i : Fin 8, (X - C (d.plusRoots q i)) := by
    simpa [restartFourFplus] using hplus.2
  have hroot : ∀ i,
      restartFourParametricEvalP (q, d.plusRoots q i) *
        restartFourParametricEvalQ (q, d.plusRoots q i) =
          (-1 : ℝ) * restartFourC := by
    intro i
    rw [restartFourParametricEvalP_eq, restartFourParametricEvalQ_eq,
      neg_one_mul]
    exact eval_mul_eq_neg_C_of_ordered_add_factorization hfactor i
  have hsimple : ∀ i,
      deriv (fun t ↦ restartFourParametricEvalP (q, t) *
        restartFourParametricEvalQ (q, t)) (d.plusRoots q i) ≠ 0 := by
    intro i
    simpa only [restartFourParametricEvalP_eq,
      restartFourParametricEvalQ_eq] using
      deriv_eval_mul_ne_zero_of_ordered_add_factorization
        hplus.1.injective hfactor i
  simpa [restartFourParametricPlusElevationRootFamily] using
    (oneStepParametricElevationOldRootFamily_eventually_eq_zero
      (evalP := restartFourParametricEvalP)
      (evalQ := restartFourParametricEvalQ)
      (C0 := restartFourC) (sheet := (-1 : ℝ)) (q := q)
      (root := d.plusRoots q)
      (fun i ↦ restartFourParametricEvalP_analyticAt q (d.plusRoots q i))
      (fun i ↦ restartFourParametricEvalQ_analyticAt q (d.plusRoots q i))
      hroot hsimple)

private theorem restartFourParametric_eventually_parameter_mem
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ q in nhds d.qStar, q ∈ restartFourQInterval := by
  rcases hd with ⟨_hminusAnalytic, _hplusAnalytic, _halphaAnalytic,
    _hamplitudeAnalytic, _htangentAnalytic, _hall, _hqStar,
    hleftMargin, hrightMargin, _hunique, _htrace, _hconstant,
    _homegaLower, _homegaUpper, _hcrossing, _hvisible⟩
  have hleft :
      (-1851888497035 / 1000000000000 : ℝ) < d.qStar := by
    have hpow : 0 < 1 / (2 : ℝ) ^ 41 := by positivity
    linarith
  have hright :
      d.qStar < (-1851888497033 / 1000000000000 : ℝ) := by
    have hpow : 0 < 1 / (2 : ℝ) ^ 41 := by positivity
    linarith
  filter_upwards [Ioo_mem_nhds hleft hright] with q hq
  exact ⟨hq.1.le, hq.2.le⟩

/-- On the zero-elevation slice, the continued minus sheet is the
original certified analytic minus sheet, with the fixed `Delta`-then-`H`
labelling. This germ identity is the bridge needed for first derivatives in
the old parameter `q`. -/
theorem restartFourParametricMinusElevationRootFamily_zeroSlice_eventuallyEq
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (hminus : IsOrderedEightRootFactorization
      (restartFourFminus d.qStar) (d.minusRoots d.qStar)) :
    (fun q' ↦ restartFourParametricMinusElevationRootFamily
        d d.qStar hminus (q', 0)) =ᶠ[nhds d.qStar]
      restartFourPartitionedMinusRoot d := by
  have hq : d.qStar ∈ restartFourQInterval :=
    hd.2.2.2.2.2.2.1
  have hminusAt : AnalyticAt ℝ d.minusRoots d.qStar :=
    hd.1 d.qStar hq
  have hmem := restartFourParametric_eventually_parameter_mem hd
  have hall : ∀ᶠ q' in nhds d.qStar, ∀ i : Fin 8,
      restartFourParametricMinusElevationRootFamily
          d d.qStar hminus (q', 0) i =
        restartFourPartitionedMinusRoot d q' i := by
    rw [Filter.eventually_all]
    intro i
    let oldRoot : ℝ → ℝ :=
      fun q' ↦ restartFourPartitionedMinusRoot d q' i
    let data := restartFourScalarEqualityFactorConfigurationAt
      d d.qStar hminus
    have holdRoot : AnalyticAt ℝ oldRoot d.qStar := by
      let proj : (Fin 8 → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ)
          (restartFourPartitionIndex i)
      change AnalyticAt ℝ (proj ∘ d.minusRoots) d.qStar
      exact (proj.analyticAt (d.minusRoots d.qStar)).comp hminusAt
    have hroot : restartFourParametricEvalP
          (d.qStar, oldRoot d.qStar) *
        restartFourParametricEvalQ (d.qStar, oldRoot d.qStar) =
          (1 : ℝ) * restartFourC := by
      rw [one_mul, restartFourParametricEvalP_eq,
        restartFourParametricEvalQ_eq]
      simpa [oldRoot, data,
        restartFourScalarEqualityFactorConfigurationAt] using
        data.root_eq i
    have hsimple : deriv
        (fun t ↦ restartFourParametricEvalP (d.qStar, t) *
          restartFourParametricEvalQ (d.qStar, t))
        (oldRoot d.qStar) ≠ 0 := by
      simpa only [restartFourParametricEvalP_eq,
        restartFourParametricEvalQ_eq, oldRoot, data,
        restartFourScalarEqualityFactorConfigurationAt] using
        data.root_simple i
    have holdEquation : ∀ᶠ q' in nhds d.qStar,
        restartFourParametricEvalP (q', oldRoot q') *
          restartFourParametricEvalQ (q', oldRoot q') =
            (1 : ℝ) * restartFourC := by
      filter_upwards [hmem] with q' hq'
      let data' := restartFourScalarEqualityFactorConfigurationAt
        d q' (hd.2.2.2.2.2.1 q' hq').1
      rw [one_mul, restartFourParametricEvalP_eq,
        restartFourParametricEvalQ_eq]
      simpa [oldRoot, data',
        restartFourScalarEqualityFactorConfigurationAt] using
        data'.root_eq i
    have hbranch :=
      oneStepParametricElevationRootBranch_zeroSlice_eventuallyEq
        (evalP := restartFourParametricEvalP)
        (evalQ := restartFourParametricEvalQ)
        (C0 := restartFourC) (sheet := (1 : ℝ))
        (q := d.qStar) (x := oldRoot d.qStar)
        (restartFourParametricEvalP_analyticAt
          d.qStar (oldRoot d.qStar))
        (restartFourParametricEvalQ_analyticAt
          d.qStar (oldRoot d.qStar))
        hroot hsimple oldRoot holdRoot.continuousAt holdEquation
    filter_upwards [hbranch] with q' hq'
    unfold restartFourParametricMinusElevationRootFamily
      oneStepParametricElevationOldRootFamily
    convert hq' using 1 <;>
      simp [data, oldRoot,
        restartFourScalarEqualityFactorConfigurationAt]
  filter_upwards [hall] with q' hq'
  funext i
  exact hq' i

/-- The analogous epsilon-zero germ identity for the complete plus sheet. -/
theorem restartFourParametricPlusElevationRootFamily_zeroSlice_eventuallyEq
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (hplus : IsOrderedEightRootFactorization
      (restartFourFplus d.qStar) (d.plusRoots d.qStar)) :
    (fun q' ↦ restartFourParametricPlusElevationRootFamily
        d d.qStar hplus (q', 0)) =ᶠ[nhds d.qStar]
      d.plusRoots := by
  have hq : d.qStar ∈ restartFourQInterval :=
    hd.2.2.2.2.2.2.1
  have hplusAt : AnalyticAt ℝ d.plusRoots d.qStar :=
    hd.2.1 d.qStar hq
  have hmem := restartFourParametric_eventually_parameter_mem hd
  have hall : ∀ᶠ q' in nhds d.qStar, ∀ i : Fin 8,
      restartFourParametricPlusElevationRootFamily
          d d.qStar hplus (q', 0) i = d.plusRoots q' i := by
    rw [Filter.eventually_all]
    intro i
    let oldRoot : ℝ → ℝ := fun q' ↦ d.plusRoots q' i
    have holdRoot : AnalyticAt ℝ oldRoot d.qStar := by
      let proj : (Fin 8 → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) i
      change AnalyticAt ℝ (proj ∘ d.plusRoots) d.qStar
      exact (proj.analyticAt (d.plusRoots d.qStar)).comp hplusAt
    have hfactor : restartFourP * restartFourQ d.qStar + C restartFourC =
        ∏ j : Fin 8, (X - C (d.plusRoots d.qStar j)) := by
      simpa [restartFourFplus] using hplus.2
    have hroot : restartFourParametricEvalP
          (d.qStar, oldRoot d.qStar) *
        restartFourParametricEvalQ (d.qStar, oldRoot d.qStar) =
          (-1 : ℝ) * restartFourC := by
      rw [neg_one_mul, restartFourParametricEvalP_eq,
        restartFourParametricEvalQ_eq]
      exact eval_mul_eq_neg_C_of_ordered_add_factorization hfactor i
    have hsimple : deriv
        (fun t ↦ restartFourParametricEvalP (d.qStar, t) *
          restartFourParametricEvalQ (d.qStar, t))
        (oldRoot d.qStar) ≠ 0 := by
      simpa only [restartFourParametricEvalP_eq,
        restartFourParametricEvalQ_eq, oldRoot] using
        deriv_eval_mul_ne_zero_of_ordered_add_factorization
          hplus.1.injective hfactor i
    have holdEquation : ∀ᶠ q' in nhds d.qStar,
        restartFourParametricEvalP (q', oldRoot q') *
          restartFourParametricEvalQ (q', oldRoot q') =
            (-1 : ℝ) * restartFourC := by
      filter_upwards [hmem] with q' hq'
      have hplus' := (hd.2.2.2.2.2.1 q' hq').2.1
      have hfactor' : restartFourP * restartFourQ q' + C restartFourC =
          ∏ j : Fin 8, (X - C (d.plusRoots q' j)) := by
        simpa [restartFourFplus] using hplus'.2
      rw [neg_one_mul, restartFourParametricEvalP_eq,
        restartFourParametricEvalQ_eq]
      exact eval_mul_eq_neg_C_of_ordered_add_factorization hfactor' i
    have hbranch :=
      oneStepParametricElevationRootBranch_zeroSlice_eventuallyEq
        (evalP := restartFourParametricEvalP)
        (evalQ := restartFourParametricEvalQ)
        (C0 := restartFourC) (sheet := (-1 : ℝ))
        (q := d.qStar) (x := oldRoot d.qStar)
        (restartFourParametricEvalP_analyticAt
          d.qStar (oldRoot d.qStar))
        (restartFourParametricEvalQ_analyticAt
          d.qStar (oldRoot d.qStar))
        hroot hsimple oldRoot holdRoot.continuousAt holdEquation
    filter_upwards [hbranch] with q' hq'
    unfold restartFourParametricPlusElevationRootFamily
      oneStepParametricElevationOldRootFamily
    convert hq' using 1 <;> simp [oldRoot]
  filter_upwards [hall] with q' hq'
  funext i
  exact hq' i

theorem restartFourParametricMinusElevationRootFamily_eventually_injective
    (d : RestartFourAlgebraicData) (q : ℝ)
    (hminus : IsOrderedEightRootFactorization
      (restartFourFminus q) (d.minusRoots q)) :
    ∀ᶠ qe in nhds (q, 0),
      Function.Injective
        (restartFourParametricMinusElevationRootFamily d q hminus qe) := by
  let data := restartFourScalarEqualityFactorConfigurationAt d q hminus
  have hsimple : ∀ i,
      deriv (fun t ↦ restartFourParametricEvalP (q, t) *
        restartFourParametricEvalQ (q, t)) (data.root i) ≠ 0 := by
    intro i
    have hs := data.root_simple i
    change deriv
      (fun t ↦ restartFourP.eval t * (restartFourQ q).eval t)
      (data.root i) ≠ 0 at hs
    simpa only [restartFourParametricEvalP_eq,
      restartFourParametricEvalQ_eq] using hs
  simpa [restartFourParametricMinusElevationRootFamily, data] using
    (oneStepParametricElevationOldRootFamily_eventually_injective
      (evalP := restartFourParametricEvalP)
      (evalQ := restartFourParametricEvalQ)
      (C0 := restartFourC) (sheet := (1 : ℝ)) (q := q)
      (root := data.root)
      (fun i ↦ restartFourParametricEvalP_analyticAt q (data.root i))
      (fun i ↦ restartFourParametricEvalQ_analyticAt q (data.root i))
      hsimple data.root_injective)

theorem restartFourParametricPlusElevationRootFamily_eventually_injective
    (d : RestartFourAlgebraicData) (q : ℝ)
    (hplus : IsOrderedEightRootFactorization
      (restartFourFplus q) (d.plusRoots q)) :
    ∀ᶠ qe in nhds (q, 0),
      Function.Injective
        (restartFourParametricPlusElevationRootFamily d q hplus qe) := by
  have hfactor : restartFourP * restartFourQ q + C restartFourC =
      ∏ i : Fin 8, (X - C (d.plusRoots q i)) := by
    simpa [restartFourFplus] using hplus.2
  have hsimple : ∀ i,
      deriv (fun t ↦ restartFourParametricEvalP (q, t) *
        restartFourParametricEvalQ (q, t)) (d.plusRoots q i) ≠ 0 := by
    intro i
    simpa only [restartFourParametricEvalP_eq,
      restartFourParametricEvalQ_eq] using
      deriv_eval_mul_ne_zero_of_ordered_add_factorization
        hplus.1.injective hfactor i
  simpa [restartFourParametricPlusElevationRootFamily] using
    (oneStepParametricElevationOldRootFamily_eventually_injective
      (evalP := restartFourParametricEvalP)
      (evalQ := restartFourParametricEvalQ)
      (C0 := restartFourC) (sheet := (-1 : ℝ)) (q := q)
      (root := d.plusRoots q)
      (fun i ↦ restartFourParametricEvalP_analyticAt q (d.plusRoots q i))
      (fun i ↦ restartFourParametricEvalQ_analyticAt q (d.plusRoots q i))
      hsimple hplus.1.injective)

/-! ## The six continued core roots and actual bounded phase weights -/

/-- Restriction of the partitioned minus sheet to its six `Delta` labels. -/
def restartFourParametricCoreElevationRootFamily
    (d : RestartFourAlgebraicData) (q : ℝ)
    (hminus : IsOrderedEightRootFactorization
      (restartFourFminus q) (d.minusRoots q))
    (qe : ℝ × ℝ) (i : Fin 6) : ℝ :=
  restartFourParametricMinusElevationRootFamily d q hminus qe
    (Fin.castAdd 2 i)

theorem restartFourParametricCoreElevationRootFamily_analyticAt
    (d : RestartFourAlgebraicData) (q : ℝ)
    (hminus : IsOrderedEightRootFactorization
      (restartFourFminus q) (d.minusRoots q)) :
    AnalyticAt ℝ
      (restartFourParametricCoreElevationRootFamily d q hminus) (q, 0) := by
  apply AnalyticAt.pi
  intro i
  have hproj : AnalyticAt ℝ (fun v : Fin 8 → ℝ ↦ v (Fin.castAdd 2 i))
      (restartFourParametricMinusElevationRootFamily d q hminus (q, 0)) :=
    ((ContinuousLinearMap.proj (R := ℝ) (Fin.castAdd 2 i)) :
      (Fin 8 → ℝ) →L[ℝ] ℝ).analyticAt _
  change AnalyticAt ℝ
    ((fun v : Fin 8 → ℝ ↦ v (Fin.castAdd 2 i)) ∘
      restartFourParametricMinusElevationRootFamily d q hminus) (q, 0)
  exact hproj.comp
    (restartFourParametricMinusElevationRootFamily_analyticAt d q hminus)

theorem restartFourParametricCoreElevationRootFamily_base
    (d : RestartFourAlgebraicData) (q : ℝ)
    (hminus : IsOrderedEightRootFactorization
      (restartFourFminus q) (d.minusRoots q)) :
    restartFourParametricCoreElevationRootFamily d q hminus (q, 0) =
      (restartFourScalarEqualityFactorConfigurationAt d q hminus).coreRoot
        (by omega) := by
  funext i
  rw [show restartFourParametricCoreElevationRootFamily d q hminus (q, 0) i =
      restartFourParametricMinusElevationRootFamily d q hminus
        (q, 0) (Fin.castAdd 2 i) by rfl,
    restartFourParametricMinusElevationRootFamily_base]
  rfl

theorem restartFourParametricCoreElevationRootFamily_base_actual
    (d : RestartFourAlgebraicData) (q : ℝ)
    (hminus : IsOrderedEightRootFactorization
      (restartFourFminus q) (d.minusRoots q)) :
    restartFourParametricCoreElevationRootFamily d q hminus (q, 0) =
      restartFourCoreRoot d q := by
  rw [restartFourParametricCoreElevationRootFamily_base]
  funext i
  exact restartFourScalarEqualityFactorConfigurationAt_coreRoot
    d q hminus i

/-- Bounded `P`-phase weights after the distant-factor cancellation. -/
def restartFourParametricContinuedPhaseWeightP
    (d : RestartFourAlgebraicData) (q : ℝ)
    (hminus : IsOrderedEightRootFactorization
      (restartFourFminus q) (d.minusRoots q)) (i : Fin 6) :
    (ℝ × ℝ) × ℝ → ℝ :=
  oneStepParametricContinuedPhaseWeight restartFourParametricEvalQ
    (restartFourParametricCoreElevationRootFamily d q hminus) i

/-- Bounded `Q`-phase weights after the distant-factor cancellation. -/
def restartFourParametricContinuedPhaseWeightQ
    (d : RestartFourAlgebraicData) (q : ℝ)
    (hminus : IsOrderedEightRootFactorization
      (restartFourFminus q) (d.minusRoots q)) (i : Fin 6) :
    (ℝ × ℝ) × ℝ → ℝ :=
  oneStepParametricContinuedPhaseWeight restartFourParametricEvalP
    (restartFourParametricCoreElevationRootFamily d q hminus) i

theorem restartFourParametricContinuedPhaseWeightP_analyticAt
    (d : RestartFourAlgebraicData) (q a : ℝ)
    (hminus : IsOrderedEightRootFactorization
      (restartFourFminus q) (d.minusRoots q)) (i : Fin 6) :
    AnalyticAt ℝ
      (restartFourParametricContinuedPhaseWeightP d q hminus i)
      ((q, a), 0) := by
  let data := restartFourScalarEqualityFactorConfigurationAt d q hminus
  exact oneStepParametricContinuedPhaseWeight_analyticAt
    (root := data.coreRoot (by omega)) (a := a) i
    (restartFourParametricCoreElevationRootFamily_analyticAt d q hminus)
    (restartFourParametricCoreElevationRootFamily_base d q hminus)
    (data.coreRoot_injective (by omega))
    (restartFourParametricEvalQ_analyticAt q (data.coreRoot (by omega) i))

theorem restartFourParametricContinuedPhaseWeightQ_analyticAt
    (d : RestartFourAlgebraicData) (q a : ℝ)
    (hminus : IsOrderedEightRootFactorization
      (restartFourFminus q) (d.minusRoots q)) (i : Fin 6) :
    AnalyticAt ℝ
      (restartFourParametricContinuedPhaseWeightQ d q hminus i)
      ((q, a), 0) := by
  let data := restartFourScalarEqualityFactorConfigurationAt d q hminus
  exact oneStepParametricContinuedPhaseWeight_analyticAt
    (root := data.coreRoot (by omega)) (a := a) i
    (restartFourParametricCoreElevationRootFamily_analyticAt d q hminus)
    (restartFourParametricCoreElevationRootFamily_base d q hminus)
    (data.coreRoot_injective (by omega))
    (restartFourParametricEvalP_analyticAt q (data.coreRoot (by omega) i))

theorem restartFourParametricContinuedPhaseWeightP_base
    (d : RestartFourAlgebraicData) (q a : ℝ)
    (hminus : IsOrderedEightRootFactorization
      (restartFourFminus q) (d.minusRoots q)) (i : Fin 6) :
    restartFourParametricContinuedPhaseWeightP d q hminus i ((q, a), 0) =
      restartFourWeightP d q a i := by
  let data := restartFourScalarEqualityFactorConfigurationAt d q hminus
  rw [show restartFourParametricContinuedPhaseWeightP d q hminus i
      ((q, a), 0) =
      (data.coreRoot (by omega) i - a) *
        restartFourParametricEvalQ (q, data.coreRoot (by omega) i) *
        Lagrange.nodalWeight Finset.univ (data.coreRoot (by omega)) i by
    exact oneStepParametricContinuedPhaseWeight_base
      restartFourParametricEvalQ
      (restartFourParametricCoreElevationRootFamily d q hminus)
      (data.coreRoot (by omega)) q a
      (restartFourParametricCoreElevationRootFamily_base d q hminus) i]
  rw [restartFourParametricEvalQ_eq]
  calc
    (data.coreRoot (by omega) i - a) *
          (restartFourQ q).eval (data.coreRoot (by omega) i) *
          Lagrange.nodalWeight Finset.univ (data.coreRoot (by omega)) i =
        data.phaseWeightP (by omega) a i :=
      by
        rw [ScalarEqualityFactorConfiguration.phaseWeightP, div_eq_mul_inv,
          data.delta_eq_nodal (by omega),
          Lagrange.nodalWeight_eq_eval_derivative_nodal
            (Finset.mem_univ i)]
        rw [show data.Q = restartFourQ q by rfl]
    _ = restartFourWeightP d q a i :=
      restartFourScalarEqualityFactorConfigurationAt_phaseWeightP
        d q a hminus i

theorem restartFourParametricContinuedPhaseWeightQ_base
    (d : RestartFourAlgebraicData) (q a : ℝ)
    (hminus : IsOrderedEightRootFactorization
      (restartFourFminus q) (d.minusRoots q)) (i : Fin 6) :
    restartFourParametricContinuedPhaseWeightQ d q hminus i ((q, a), 0) =
      restartFourWeightQ d q a i := by
  let data := restartFourScalarEqualityFactorConfigurationAt d q hminus
  rw [show restartFourParametricContinuedPhaseWeightQ d q hminus i
      ((q, a), 0) =
      (data.coreRoot (by omega) i - a) *
        restartFourParametricEvalP (q, data.coreRoot (by omega) i) *
        Lagrange.nodalWeight Finset.univ (data.coreRoot (by omega)) i by
    exact oneStepParametricContinuedPhaseWeight_base
      restartFourParametricEvalP
      (restartFourParametricCoreElevationRootFamily d q hminus)
      (data.coreRoot (by omega)) q a
      (restartFourParametricCoreElevationRootFamily_base d q hminus) i]
  rw [restartFourParametricEvalP_eq]
  calc
    (data.coreRoot (by omega) i - a) *
          restartFourP.eval (data.coreRoot (by omega) i) *
          Lagrange.nodalWeight Finset.univ (data.coreRoot (by omega)) i =
        data.phaseWeightQ (by omega) a i :=
      by
        rw [ScalarEqualityFactorConfiguration.phaseWeightQ, div_eq_mul_inv,
          data.delta_eq_nodal (by omega),
          Lagrange.nodalWeight_eq_eval_derivative_nodal
            (Finset.mem_univ i)]
        rw [show data.P = restartFourP by rfl]
    _ = restartFourWeightQ d q a i :=
      restartFourScalarEqualityFactorConfigurationAt_phaseWeightQ
        d q a hminus i

theorem restartFourParametricContinuedPhaseWeightP_iteratedFDeriv_tendsto
    (d : RestartFourAlgebraicData) (q a : ℝ)
    (hminus : IsOrderedEightRootFactorization
      (restartFourFminus q) (d.minusRoots q)) (i : Fin 6) (k : ℕ) :
    Tendsto
      (fun epsilon ↦ iteratedFDeriv ℝ k
        (restartFourParametricContinuedPhaseWeightP d q hminus i)
        ((q, a), epsilon))
      (nhds 0)
      (nhds (iteratedFDeriv ℝ k
        (restartFourParametricContinuedPhaseWeightP d q hminus i)
        ((q, a), 0))) := by
  exact (restartFourParametricContinuedPhaseWeightP_analyticAt
    d q a hminus i).contDiffAt.continuousAt_iteratedFDeriv le_top |>.tendsto.comp
      (continuousAt_const.prodMk continuousAt_id).tendsto

theorem restartFourParametricContinuedPhaseWeightQ_iteratedFDeriv_tendsto
    (d : RestartFourAlgebraicData) (q a : ℝ)
    (hminus : IsOrderedEightRootFactorization
      (restartFourFminus q) (d.minusRoots q)) (i : Fin 6) (k : ℕ) :
    Tendsto
      (fun epsilon ↦ iteratedFDeriv ℝ k
        (restartFourParametricContinuedPhaseWeightQ d q hminus i)
        ((q, a), epsilon))
      (nhds 0)
      (nhds (iteratedFDeriv ℝ k
        (restartFourParametricContinuedPhaseWeightQ d q hminus i)
        ((q, a), 0))) := by
  exact (restartFourParametricContinuedPhaseWeightQ_analyticAt
    d q a hminus i).contDiffAt.continuousAt_iteratedFDeriv le_top |>.tendsto.comp
      (continuousAt_const.prodMk continuousAt_id).tendsto

/-- The two actual neutral external roots continued from the selected
plus-sheet labels. -/
def restartFourParametricExternalElevationRootFamily
    (d : RestartFourAlgebraicData) (q : ℝ)
    (hplus : IsOrderedEightRootFactorization
      (restartFourFplus q) (d.plusRoots q))
    (qe : ℝ × ℝ) (g : Fin 2) : ℝ :=
  restartFourParametricPlusElevationRootFamily d q hplus qe
    (restartFourExternalIndex g)

theorem restartFourParametricExternalElevationRootFamily_analyticAt
    (d : RestartFourAlgebraicData) (q : ℝ)
    (hplus : IsOrderedEightRootFactorization
      (restartFourFplus q) (d.plusRoots q)) :
    AnalyticAt ℝ
      (restartFourParametricExternalElevationRootFamily d q hplus) (q, 0) := by
  apply AnalyticAt.pi
  intro g
  have hproj : AnalyticAt ℝ
      (fun v : Fin 8 → ℝ ↦ v (restartFourExternalIndex g))
      (restartFourParametricPlusElevationRootFamily d q hplus (q, 0)) :=
    ((ContinuousLinearMap.proj (R := ℝ)
      (restartFourExternalIndex g)) :
        (Fin 8 → ℝ) →L[ℝ] ℝ).analyticAt _
  change AnalyticAt ℝ
    ((fun v : Fin 8 → ℝ ↦ v (restartFourExternalIndex g)) ∘
      restartFourParametricPlusElevationRootFamily d q hplus) (q, 0)
  exact hproj.comp
    (restartFourParametricPlusElevationRootFamily_analyticAt d q hplus)

@[simp]
theorem restartFourParametricExternalElevationRootFamily_base
    (d : RestartFourAlgebraicData) (q : ℝ)
    (hplus : IsOrderedEightRootFactorization
      (restartFourFplus q) (d.plusRoots q)) :
    restartFourParametricExternalElevationRootFamily d q hplus (q, 0) =
      restartFourExternalRoot d q := by
  funext g
  simp [restartFourParametricExternalElevationRootFamily,
    restartFourParametricPlusElevationRootFamily_base,
    restartFourExternalRoot]

/-- The six bounded core nodes agree with the original `Delta` roots as a
germ on the zero-elevation slice. -/
theorem restartFourParametricCoreElevationRootFamily_zeroSlice_eventuallyEq
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (hminus : IsOrderedEightRootFactorization
      (restartFourFminus d.qStar) (d.minusRoots d.qStar)) :
    (fun q' ↦ restartFourParametricCoreElevationRootFamily
        d d.qStar hminus (q', 0)) =ᶠ[nhds d.qStar]
      restartFourCoreRoot d := by
  have hsheet :=
    restartFourParametricMinusElevationRootFamily_zeroSlice_eventuallyEq
      d hd hminus
  filter_upwards [hsheet] with q' hq'
  funext i
  change restartFourParametricMinusElevationRootFamily
      d d.qStar hminus (q', 0) (Fin.castAdd 2 i) =
    d.minusRoots q' (restartFourCoreIndex i)
  rw [congrFun hq' (Fin.castAdd 2 i)]
  simp only [restartFourPartitionedMinusRoot, Function.comp_apply]
  fin_cases i <;> rfl

/-- The two selected neutral plus-sheet nodes agree with the original
external-root germs. -/
theorem restartFourParametricExternalElevationRootFamily_zeroSlice_eventuallyEq
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (hplus : IsOrderedEightRootFactorization
      (restartFourFplus d.qStar) (d.plusRoots d.qStar)) :
    (fun q' ↦ restartFourParametricExternalElevationRootFamily
        d d.qStar hplus (q', 0)) =ᶠ[nhds d.qStar]
      restartFourExternalRoot d := by
  have hsheet :=
    restartFourParametricPlusElevationRootFamily_zeroSlice_eventuallyEq
      d hd hplus
  filter_upwards [hsheet] with q' hq'
  funext g
  change restartFourParametricPlusElevationRootFamily
      d d.qStar hplus (q', 0) (restartFourExternalIndex g) =
    d.plusRoots q' (restartFourExternalIndex g)
  exact congrFun hq' (restartFourExternalIndex g)

/-! ## Direct certificate consumption -/

/-- The specified restart-four certificate supplies the complete bounded `(q,epsilon)` root germ needed by the first elevation step: both
analytic sheets, their exact base labels and equations, and persistence of
all labels. -/
theorem IsRestartFourAlgebraicHopfCertificate.exists_parametricElevationBoundedSheets
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∃ (hminus : IsOrderedEightRootFactorization
          (restartFourFminus d.qStar) (d.minusRoots d.qStar))
      (hplus : IsOrderedEightRootFactorization
          (restartFourFplus d.qStar) (d.plusRoots d.qStar)),
      AnalyticAt ℝ
          (restartFourParametricMinusElevationRootFamily d d.qStar hminus)
          (d.qStar, 0) ∧
      AnalyticAt ℝ
          (restartFourParametricPlusElevationRootFamily d d.qStar hplus)
          (d.qStar, 0) ∧
      restartFourParametricMinusElevationRootFamily
          d d.qStar hminus (d.qStar, 0) =
        restartFourPartitionedMinusRoot d d.qStar ∧
      restartFourParametricPlusElevationRootFamily
          d d.qStar hplus (d.qStar, 0) = d.plusRoots d.qStar ∧
      (∀ᶠ qe in nhds (d.qStar, 0), ∀ i,
        oneStepParametricElevationSheetResidual
          restartFourParametricEvalP restartFourParametricEvalQ
          restartFourC 1
          (qe, restartFourParametricMinusElevationRootFamily
            d d.qStar hminus qe i) = 0) ∧
      (∀ᶠ qe in nhds (d.qStar, 0), ∀ i,
        oneStepParametricElevationSheetResidual
          restartFourParametricEvalP restartFourParametricEvalQ
          restartFourC (-1)
          (qe, restartFourParametricPlusElevationRootFamily
            d d.qStar hplus qe i) = 0) ∧
      (∀ᶠ qe in nhds (d.qStar, 0), Function.Injective
        (restartFourParametricMinusElevationRootFamily
          d d.qStar hminus qe)) ∧
      (∀ᶠ qe in nhds (d.qStar, 0), Function.Injective
        (restartFourParametricPlusElevationRootFamily
          d d.qStar hplus qe)) := by
  rcases hd with ⟨_hminusAnalytic, _hplusAnalytic, _halphaAnalytic,
    _hamplitudeAnalytic, _htangentAnalytic, hall, hqStar,
    _hleftMargin, _hrightMargin, _hunique, _htrace, _hconstant,
    _homegaLower, _homegaUpper, _hcrossing, _hvisible⟩
  obtain ⟨hminus, hplus, _hfactor, _halphaMem, _hcritical,
    _hcriticalUnique, _hdenom, _hweights, _hsumP, _hsumQ,
    _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
    _hderivLower, _hderivUpper⟩ := hall d.qStar hqStar
  exact ⟨hminus, hplus,
    restartFourParametricMinusElevationRootFamily_analyticAt
      d d.qStar hminus,
    restartFourParametricPlusElevationRootFamily_analyticAt
      d d.qStar hplus,
    restartFourParametricMinusElevationRootFamily_base
      d d.qStar hminus,
    restartFourParametricPlusElevationRootFamily_base
      d d.qStar hplus,
    restartFourParametricMinusElevationRootFamily_eventually_eq_zero
      d d.qStar hminus,
    restartFourParametricPlusElevationRootFamily_eventually_eq_zero
      d d.qStar hplus,
    restartFourParametricMinusElevationRootFamily_eventually_injective
      d d.qStar hminus,
    restartFourParametricPlusElevationRootFamily_eventually_injective
      d d.qStar hplus⟩

end

end ProofProject
