module

public import ProofProject.RestartFourPhaseCoordinateAnalyticity
public import ProofProject.RestartFourPhaseCoprime

@[expose] public section


/-!
# The restart-four phase-coordinate Jacobian

The nonlinear coordinate map is handled through its exact factor-product
reconstruction. Its first-variation kernel is then the coprime splitting
kernel from the coprime splitting, so no determinant expansion is needed.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped Topology

set_option maxHeartbeats 3000000

/-- The polynomial with prescribed four lower coefficients and zero terms
of degree at least four. -/
def restartFourLowerVariationPolynomial (v : Fin 4 → ℝ) : ℝ[X] :=
  ∑ j : Fin 4, C (v j) * X ^ (j : ℕ)

@[simp]
theorem restartFourLowerVariationPolynomial_coeff_fin
    (v : Fin 4 → ℝ) (j : Fin 4) :
    (restartFourLowerVariationPolynomial v).coeff (j : ℕ) = v j := by
  classical
  fin_cases j <;>
    simp [restartFourLowerVariationPolynomial, Fin.sum_univ_succ]

theorem restartFourLowerVariationPolynomial_natDegree_le_three
    (v : Fin 4 → ℝ) :
    (restartFourLowerVariationPolynomial v).natDegree ≤ 3 := by
  unfold restartFourLowerVariationPolynomial
  apply natDegree_sum_le_of_forall_le
  intro j _hj
  exact (natDegree_C_mul_X_pow_le _ (j : ℕ)).trans (by omega)

@[simp]
theorem restartFourLowerVariationPolynomial_eval
    (v : Fin 4 → ℝ) (t : ℝ) :
    (restartFourLowerVariationPolynomial v).eval t =
      ∑ j : Fin 4, v j * t ^ (j : ℕ) := by
  simp [restartFourLowerVariationPolynomial, eval_finsetSum]

/-- Evaluation of a monic quartic transports a coefficient-vector first
derivative to evaluation of its lower-variation polynomial. -/
theorem HasDerivAt.generalMonicPolynomial_four_eval
    {b : ℝ → Fin 4 → ℝ} {db : Fin 4 → ℝ} {s₀ : ℝ}
    (hb : HasDerivAt b db s₀) (t : ℝ) :
    HasDerivAt
      (fun s ↦ (generalMonicPolynomial 4 (b s)).eval t)
      ((restartFourLowerVariationPolynomial db).eval t) s₀ := by
  have hcoord (j : Fin 4) : HasDerivAt (fun s ↦ b s j) (db j) s₀ := by
    have hj := hasFDerivAt_pi'.1 hb.hasFDerivAt j
    simpa using hj.hasDerivAt
  have hterm (j : Fin 4) : HasDerivAt
      (fun s ↦ b s j * t ^ (j : ℕ))
      (db j * t ^ (j : ℕ)) s₀ :=
    (hcoord j).mul_const _
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 4)))
    (fun j _ ↦ hterm j)
  change HasDerivAt (fun s ↦ ∑ j : Fin 4, b s j * t ^ (j : ℕ))
    (∑ j : Fin 4, db j * t ^ (j : ℕ)) s₀ at hsum
  rw [show (fun s ↦ (generalMonicPolynomial 4 (b s)).eval t) =
      fun s ↦ t ^ 4 + ∑ j : Fin 4, b s j * t ^ (j : ℕ) by
    funext s
    simp [generalMonicPolynomial_eval, generalMonicEval,
      lowerPolynomialEval]]
  simpa [restartFourLowerVariationPolynomial_eval] using hsum

/-- The four lower coefficients of the actual canonical phase partner. -/
def restartFourPhasePartnerLowerCoefficients
    (d : RestartFourAlgebraicData) (q : ℝ)
    (c : RestartFourPhaseCoefficientState) : Fin 4 → ℝ :=
  generalMonicCoefficients 4 (restartFourCoreRoot d q)
    (restartFourPhasePartnerRawWeight d q c.1
      (generalMonicPolynomial 4 c.2))

theorem restartFourPhaseCoefficientPartner_eq_generalMonicPolynomial
    (d : RestartFourAlgebraicData) (q : ℝ)
    (c : RestartFourPhaseCoefficientState) :
    restartFourPhaseCoefficientPartner d q c =
      generalMonicPolynomial 4
        (restartFourPhasePartnerLowerCoefficients d q c) := by
  rfl

/-- The unnormalised weight defining the actual phase partner is analytic
at the displayed fixed sheet. -/
theorem restartFourPhasePartnerRawWeight_analyticAt_base
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q)) :
    AnalyticAt ℝ
      (fun c : RestartFourPhaseCoefficientState ↦
        restartFourPhasePartnerRawWeight d q c.1
          (generalMonicPolynomial 4 c.2))
      (restartFourPhaseCoefficientBase a) := by
  let c₀ := restartFourPhaseCoefficientBase a
  let incoming : RestartFourPhaseCoefficientState → ℝ[X] :=
    fun c ↦ generalMonicPolynomial 4 c.2
  have hc₀poly : incoming c₀ = restartFourP := by
    simp [incoming, c₀]
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  have hPeval (i : Fin 6) :
      restartFourP.eval (restartFourCoreRoot d q i) ≠ 0 := by
    intro hp
    have hprod := restartFour_coreRoot_product_eq_C hfactor i
    rw [hp, zero_mul] at hprod
    exact hC hprod.symm
  have hdelta (i : Fin 6) :
      (restartFourDelta d q).derivative.eval
          (restartFourCoreRoot d q i) ≠ 0 :=
    restartFourDelta_derivative_coreRoot_ne_zero hcore i
  have hinEval (i : Fin 6) : AnalyticAt ℝ
      (fun c : RestartFourPhaseCoefficientState ↦
        (incoming c).eval (restartFourCoreRoot d q i)) c₀ := by
    simp only [incoming, generalMonicPolynomial_eval, generalMonicEval,
      lowerPolynomialEval]
    apply analyticAt_const.add
    apply Finset.univ.analyticAt_fun_sum
    intro j _hj
    let proj : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    have hcoord : AnalyticAt ℝ
        (fun c : RestartFourPhaseCoefficientState ↦ c.2 j) c₀ := by
      change AnalyticAt ℝ (proj ∘ fun c ↦ c.2) c₀
      exact (proj.analyticAt c₀.2).comp analyticAt_snd
    exact hcoord.mul analyticAt_const
  apply AnalyticAt.pi
  intro i
  have hden :
      (incoming c₀).eval (restartFourCoreRoot d q i) *
        (restartFourDelta d q).derivative.eval
          (restartFourCoreRoot d q i) ≠ 0 := by
    rw [hc₀poly]
    exact mul_ne_zero (hPeval i) (hdelta i)
  change AnalyticAt ℝ
    (fun c : RestartFourPhaseCoefficientState ↦
      ((restartFourCoreRoot d q i - c.1) /
          ((incoming c).eval (restartFourCoreRoot d q i) *
            (restartFourDelta d q).derivative.eval
              (restartFourCoreRoot d q i))) *
        (incoming c).eval (restartFourCoreRoot d q i) ^ 2) c₀
  exact ((analyticAt_const.sub analyticAt_fst).div
    ((hinEval i).mul analyticAt_const) hden).mul ((hinEval i).pow 2)

/-- The actual partner's lower coefficient vector is analytic at every
certified fixed-sheet point. -/
theorem restartFourPhasePartnerLowerCoefficients_analyticAt_base
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0) :
    AnalyticAt ℝ (restartFourPhasePartnerLowerCoefficients d q)
      (restartFourPhaseCoefficientBase a) := by
  let c₀ := restartFourPhaseCoefficientBase a
  let incoming : RestartFourPhaseCoefficientState → ℝ[X] :=
    fun c ↦ generalMonicPolynomial 4 c.2
  let raw : RestartFourPhaseCoefficientState → Fin 6 → ℝ :=
    fun c ↦ restartFourPhasePartnerRawWeight d q c.1 (incoming c)
  have hc₀poly : incoming c₀ = restartFourP := by
    simp [incoming, c₀]
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  have hPeval (i : Fin 6) :
      restartFourP.eval (restartFourCoreRoot d q i) ≠ 0 := by
    intro hp
    have hprod := restartFour_coreRoot_product_eq_C hfactor i
    rw [hp, zero_mul] at hprod
    exact hC hprod.symm
  have hdelta (i : Fin 6) :
      (restartFourDelta d q).derivative.eval
          (restartFourCoreRoot d q i) ≠ 0 :=
    restartFourDelta_derivative_coreRoot_ne_zero hcore i
  have hinEval (i : Fin 6) : AnalyticAt ℝ
      (fun c : RestartFourPhaseCoefficientState ↦
        (incoming c).eval (restartFourCoreRoot d q i)) c₀ := by
    simp only [incoming, generalMonicPolynomial_eval, generalMonicEval,
      lowerPolynomialEval]
    apply analyticAt_const.add
    apply Finset.univ.analyticAt_fun_sum
    intro j _hj
    let proj : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    have hcoord : AnalyticAt ℝ
        (fun c : RestartFourPhaseCoefficientState ↦ c.2 j) c₀ := by
      change AnalyticAt ℝ (proj ∘ fun c ↦ c.2) c₀
      exact (proj.analyticAt c₀.2).comp analyticAt_snd
    exact hcoord.mul analyticAt_const
  have hraw (i : Fin 6) : AnalyticAt ℝ
      (fun c : RestartFourPhaseCoefficientState ↦ raw c i) c₀ := by
    have hden :
        (incoming c₀).eval (restartFourCoreRoot d q i) *
          (restartFourDelta d q).derivative.eval
            (restartFourCoreRoot d q i) ≠ 0 := by
      rw [hc₀poly]
      exact mul_ne_zero (hPeval i) (hdelta i)
    change AnalyticAt ℝ
      (fun c : RestartFourPhaseCoefficientState ↦
        ((restartFourCoreRoot d q i - c.1) /
            ((incoming c).eval (restartFourCoreRoot d q i) *
              (restartFourDelta d q).derivative.eval
                (restartFourCoreRoot d q i))) *
          (incoming c).eval (restartFourCoreRoot d q i) ^ 2) c₀
    exact ((analyticAt_const.sub analyticAt_fst).div
      ((hinEval i).mul analyticAt_const) hden).mul ((hinEval i).pow 2)
  have hrawBase : raw c₀ = restartFourWeightQ d q a := by
    dsimp only [raw]
    rw [hc₀poly]
    change restartFourPhasePartnerRawWeight d q a restartFourP =
        restartFourWeightQ d q a
    exact restartFourPhasePartnerRawWeight_P_eq_weightQ hfactor hcore
  have hdetRaw :
      (finiteMomentGram 4 (restartFourCoreRoot d q) (raw c₀)).det ≠ 0 := by
    rw [hrawBase]
    exact hdetQ
  change AnalyticAt ℝ
    (fun c : RestartFourPhaseCoefficientState ↦
      generalMonicCoefficients 4 (restartFourCoreRoot d q) (raw c)) c₀
  exact analyticAt_generalMonicCoefficients_comp 4
    (fun _ : RestartFourPhaseCoefficientState ↦ restartFourCoreRoot d q)
    raw (fun _ ↦ analyticAt_const) hraw hdetRaw

/-- Reconstruct the degree-nine factor product from the intrinsic state
`(a,U,C,H₀,H₁)`.  The constant remainder coefficient is forced by
evaluation at the incoming recovery root. -/
def restartFourPhaseCoordinateReconstruction
    (d : RestartFourAlgebraicData) (q : ℝ)
    (y : RestartFourPhaseCoefficientState) : ℝ[X] :=
  let a := y.1
  let U := y.2 0
  let c := y.2 1
  let H₀ := y.2 2
  let H₁ := y.2 3
  restartFourDelta d q *
      ((X - C a) * (X ^ 2 + C H₁ * X + C H₀) + C U) +
    C c * X + C (-((restartFourDelta d q).eval a) * U - a * c)

theorem restartFourPhaseCoordinateReconstruction_eval_analyticAt
    (d : RestartFourAlgebraicData) (q t : ℝ)
    (y : RestartFourPhaseCoefficientState) :
    AnalyticAt ℝ
      (fun z ↦ (restartFourPhaseCoordinateReconstruction d q z).eval t) y := by
  unfold restartFourPhaseCoordinateReconstruction
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_pow]
  have ha : AnalyticAt ℝ
      (fun z : RestartFourPhaseCoefficientState ↦ z.1) y :=
    analyticAt_fst
  have hc (j : Fin 4) : AnalyticAt ℝ
      (fun z : RestartFourPhaseCoefficientState ↦ z.2 j) y := by
    let proj : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    change AnalyticAt ℝ (proj ∘ fun z ↦ z.2) y
    exact (proj.analyticAt y.2).comp analyticAt_snd
  have hdeltaA : AnalyticAt ℝ
      (fun z : RestartFourPhaseCoefficientState ↦
        (restartFourDelta d q).eval z.1) y := by
    have hp : AnalyticAt ℝ
        (fun x : ℝ ↦ (restartFourDelta d q).eval x) y.1 :=
      AnalyticOnNhd.eval_polynomial (restartFourDelta d q) y.1
        (Set.mem_univ y.1)
    exact hp.comp ha
  have hlast : AnalyticAt ℝ
      (fun z : RestartFourPhaseCoefficientState ↦
        -((restartFourDelta d q).eval z.1) * z.2 0 - z.1 * z.2 1) y := by
    exact (hdeltaA.neg.mul (hc 0)).sub (ha.mul (hc 1))
  exact (analyticAt_const.mul
      ((analyticAt_const.sub ha).mul
        ((analyticAt_const.add ((hc 3).mul analyticAt_const)).add (hc 2))
        |>.add (hc 0)))
    |>.add ((hc 1).mul analyticAt_const)
    |>.add hlast

/-- On the four-moment locus, the five explicit coordinates reconstruct
the full factor product exactly. -/
theorem restartFourPhaseCoordinateReconstruction_explicit
    {d : RestartFourAlgebraicData} {q a : ℝ} {A B : ℝ[X]}
    (hremainder :
      (restartFourPhaseFactorRemainder d q a A B).natDegree ≤ 1)
    (hA : IsMonicOfDegree A 4) (hB : IsMonicOfDegree B 4) :
    restartFourPhaseCoordinateReconstruction d q
        (a, restartFourPhaseExplicitCoordinates d q a A B) =
      restartFourPhaseFactorProduct a A B := by
  have hR := restartFourPhaseExplicitRemainder_eq_factorRemainder
    hA hB hremainder
  have hRdegree :
      (restartFourPhaseExplicitRemainder d q a A B).natDegree ≤ 1 := by
    rw [hR]
    exact hremainder
  have hReval :
      (restartFourPhaseExplicitRemainder d q a A B).eval a =
        -((restartFourDelta d q).eval a) *
          restartFourPhaseExplicitU d q a A B := by
    rw [restartFourPhaseExplicitRemainder,
      restartFourPhaseExplicitU_eq_eval]
    simp [restartFourPhaseFactorProduct, eval_mul, eval_sub]
  have hRform := Polynomial.eq_X_add_C_of_natDegree_le_one hRdegree
  have hHform :
      restartFourPhaseExplicitH d q a A B =
        X ^ 2 +
          C ((restartFourPhaseExplicitH d q a A B).coeff 1) * X +
          C ((restartFourPhaseExplicitH d q a A B).coeff 0) := by
    unfold restartFourPhaseExplicitH
    simp
  have hRzero :
      (restartFourPhaseExplicitRemainder d q a A B).coeff 0 =
        -((restartFourDelta d q).eval a) *
            restartFourPhaseExplicitU d q a A B -
          a * restartFourPhaseExplicitC d q a A B := by
    have hRevalForm := congrArg (fun R : ℝ[X] ↦ R.eval a) hRform
    simp [eval_add, eval_mul, eval_C, eval_X] at hRevalForm
    unfold restartFourPhaseExplicitC
    linarith
  have hdecomp :
      restartFourPhaseFactorProduct a A B =
        restartFourDelta d q *
            restartFourPhaseExplicitQuotient d q a A B +
          restartFourPhaseExplicitRemainder d q a A B := by
    rw [restartFourPhaseExplicitRemainder]
    ring
  rw [restartFourPhaseCoordinateReconstruction]
  change restartFourDelta d q *
        ((X - C a) *
            (X ^ 2 +
              C ((restartFourPhaseExplicitH d q a A B).coeff 1) * X +
              C ((restartFourPhaseExplicitH d q a A B).coeff 0)) +
          C (restartFourPhaseExplicitU d q a A B)) +
      C (restartFourPhaseExplicitC d q a A B) * X +
      C (-((restartFourDelta d q).eval a) *
          restartFourPhaseExplicitU d q a A B -
        a * restartFourPhaseExplicitC d q a A B) =
    restartFourPhaseFactorProduct a A B
  rw [← hHform]
  rw [hdecomp, restartFourPhaseExplicitQuotient_split]
  rw [hRform, hRzero]
  unfold restartFourPhaseExplicitC
  ring

/-- Near the certified fixed sheet, the actual nonlinear coordinate map
reconstructs its factor product. Regularity is used only to turn
the four canonical orthogonality equations into a linear remainder. -/
theorem eventually_restartFourPhaseCoordinateReconstruction_coordinateMap
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0) :
    ∀ᶠ c in nhds (restartFourPhaseCoefficientBase a),
      restartFourPhaseCoordinateReconstruction d q
          (restartFourPhaseCoordinateMap d q c) =
        restartFourPhaseFactorProduct c.1
          (generalMonicPolynomial 4 c.2)
          (restartFourPhaseCoefficientPartner d q c) := by
  let c₀ := restartFourPhaseCoefficientBase a
  let incoming : RestartFourPhaseCoefficientState → ℝ[X] :=
    fun c ↦ generalMonicPolynomial 4 c.2
  let raw : RestartFourPhaseCoefficientState → Fin 6 → ℝ :=
    fun c ↦ restartFourPhasePartnerRawWeight d q c.1 (incoming c)
  have hc₀poly : incoming c₀ = restartFourP := by
    simp [incoming, c₀]
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  have hPeval (i : Fin 6) :
      restartFourP.eval (restartFourCoreRoot d q i) ≠ 0 := by
    intro hp
    have hprod := restartFour_coreRoot_product_eq_C hfactor i
    rw [hp, zero_mul] at hprod
    exact hC hprod.symm
  have hinEval (i : Fin 6) : AnalyticAt ℝ
      (fun c : RestartFourPhaseCoefficientState ↦
        (incoming c).eval (restartFourCoreRoot d q i)) c₀ := by
    simp only [incoming, generalMonicPolynomial_eval, generalMonicEval,
      lowerPolynomialEval]
    apply analyticAt_const.add
    apply Finset.univ.analyticAt_fun_sum
    intro j _hj
    let proj : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    have hcoord : AnalyticAt ℝ
        (fun c : RestartFourPhaseCoefficientState ↦ c.2 j) c₀ := by
      change AnalyticAt ℝ (proj ∘ fun c ↦ c.2) c₀
      exact (proj.analyticAt c₀.2).comp analyticAt_snd
    exact hcoord.mul analyticAt_const
  have hAevalEventually : ∀ᶠ c in nhds c₀,
      ∀ i : Fin 6, (incoming c).eval (restartFourCoreRoot d q i) ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    have hbase : (incoming c₀).eval (restartFourCoreRoot d q i) ≠ 0 := by
      rw [hc₀poly]
      exact hPeval i
    exact (hinEval i).continuousAt.tendsto.eventually
      (eventually_ne_nhds hbase)
  have hrawAnalytic : AnalyticAt ℝ raw c₀ := by
    simpa [raw, incoming, c₀] using
      (restartFourPhasePartnerRawWeight_analyticAt_base
        (d := d) (q := q) (a := a) hfactor hcore)
  have hrawBase : raw c₀ = restartFourWeightQ d q a := by
    dsimp only [raw]
    rw [hc₀poly]
    change restartFourPhasePartnerRawWeight d q a restartFourP =
        restartFourWeightQ d q a
    exact restartFourPhasePartnerRawWeight_P_eq_weightQ hfactor hcore
  have hdetTendsto : Tendsto
      (fun c ↦ (finiteMomentGram 4 (restartFourCoreRoot d q)
        (raw c)).det) (nhds c₀)
      (nhds (finiteMomentGram 4 (restartFourCoreRoot d q)
        (raw c₀)).det) := by
    exact (contDiff_finiteMomentGram_det 4
      (restartFourCoreRoot d q)).continuous.continuousAt.tendsto.comp
        hrawAnalytic.continuousAt.tendsto
  have hdetBase :
      (finiteMomentGram 4 (restartFourCoreRoot d q) (raw c₀)).det ≠ 0 := by
    rw [hrawBase]
    exact hdetQ
  have hdetEventually : ∀ᶠ c in nhds c₀,
      (finiteMomentGram 4 (restartFourCoreRoot d q) (raw c)).det ≠ 0 :=
    hdetTendsto.eventually (eventually_ne_nhds hdetBase)
  filter_upwards [hAevalEventually, hdetEventually] with c hAeval hdet
  have hmom := restartFourPhasePartner_factor_moments
    (d := d) (q := q) (a := c.1)
    (A := incoming c) hAeval hdet
  have hrem := restartFourPhaseFactorRemainder_natDegree_le_one
    hcore hmom
  have hexact := restartFourPhaseCoordinateReconstruction_explicit
    hrem (generalMonicPolynomial_isMonicOfDegree (by norm_num) c.2)
      (restartFourPhasePartnerPolynomial_isMonicOfDegree
        d q c.1 (incoming c))
  simpa [restartFourPhaseCoordinateMap,
    restartFourPhaseCoefficientPartner, incoming] using hexact

/-- The kernel of the phase-coordinate derivative is trivial. This
is the exact first-variation argument in the two-restart expansion: zero intrinsic variation
forces `Q*p + P*q = 0`, and coprimality kills both lower quartic jets. -/
theorem restartFourPhaseCoordinateMap_fderiv_eq_zero_imp
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hq : q ∈ restartFourQInterval)
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0)
    {v : RestartFourPhaseCoefficientState}
    (hv : (fderiv ℝ (restartFourPhaseCoordinateMap d q)
      (restartFourPhaseCoefficientBase a)) v = 0) :
    v = 0 := by
  let c₀ := restartFourPhaseCoefficientBase a
  let phi := restartFourPhaseCoordinateMap d q
  let line : ℝ → RestartFourPhaseCoefficientState :=
    fun s ↦ c₀ + s • v
  let bcoeff := restartFourPhasePartnerLowerCoefficients d q
  let db : Fin 4 → ℝ := (fderiv ℝ bcoeff c₀) v
  let pJet := restartFourLowerVariationPolynomial v.2
  let qJet := restartFourLowerVariationPolynomial db
  have hline₀ : line 0 = c₀ := by simp [line]
  have hline : HasDerivAt line v 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add c₀
  have hphiAnalytic : AnalyticAt ℝ phi c₀ := by
    simpa [phi, c₀] using
      (restartFourPhaseCoordinateMap_analyticAt_base
        (d := d) (q := q) (a := a) hfactor hcore hdetQ)
  have hphiLineRaw : HasDerivAt (fun s ↦ phi (line s))
      ((fderiv ℝ phi c₀) v) 0 := by
    exact hphiAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hline₀.symm
  have hphiLine : HasDerivAt (fun s ↦ phi (line s)) 0 0 := by
    simpa [phi, c₀] using (hv ▸ hphiLineRaw)
  have houtputRoot :=
    (hasFDerivAt_fst (p := phi (line 0))).comp_hasDerivAt 0 hphiLine
  have hrootFun :
      (Prod.fst ∘ fun s ↦ phi (line s)) = Prod.fst ∘ line := by
    funext s
    rfl
  rw [hrootFun] at houtputRoot
  have hinputRoot :=
    (hasFDerivAt_fst (p := line 0)).comp_hasDerivAt 0 hline
  have hva : v.1 = 0 := hinputRoot.unique houtputRoot
  have hrootLine (s : ℝ) : (line s).1 = a := by
    simp [line, c₀, restartFourPhaseCoefficientBase, hva]
  have hcoeffLine : HasDerivAt (fun s ↦ (line s).2) v.2 0 := by
    apply hasDerivAt_pi.2
    intro j
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).mul_const (v.2 j)).const_add
        (c₀.2 j)
  have hbAnalytic : AnalyticAt ℝ bcoeff c₀ := by
    simpa [bcoeff, c₀] using
      (restartFourPhasePartnerLowerCoefficients_analyticAt_base
        (d := d) (q := q) (a := a) hfactor hcore hdetQ)
  have hbLine :=
    hbAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hline₀.symm
  have hA₀ : generalMonicPolynomial 4 (line 0).2 = restartFourP := by
    rw [hline₀]
    simp [c₀]
  have hB₀ : generalMonicPolynomial 4 (bcoeff (line 0)) =
      restartFourQ q := by
    rw [hline₀]
    rw [← restartFourPhaseCoefficientPartner_eq_generalMonicPolynomial]
    simpa [c₀] using
      (restartFourPhaseCoefficientPartner_base_eq_Q
        (d := d) (q := q) (a := a) hfactor hcore hdetQ)
  have hB₀comp : generalMonicPolynomial 4 ((bcoeff ∘ line) 0) =
      restartFourQ q := by
    exact hB₀
  have hlocal :=
    eventually_restartFourPhaseCoordinateReconstruction_coordinateMap
      (d := d) (q := q) (a := a) hfactor hcore hdetQ
  have hlocalLine : ∀ᶠ s in nhds (0 : ℝ),
      restartFourPhaseCoordinateReconstruction d q (phi (line s)) =
        restartFourPhaseFactorProduct (line s).1
          (generalMonicPolynomial 4 (line s).2)
          (restartFourPhaseCoefficientPartner d q (line s)) := by
    have hlineT : Tendsto line (nhds (0 : ℝ)) (nhds c₀) := by
      simpa [hline₀] using hline.continuousAt.tendsto
    simpa [phi, c₀] using hlineT.eventually hlocal
  have hjetEvalZero (t : ℝ) :
      (t - a) *
        ((pJet.eval t) * (restartFourQ q).eval t +
          restartFourP.eval t * qJet.eval t) = 0 := by
    have hrecRaw := by
      let recEval : RestartFourPhaseCoefficientState → ℝ :=
        fun y ↦ (restartFourPhaseCoordinateReconstruction d q y).eval t
      have hrecDiff : DifferentiableAt ℝ recEval (phi c₀) :=
        (restartFourPhaseCoordinateReconstruction_eval_analyticAt
          d q t (phi c₀)).differentiableAt
      have hcomp := hrecDiff.hasFDerivAt.comp_hasDerivAt_of_eq
        0 hphiLine (by rw [hline₀])
      exact hcomp
    have hrecZero : HasDerivAt
        ((fun y : RestartFourPhaseCoefficientState ↦
          (restartFourPhaseCoordinateReconstruction d q y).eval t) ∘
            fun s ↦ phi (line s)) 0 0 := by
      exact hrecRaw.congr_deriv (by simp)
    have hfactorZero := hrecZero.congr_of_eventuallyEq (by
      filter_upwards [hlocalLine] with s hs
      exact (congrArg (fun R : ℝ[X] ↦ R.eval t) hs).symm)
    have hAeval := HasDerivAt.generalMonicPolynomial_four_eval hcoeffLine t
    have hBeval := HasDerivAt.generalMonicPolynomial_four_eval hbLine t
    have hAB := hAeval.mul hBeval
    rw [hA₀, hB₀comp] at hAB
    have hscaled := (hasDerivAt_const (x := (0 : ℝ)) (t - a)).mul hAB
    have hscaled' : HasDerivAt
        ((fun _ : ℝ ↦ t - a) *
          ((fun s ↦ (generalMonicPolynomial 4 (line s).2).eval t) *
            fun s ↦
              (generalMonicPolynomial 4 ((bcoeff ∘ line) s)).eval t))
        ((t - a) *
          ((pJet.eval t) * (restartFourQ q).eval t +
            restartFourP.eval t * qJet.eval t)) 0 := by
      apply hscaled.congr_deriv
      simp [pJet, qJet, db]
    have hdirect : HasDerivAt
        (fun s ↦
          (restartFourPhaseFactorProduct (line s).1
            (generalMonicPolynomial 4 (line s).2)
            (restartFourPhaseCoefficientPartner d q (line s))).eval t)
        ((t - a) *
          ((pJet.eval t) * (restartFourQ q).eval t +
            restartFourP.eval t * qJet.eval t)) 0 := by
      rw [show (fun s ↦
          (restartFourPhaseFactorProduct (line s).1
            (generalMonicPolynomial 4 (line s).2)
            (restartFourPhaseCoefficientPartner d q (line s))).eval t) =
          (fun _ : ℝ ↦ t - a) *
            ((fun s ↦ (generalMonicPolynomial 4 (line s).2).eval t) *
              fun s ↦
                (generalMonicPolynomial 4 ((bcoeff ∘ line) s)).eval t) by
        funext s
        simp [restartFourPhaseFactorProduct, eval_mul, hrootLine,
          restartFourPhaseCoefficientPartner_eq_generalMonicPolynomial,
          bcoeff]
        ring]
      exact hscaled'
    exact hdirect.unique hfactorZero
  have hproductJet :
      (X - C a) *
          (pJet * restartFourQ q + restartFourP * qJet) = 0 := by
    apply Polynomial.funext
    intro t
    simpa [eval_mul, eval_add, eval_sub, eval_X, eval_C] using
      hjetEvalZero t
  have hsplit :
      restartFourQ q * pJet + restartFourP * qJet = 0 := by
    rcases mul_eq_zero.mp hproductJet with hfactorZero | hzero
    · exact ((monic_X_sub_C a).ne_zero hfactorZero).elim
    · simpa [mul_comm] using hzero
  have hpMem : pJet ∈ Polynomial.degreeLT ℝ 4 := by
    rw [Polynomial.mem_degreeLT]
    by_cases hp : pJet = 0
    · rw [hp, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    exact (Polynomial.natDegree_lt_iff_degree_lt hp).1
      ((restartFourLowerVariationPolynomial_natDegree_le_three v.2).trans_lt
        (by omega))
  have hqMem : qJet ∈ Polynomial.degreeLT ℝ 4 := by
    rw [Polynomial.mem_degreeLT]
    by_cases hqzero : qJet = 0
    · rw [hqzero, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    exact (Polynomial.natDegree_lt_iff_degree_lt hqzero).1
      ((restartFourLowerVariationPolynomial_natDegree_le_three db).trans_lt
        (by omega))
  let pq : Polynomial.degreeLT ℝ 4 × Polynomial.degreeLT ℝ 4 :=
    (⟨pJet, hpMem⟩, ⟨qJet, hqMem⟩)
  have hpqMap : restartFourPhaseSplittingLinearMap q pq = 0 := by
    apply Subtype.ext
    exact hsplit
  have hpqZero : pq = 0 := by
    apply restartFourPhaseSplittingLinearMap_injective hq
    rw [hpqMap, map_zero]
  have hpZero : pJet = 0 := by
    have h := congrArg (fun z ↦ z.1.1) hpqZero
    simpa [pq] using h
  have hv₂ : v.2 = 0 := by
    funext j
    have h := congrArg (fun R : ℝ[X] ↦ R.coeff (j : ℕ)) hpZero
    simpa [pJet] using h
  apply Prod.ext
  · simpa using hva
  · simpa using hv₂

theorem restartFourPhaseCoordinateMap_fderiv_injective_base
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hq : q ∈ restartFourQInterval)
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0) :
    Function.Injective
      (fderiv ℝ (restartFourPhaseCoordinateMap d q)
        (restartFourPhaseCoefficientBase a)) := by
  intro v w hvw
  have hzero :
      (fderiv ℝ (restartFourPhaseCoordinateMap d q)
        (restartFourPhaseCoefficientBase a)) (v - w) = 0 := by
    rw [map_sub, hvw, sub_self]
  exact sub_eq_zero.mp
    (restartFourPhaseCoordinateMap_fderiv_eq_zero_imp
      hq hfactor hcore hdetQ hzero)

/-- The derivative of the coefficient-to-factor map, promoted to
a continuous linear equivalence by finite dimensionality. -/
noncomputable def restartFourPhaseCoordinateLinearEquiv
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hq : q ∈ restartFourQInterval)
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0) :
    RestartFourPhaseCoefficientState ≃L[ℝ]
      RestartFourPhaseCoefficientState := by
  let L := fderiv ℝ (restartFourPhaseCoordinateMap d q)
    (restartFourPhaseCoefficientBase a)
  have hinj : Function.Injective L :=
    restartFourPhaseCoordinateMap_fderiv_injective_base
      hq hfactor hcore hdetQ
  have hsurj : Function.Surjective L :=
    L.toLinearMap.surjective_of_injective hinj
  exact ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj)

theorem restartFourPhaseCoordinateLinearEquiv_toContinuousLinearMap
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hq : q ∈ restartFourQInterval)
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0) :
    (restartFourPhaseCoordinateLinearEquiv hq hfactor hcore hdetQ :
        RestartFourPhaseCoefficientState →L[ℝ]
          RestartFourPhaseCoefficientState) =
      fderiv ℝ (restartFourPhaseCoordinateMap d q)
        (restartFourPhaseCoefficientBase a) := by
  rfl

theorem hasFDerivAt_restartFourPhaseCoordinateMap_equiv_base
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hq : q ∈ restartFourQInterval)
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0) :
    HasFDerivAt (restartFourPhaseCoordinateMap d q)
      (restartFourPhaseCoordinateLinearEquiv hq hfactor hcore hdetQ :
        RestartFourPhaseCoefficientState →L[ℝ]
          RestartFourPhaseCoefficientState)
      (restartFourPhaseCoefficientBase a) := by
  rw [restartFourPhaseCoordinateLinearEquiv_toContinuousLinearMap
    hq hfactor hcore hdetQ]
  exact (restartFourPhaseCoordinateMap_analyticAt_base
    hfactor hcore hdetQ).differentiableAt.hasFDerivAt

/-- The inverse-function theorem gives the local intrinsic phase
chart around the displayed fixed-sheet state. -/
noncomputable def restartFourPhaseCoordinateHomeomorph
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hq : q ∈ restartFourQInterval)
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0) :
    OpenPartialHomeomorph RestartFourPhaseCoefficientState
      RestartFourPhaseCoefficientState := by
  let hdiff : ContDiffAt ℝ ⊤ (restartFourPhaseCoordinateMap d q)
      (restartFourPhaseCoefficientBase a) :=
    (restartFourPhaseCoordinateMap_analyticAt_base
      hfactor hcore hdetQ).contDiffAt
  let hderiv := hasFDerivAt_restartFourPhaseCoordinateMap_equiv_base
    hq hfactor hcore hdetQ
  exact hdiff.toOpenPartialHomeomorph
    (restartFourPhaseCoordinateMap d q) hderiv (by simp)

theorem restartFourPhaseCoefficientBase_mem_coordinateHomeomorph_source
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hq : q ∈ restartFourQInterval)
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0) :
    restartFourPhaseCoefficientBase a ∈
      (restartFourPhaseCoordinateHomeomorph
        hq hfactor hcore hdetQ).source := by
  let hdiff : ContDiffAt ℝ ⊤ (restartFourPhaseCoordinateMap d q)
      (restartFourPhaseCoefficientBase a) :=
    (restartFourPhaseCoordinateMap_analyticAt_base
      hfactor hcore hdetQ).contDiffAt
  let hderiv := hasFDerivAt_restartFourPhaseCoordinateMap_equiv_base
    hq hfactor hcore hdetQ
  exact hdiff.mem_toOpenPartialHomeomorph_source hderiv (by simp)

end

end ProofProject
