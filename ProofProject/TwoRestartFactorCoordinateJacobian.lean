module

public import ProofProject.TwoRestartFactorCoordinateAnalyticity

@[expose] public section


/-!
# Jacobian of the arbitrary-restart factor chart

The key argument differentiates the exact factor-product reconstruction.
Vanishing intrinsic variation then gives the homogeneous Sylvester equation
`Q*p + P*q = 0`, which coprimality makes rigid.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped Topology

set_option maxHeartbeats 3000000

/-- A polynomial with prescribed lower coefficient variation and no monic
top variation. -/
def twoRestartLowerVariationPolynomial
    {r : ℕ} (v : Fin r → ℝ) : ℝ[X] :=
  ∑ j : Fin r, C (v j) * X ^ (j : ℕ)

@[simp] theorem twoRestartLowerVariationPolynomial_coeff_fin
    {r : ℕ} (v : Fin r → ℝ) (j : Fin r) :
    (twoRestartLowerVariationPolynomial v).coeff (j : ℕ) = v j := by
  classical
  unfold twoRestartLowerVariationPolynomial
  change lcoeff ℝ (j : ℕ) (∑ x : Fin r, C (v x) * X ^ (x : ℕ)) = v j
  rw [map_sum]
  simp [← Fin.ext_iff]

theorem twoRestartLowerVariationPolynomial_natDegree_lt
    {r : ℕ} (hr : 0 < r) (v : Fin r → ℝ) :
    (twoRestartLowerVariationPolynomial v).natDegree < r := by
  unfold twoRestartLowerVariationPolynomial
  refine lt_of_le_of_lt (b := r - 1) ?_ (by omega)
  apply natDegree_sum_le_of_forall_le (n := r - 1)
  intro j _
  exact (natDegree_C_mul_X_pow_le (v j) (j : ℕ)).trans
    (Nat.le_pred_of_lt j.isLt)

@[simp] theorem twoRestartLowerVariationPolynomial_eval
    {r : ℕ} (v : Fin r → ℝ) (t : ℝ) :
    (twoRestartLowerVariationPolynomial v).eval t =
      ∑ j : Fin r, v j * t ^ (j : ℕ) := by
  simp [twoRestartLowerVariationPolynomial, eval_finsetSum]

/-- Differentiating monic-polynomial evaluation differentiates only its
lower coefficient vector. -/
theorem HasDerivAt.twoRestart_generalMonicPolynomial_eval
    {r : ℕ} {b : ℝ → Fin r → ℝ} {db : Fin r → ℝ} {s₀ t : ℝ}
    (hb : HasDerivAt b db s₀) :
    HasDerivAt
      (fun s ↦ (generalMonicPolynomial r (b s)).eval t)
      ((twoRestartLowerVariationPolynomial db).eval t) s₀ := by
  have hcoord (j : Fin r) : HasDerivAt (fun s ↦ b s j) (db j) s₀ := by
    have hj := hasFDerivAt_pi'.1 hb.hasFDerivAt j
    simpa using hj.hasDerivAt
  have hterm (j : Fin r) : HasDerivAt
      (fun s ↦ b s j * t ^ (j : ℕ))
      (db j * t ^ (j : ℕ)) s₀ :=
    (hcoord j).mul_const _
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin r)))
    (fun j _ ↦ hterm j)
  have hsum' : HasDerivAt
      (fun s ↦ ∑ j : Fin r, b s j * t ^ (j : ℕ))
      (∑ j : Fin r, db j * t ^ (j : ℕ)) s₀ := by
    have hfun :
        (∑ j : Fin r, fun s ↦ b s j * t ^ (j : ℕ)) =
          (fun s ↦ ∑ j : Fin r, b s j * t ^ (j : ℕ)) := by
      funext s
      simp
    rw [hfun] at hsum
    exact hsum
  rw [show (fun s ↦ (generalMonicPolynomial r (b s)).eval t) =
      fun s ↦ t ^ r + ∑ j : Fin r, b s j * t ^ (j : ℕ) by
    funext s
    simp [generalMonicPolynomial_eval, generalMonicEval,
      lowerPolynomialEval]]
  simpa [twoRestartLowerVariationPolynomial_eval] using hsum'

/-- Evaluation of the explicit factor-product reconstruction is analytic
in all intrinsic factor coordinates. -/
theorem twoRestartPhaseFactorCoordinateReconstruction_eval_analyticAt
    {r : ℕ} (hr : 2 ≤ r) (Delta : ℝ[X]) (t : ℝ)
    (y : TwoRestartPhaseFactorState r) :
    AnalyticAt ℝ
      (fun z ↦
        (twoRestartPhaseFactorCoordinateReconstruction hr Delta z).eval t)
      y := by
  have ha : AnalyticAt ℝ
      (fun z : TwoRestartPhaseFactorState r ↦ z.1) y := analyticAt_fst
  have hc (j : Fin r) : AnalyticAt ℝ
      (fun z : TwoRestartPhaseFactorState r ↦ z.2 j) y := by
    let proj : (Fin r → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) j
    change AnalyticAt ℝ (proj ∘ fun z ↦ z.2) y
    exact (proj.analyticAt y.2).comp analyticAt_snd
  have hH : AnalyticAt ℝ
      (fun z : TwoRestartPhaseFactorState r ↦
        (twoRestartPhaseFactorStateH hr z).eval t) y := by
    unfold twoRestartPhaseFactorStateH
    simp only [generalMonicPolynomial_eval, generalMonicEval,
      lowerPolynomialEval]
    apply analyticAt_const.add
    apply Finset.univ.analyticAt_fun_sum
    intro j _
    exact (hc ⟨(j : ℕ) + 2, by omega⟩).mul analyticAt_const
  have hdeltaA : AnalyticAt ℝ
      (fun z : TwoRestartPhaseFactorState r ↦ Delta.eval z.1) y := by
    have hp : AnalyticAt ℝ (fun x : ℝ ↦ Delta.eval x) y.1 :=
      AnalyticOnNhd.eval_polynomial Delta y.1 (Set.mem_univ y.1)
    exact hp.comp ha
  unfold twoRestartPhaseFactorCoordinateReconstruction
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C]
  exact (analyticAt_const.mul
      (((analyticAt_const.sub ha).mul hH).add (hc ⟨0, by omega⟩)))
    |>.add ((hc ⟨1, by omega⟩).mul analyticAt_const)
    |>.add ((hdeltaA.neg.mul (hc ⟨0, by omega⟩)).sub
      (ha.mul (hc ⟨1, by omega⟩)))

/-- On one neighborhood of a regular fixed sheet, the intrinsic coordinates
reconstruct the factor product. -/
theorem eventually_twoRestartPhaseFactorCoordinateReconstruction_coordinateMap
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (a : ℝ)
    (hdetQ :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0) :
    ∀ᶠ c in nhds (twoRestartPhaseCoefficientBase source q a),
      twoRestartPhaseFactorCoordinateReconstruction
          source.restart_ge_two (scalarHopfDelta source.germ.coreRoot q)
          (twoRestartPhaseCoordinateMap source q c) =
        twoRestartPhaseFactorProduct c.1
          (twoRestartPhaseIncomingPolynomial c)
          (twoRestartPhaseCoefficientPartner source q c) := by
  let c₀ := twoRestartPhaseCoefficientBase source q a
  let incoming : TwoRestartPhaseCoefficientState r → ℝ[X] :=
    twoRestartPhaseIncomingPolynomial
  let raw : TwoRestartPhaseCoefficientState r → Fin (r + 2) → ℝ :=
    fun c ↦ twoRestartPhasePartnerRawWeight source q c.1 (incoming c)
  have hc₀poly : incoming c₀ = source.P q := by
    exact twoRestartPhaseCoefficientBase_incoming source hq a
  have hinEval (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun c : TwoRestartPhaseCoefficientState r ↦
        (incoming c).eval (source.germ.coreRoot q i)) c₀ := by
    simp only [incoming, twoRestartPhaseIncomingPolynomial,
      generalMonicPolynomial_eval, generalMonicEval, lowerPolynomialEval]
    apply analyticAt_const.add
    apply Finset.univ.analyticAt_fun_sum
    intro j _
    let proj : (Fin r → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) j
    have hcoord : AnalyticAt ℝ
        (fun c : TwoRestartPhaseCoefficientState r ↦ c.2 j) c₀ := by
      change AnalyticAt ℝ (proj ∘ fun c ↦ c.2) c₀
      exact (proj.analyticAt c₀.2).comp analyticAt_snd
    exact hcoord.mul analyticAt_const
  have hAevalEventually : ∀ᶠ c in nhds c₀,
      ∀ i : Fin (r + 2),
        (incoming c).eval (source.germ.coreRoot q i) ≠ 0 := by
    rw [eventually_all]
    intro i
    have hbase : (incoming c₀).eval (source.germ.coreRoot q i) ≠ 0 := by
      rw [hc₀poly]
      exact source.core_P_eval_ne_zero hq i
    exact (hinEval i).continuousAt.tendsto.eventually
      (eventually_ne_nhds hbase)
  have hrawAnalytic : AnalyticAt ℝ raw c₀ := by
    simpa [raw, incoming, c₀,
      twoRestartPhaseIncomingPolynomial] using
      (twoRestartPhasePartnerRawWeight_analyticAt_base source hq a)
  have hrawBase :
      raw c₀ = scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a := by
    dsimp only [raw]
    rw [hc₀poly]
    exact twoRestartPhasePartnerRawWeight_P_eq_phaseQ source hq a
  have hdetTendsto : Tendsto
      (fun c ↦ (finiteMomentGram r (source.germ.coreRoot q) (raw c)).det)
      (nhds c₀)
      (nhds (finiteMomentGram r (source.germ.coreRoot q) (raw c₀)).det) := by
    exact (contDiff_finiteMomentGram_det r
      (source.germ.coreRoot q)).continuous.continuousAt.tendsto.comp
        hrawAnalytic.continuousAt.tendsto
  have hdetBase :
      (finiteMomentGram r (source.germ.coreRoot q) (raw c₀)).det ≠ 0 := by
    rw [hrawBase]
    exact hdetQ
  have hdetEventually : ∀ᶠ c in nhds c₀,
      (finiteMomentGram r (source.germ.coreRoot q) (raw c)).det ≠ 0 :=
    hdetTendsto.eventually (eventually_ne_nhds hdetBase)
  filter_upwards [hAevalEventually, hdetEventually] with c hAeval hdet
  have hrem := twoRestartPhasePartner_remainder_natDegree_le_one
    (source := source) (q := q) (a := c.1) (A := incoming c)
    hq hAeval hdet
  have hDelta : IsMonicOfDegree
      (scalarHopfDelta source.germ.coreRoot q) (r + 2) := by
    rw [← twoRestartScalarFactorAt_delta source hq]
    exact (twoRestartScalarFactorAt source q hq).delta_isMonicOfDegree
      source.restart_ge_two
  have hexact :=
    twoRestartPhaseFactorCoordinateReconstruction_exact_of_monicDegrees
      source.restart_ge_four hDelta
      (generalMonicPolynomial_isMonicOfDegree
        (lt_of_lt_of_le (by norm_num) source.restart_ge_four) c.2)
      (twoRestartPhasePartnerPolynomial_isMonicOfDegree
        source q c.1 (incoming c)) c.1 hrem
  simpa [twoRestartPhaseCoordinateMap,
    twoRestartPhaseIncomingPolynomial,
    twoRestartPhaseCoefficientPartner, incoming] using hexact

/-- The kernel of the arbitrary-restart factor-coordinate derivative
is trivial. This is the exact coprime-splitting argument. -/
theorem twoRestartPhaseCoordinateMap_fderiv_eq_zero_imp
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (a : ℝ)
    (hcoprime : IsCoprime (source.P q) (source.Q q))
    (hdetQ :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0)
    {v : TwoRestartPhaseCoefficientState r}
    (hv : (fderiv ℝ (twoRestartPhaseCoordinateMap source q)
      (twoRestartPhaseCoefficientBase source q a)) v = 0) :
    v = 0 := by
  let c₀ := twoRestartPhaseCoefficientBase source q a
  let phi := twoRestartPhaseCoordinateMap source q
  let line : ℝ → TwoRestartPhaseCoefficientState r :=
    fun s ↦ c₀ + s • v
  let bcoeff := twoRestartPhasePartnerLowerCoefficients source q
  let db : Fin r → ℝ := (fderiv ℝ bcoeff c₀) v
  let pJet := twoRestartLowerVariationPolynomial v.2
  let qJet := twoRestartLowerVariationPolynomial db
  have hline₀ : line 0 = c₀ := by simp [line]
  have hline : HasDerivAt line v 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add c₀
  have hphiAnalytic : AnalyticAt ℝ phi c₀ := by
    simpa [phi, c₀] using
      (twoRestartPhaseCoordinateMap_analyticAt_base
        source hq a hdetQ)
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
    simp [line, c₀, twoRestartPhaseCoefficientBase, hva]
  have hcoeffLine : HasDerivAt (fun s ↦ (line s).2) v.2 0 := by
    apply hasDerivAt_pi.2
    intro j
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).mul_const (v.2 j)).const_add
        (c₀.2 j)
  have hbAnalytic : AnalyticAt ℝ bcoeff c₀ := by
    simpa [bcoeff, c₀] using
      (twoRestartPhasePartnerLowerCoefficients_analyticAt_base
        source hq a hdetQ)
  have hbLine :=
    hbAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hline₀.symm
  have hA₀ : generalMonicPolynomial r (line 0).2 = source.P q := by
    rw [hline₀]
    exact twoRestartPhaseCoefficientBase_incoming source hq a
  have hB₀ : generalMonicPolynomial r (bcoeff (line 0)) = source.Q q := by
    rw [hline₀]
    rw [← twoRestartPhasePartnerPolynomial_eq_generalMonicPolynomial]
    change twoRestartPhasePartnerPolynomial source q a
      (twoRestartPhaseIncomingPolynomial c₀) = source.Q q
    rw [show twoRestartPhaseIncomingPolynomial c₀ = source.P q by
      exact twoRestartPhaseCoefficientBase_incoming source hq a]
    exact twoRestartPhasePartnerPolynomial_P_eq_Q source hq a hdetQ
  have hB₀comp :
      generalMonicPolynomial r ((bcoeff ∘ line) 0) = source.Q q := hB₀
  have hlocal :=
    eventually_twoRestartPhaseFactorCoordinateReconstruction_coordinateMap
      source hq a hdetQ
  have hlocalLine : ∀ᶠ s in nhds (0 : ℝ),
      twoRestartPhaseFactorCoordinateReconstruction
          source.restart_ge_two (scalarHopfDelta source.germ.coreRoot q)
          (phi (line s)) =
        twoRestartPhaseFactorProduct (line s).1
          (generalMonicPolynomial r (line s).2)
          (generalMonicPolynomial r (bcoeff (line s))) := by
    have hlineT : Tendsto line (nhds (0 : ℝ)) (nhds c₀) := by
      simpa [hline₀] using hline.continuousAt.tendsto
    have hevent := hlineT.eventually hlocal
    filter_upwards [hevent] with s hs
    simpa [phi, twoRestartPhaseIncomingPolynomial,
      twoRestartPhaseCoefficientPartner,
      twoRestartPhasePartnerPolynomial_eq_generalMonicPolynomial,
      bcoeff] using hs
  have hjetEvalZero (t : ℝ) :
      (t - a) *
        ((pJet.eval t) * (source.Q q).eval t +
          (source.P q).eval t * qJet.eval t) = 0 := by
    have hrecRaw := by
      let recEval : TwoRestartPhaseFactorState r → ℝ :=
        fun y ↦ (twoRestartPhaseFactorCoordinateReconstruction
          source.restart_ge_two (scalarHopfDelta source.germ.coreRoot q) y).eval t
      have hrecDiff : DifferentiableAt ℝ recEval (phi c₀) :=
        (twoRestartPhaseFactorCoordinateReconstruction_eval_analyticAt
          source.restart_ge_two (scalarHopfDelta source.germ.coreRoot q) t
          (phi c₀)).differentiableAt
      have hcomp := hrecDiff.hasFDerivAt.comp_hasDerivAt_of_eq
        0 hphiLine (by rw [hline₀])
      exact hcomp
    have hrecZero : HasDerivAt
        ((fun y : TwoRestartPhaseFactorState r ↦
          (twoRestartPhaseFactorCoordinateReconstruction
            source.restart_ge_two (scalarHopfDelta source.germ.coreRoot q) y).eval t) ∘
            fun s ↦ phi (line s)) 0 0 := by
      exact hrecRaw.congr_deriv (by simp)
    have hfactorZero := hrecZero.congr_of_eventuallyEq (by
      filter_upwards [hlocalLine] with s hs
      exact (congrArg (fun R : ℝ[X] ↦ R.eval t) hs).symm)
    have hAeval :=
      HasDerivAt.twoRestart_generalMonicPolynomial_eval hcoeffLine
        (t := t)
    have hBeval :=
      HasDerivAt.twoRestart_generalMonicPolynomial_eval hbLine
        (t := t)
    have hAB := hAeval.mul hBeval
    rw [hA₀, hB₀comp] at hAB
    have hscaled := (hasDerivAt_const (x := (0 : ℝ)) (t - a)).mul hAB
    have hscaled' : HasDerivAt
        ((fun _ : ℝ ↦ t - a) *
          ((fun s ↦ (generalMonicPolynomial r (line s).2).eval t) *
            fun s ↦ (generalMonicPolynomial r (bcoeff (line s))).eval t))
        ((t - a) *
          ((pJet.eval t) * (source.Q q).eval t +
            (source.P q).eval t * qJet.eval t)) 0 := by
      apply hscaled.congr_deriv
      simp [pJet, qJet, db]
    have hdirect : HasDerivAt
        (fun s ↦
          (twoRestartPhaseFactorProduct (line s).1
            (generalMonicPolynomial r (line s).2)
            (generalMonicPolynomial r (bcoeff (line s)))).eval t)
        ((t - a) *
          ((pJet.eval t) * (source.Q q).eval t +
            (source.P q).eval t * qJet.eval t)) 0 := by
      rw [show (fun s ↦
          (twoRestartPhaseFactorProduct (line s).1
            (generalMonicPolynomial r (line s).2)
            (generalMonicPolynomial r (bcoeff (line s)))).eval t) =
          (fun _ : ℝ ↦ t - a) *
            ((fun s ↦ (generalMonicPolynomial r (line s).2).eval t) *
              fun s ↦
                (generalMonicPolynomial r (bcoeff (line s))).eval t) by
        funext s
        simp [twoRestartPhaseFactorProduct, eval_mul, hrootLine]
        ring]
      exact hscaled'
    exact hdirect.unique hfactorZero
  have hproductJet :
      (X - C a) *
          (pJet * source.Q q + source.P q * qJet) = 0 := by
    apply Polynomial.funext
    intro t
    simpa [eval_mul, eval_add, eval_sub, eval_X, eval_C] using
      hjetEvalZero t
  have hsplit : source.Q q * pJet + source.P q * qJet = 0 := by
    rcases mul_eq_zero.mp hproductJet with hfactorZero | hzero
    · exact ((monic_X_sub_C a).ne_zero hfactorZero).elim
    · simpa [mul_comm] using hzero
  have hpMem : pJet ∈ Polynomial.degreeLT ℝ r := by
    rw [Polynomial.mem_degreeLT]
    by_cases hp : pJet = 0
    · rw [hp, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    exact (Polynomial.natDegree_lt_iff_degree_lt hp).1
      (twoRestartLowerVariationPolynomial_natDegree_lt
        (lt_of_lt_of_le (by norm_num) source.restart_ge_four) v.2)
  have hqMem : qJet ∈ Polynomial.degreeLT ℝ r := by
    rw [Polynomial.mem_degreeLT]
    by_cases hqzero : qJet = 0
    · rw [hqzero, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    exact (Polynomial.natDegree_lt_iff_degree_lt hqzero).1
      (twoRestartLowerVariationPolynomial_natDegree_lt
        (lt_of_lt_of_le (by norm_num) source.restart_ge_four) db)
  let pq : Polynomial.degreeLT ℝ r × Polynomial.degreeLT ℝ r :=
    (⟨pJet, hpMem⟩, ⟨qJet, hqMem⟩)
  have hpqMap : scalarPhaseSplittingLinearMap
      (source.P q) (source.Q q) (source.P_monic_on q hq)
        (source.Q_monic_on q hq) pq = 0 := by
    apply Subtype.ext
    exact hsplit
  have hpqZero : pq = 0 := by
    apply scalarPhaseSplittingLinearMap_injective
      (source.P_monic_on q hq) (source.Q_monic_on q hq) hcoprime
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

/-- The derivative of the factor-coordinate map is injective at
every regular coprime fixed sheet. -/
theorem twoRestartPhaseCoordinateMap_fderiv_injective_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (a : ℝ)
    (hcoprime : IsCoprime (source.P q) (source.Q q))
    (hdetQ :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0) :
    Function.Injective
      (fderiv ℝ (twoRestartPhaseCoordinateMap source q)
        (twoRestartPhaseCoefficientBase source q a)) := by
  intro v w hvw
  have hzero :
      (fderiv ℝ (twoRestartPhaseCoordinateMap source q)
        (twoRestartPhaseCoefficientBase source q a)) (v - w) = 0 := by
    rw [map_sub, hvw, sub_self]
  exact sub_eq_zero.mp
    (twoRestartPhaseCoordinateMap_fderiv_eq_zero_imp
      source hq a hcoprime hdetQ hzero)

/-- The factor-coordinate derivative as a continuous linear
equivalence. -/
noncomputable def twoRestartPhaseCoordinateLinearEquiv
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (a : ℝ)
    (hcoprime : IsCoprime (source.P q) (source.Q q))
    (hdetQ :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0) :
    TwoRestartPhaseCoefficientState r ≃L[ℝ]
      TwoRestartPhaseFactorState r := by
  let L := fderiv ℝ (twoRestartPhaseCoordinateMap source q)
    (twoRestartPhaseCoefficientBase source q a)
  have hinj : Function.Injective L :=
    twoRestartPhaseCoordinateMap_fderiv_injective_base
      source hq a hcoprime hdetQ
  have hsurj : Function.Surjective L :=
    L.toLinearMap.surjective_of_injective hinj
  exact ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj)

theorem twoRestartPhaseCoordinateLinearEquiv_toContinuousLinearMap
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (a : ℝ)
    (hcoprime : IsCoprime (source.P q) (source.Q q))
    (hdetQ :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0) :
    (twoRestartPhaseCoordinateLinearEquiv
        source hq a hcoprime hdetQ :
      TwoRestartPhaseCoefficientState r →L[ℝ]
        TwoRestartPhaseFactorState r) =
      fderiv ℝ (twoRestartPhaseCoordinateMap source q)
        (twoRestartPhaseCoefficientBase source q a) := by
  rfl

theorem hasFDerivAt_twoRestartPhaseCoordinateMap_equiv_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (a : ℝ)
    (hcoprime : IsCoprime (source.P q) (source.Q q))
    (hdetQ :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0) :
    HasFDerivAt (twoRestartPhaseCoordinateMap source q)
      (twoRestartPhaseCoordinateLinearEquiv
        source hq a hcoprime hdetQ :
          TwoRestartPhaseCoefficientState r →L[ℝ]
            TwoRestartPhaseFactorState r)
      (twoRestartPhaseCoefficientBase source q a) := by
  rw [twoRestartPhaseCoordinateLinearEquiv_toContinuousLinearMap
    source hq a hcoprime hdetQ]
  exact (twoRestartPhaseCoordinateMap_analyticAt_base
    source hq a hdetQ).differentiableAt.hasFDerivAt

/-- The inverse-function theorem supplies the local intrinsic phase
chart. -/
noncomputable def twoRestartPhaseCoordinateHomeomorph
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (a : ℝ)
    (hcoprime : IsCoprime (source.P q) (source.Q q))
    (hdetQ :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0) :
    OpenPartialHomeomorph (TwoRestartPhaseCoefficientState r)
      (TwoRestartPhaseFactorState r) := by
  let hdiff : ContDiffAt ℝ ⊤ (twoRestartPhaseCoordinateMap source q)
      (twoRestartPhaseCoefficientBase source q a) :=
    (twoRestartPhaseCoordinateMap_analyticAt_base
      source hq a hdetQ).contDiffAt
  let hderiv :=
    hasFDerivAt_twoRestartPhaseCoordinateMap_equiv_base
      source hq a hcoprime hdetQ
  exact hdiff.toOpenPartialHomeomorph
    (twoRestartPhaseCoordinateMap source q) hderiv (by simp)

theorem twoRestartPhaseCoefficientBase_mem_coordinateHomeomorph_source
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (a : ℝ)
    (hcoprime : IsCoprime (source.P q) (source.Q q))
    (hdetQ :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0) :
    twoRestartPhaseCoefficientBase source q a ∈
      (twoRestartPhaseCoordinateHomeomorph
        source hq a hcoprime hdetQ).source := by
  let hdiff : ContDiffAt ℝ ⊤ (twoRestartPhaseCoordinateMap source q)
      (twoRestartPhaseCoefficientBase source q a) :=
    (twoRestartPhaseCoordinateMap_analyticAt_base
      source hq a hdetQ).contDiffAt
  let hderiv :=
    hasFDerivAt_twoRestartPhaseCoordinateMap_equiv_base
      source hq a hcoprime hdetQ
  exact hdiff.mem_toOpenPartialHomeomorph_source hderiv (by simp)

end

end ProofProject
