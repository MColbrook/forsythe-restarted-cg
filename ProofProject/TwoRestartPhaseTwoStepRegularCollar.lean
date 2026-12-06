module

public import ProofProject.TwoRestartGeneralPureNormalDecodedReturn
public import ProofProject.TwoRestartGeneralPhaseAnalyticity

@[expose] public section


/-!
# Open two-step regular collars in the nonlinear phase chart

The algebraic hypotheses used by the decoded pure-normal column are open.
This file proves that fact uniformly in the restart length, first at an
arbitrary regular coefficient state and then at a moving `P(q)` sheet.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

local notation "CoeffState" =>
  (fun r : ℕ ↦ (TwoRestartPhaseCoefficientState r))
local notation "CoreWeight" => (fun r : ℕ ↦ (Fin (r + 2) → ℝ))

/-- The weighted-square swap is algebraic and does not require positivity
of either phase. -/
private theorem ScalarEqualityFactorConfiguration.phaseP_weighted_square_eq'
    {r : ℕ} (data : ScalarEqualityFactorConfiguration r)
    (hr : 2 ≤ r) (a : ℝ) (i : Fin (r + 2)) :
    data.phaseWeightP hr a i *
        data.P.eval (data.coreRoot hr i) ^ 2 =
      data.C0 * data.phaseWeightQ hr a i := by
  rw [ScalarEqualityFactorConfiguration.phaseWeightP,
    ScalarEqualityFactorConfiguration.phaseWeightQ,
    ← data.coreRoot_product_eq_C0 hr i]
  ring

private theorem ScalarEqualityFactorConfiguration.phaseQ_weighted_square_eq'
    {r : ℕ} (data : ScalarEqualityFactorConfiguration r)
    (hr : 2 ≤ r) (a : ℝ) (i : Fin (r + 2)) :
    data.phaseWeightQ hr a i *
        data.Q.eval (data.coreRoot hr i) ^ 2 =
      data.C0 * data.phaseWeightP hr a i := by
  rw [ScalarEqualityFactorConfiguration.phaseWeightP,
    ScalarEqualityFactorConfiguration.phaseWeightQ,
    ← data.coreRoot_product_eq_C0 hr i]
  ring

/-- The two moving scalar phases have the same nonzero canonical monic
energy, namely the source factor constant. -/
private theorem twoRestartPhaseP_canonicalMonicEnergy_eq_C0
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (a : ℝ)
    (hdetP :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightP source.Q source.germ.coreRoot q a)).det ≠ 0) :
    canonicalMonicEnergy r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightP source.Q source.germ.coreRoot q a) =
      source.C0 := by
  let factor := twoRestartScalarFactorAt source q hq
  have hphaseP (i : Fin (r + 2)) :
      scalarHopfPhaseWeightP source.Q source.germ.coreRoot q a i =
        factor.phaseWeightP source.restart_ge_two a i := by
    simpa only [twoRestartPhasePWeight] using
      twoRestartPhasePWeight_eq_factorWeight source hq a i
  have hphaseQ (i : Fin (r + 2)) :
      scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a i =
        factor.phaseWeightQ source.restart_ge_two a i := by
    simp only [ScalarEqualityFactorConfiguration.phaseWeightQ,
      scalarHopfPhaseWeightQ]
    rw [twoRestartScalarFactorAt_coreRoot source hq i,
      twoRestartScalarFactorAt_delta source hq]
    rfl
  have hcanonical : source.P q = canonicalMonicPolynomial r
      (source.germ.coreRoot q)
      (scalarHopfPhaseWeightP source.Q source.germ.coreRoot q a) := by
    have ht := twoRestartPhaseCoefficientPolynomial_eq_canonical
      (source := source) (q := q) (a := a) (A := source.P q)
      hq (source.P_monic_on q hq) (source.core_P_eval_ne_zero hq)
      (by
        simpa only [twoRestartPhasePWeight,
          (twoRestartPhaseCoefficientWeight_P_eq_phaseP
            source hq a).2] using hdetP)
    simpa only [twoRestartPhasePWeight,
      (twoRestartPhaseCoefficientWeight_P_eq_phaseP
        source hq a).2] using ht
  unfold canonicalMonicEnergy
  rw [← hcanonical]
  calc
    (∑ i : Fin (r + 2),
      scalarHopfPhaseWeightP source.Q source.germ.coreRoot q a i *
        (source.P q).eval (source.germ.coreRoot q i) ^ 2) =
      ∑ i : Fin (r + 2), source.C0 *
        scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hphaseP i, hphaseQ i]
        rw [← twoRestartScalarFactorAt_coreRoot source hq i]
        change factor.phaseWeightP source.restart_ge_two a i *
            factor.P.eval (factor.coreRoot source.restart_ge_two i) ^ 2 =
          factor.C0 * factor.phaseWeightQ source.restart_ge_two a i
        exact factor.phaseP_weighted_square_eq' source.restart_ge_two a i
    _ = source.C0 * ∑ i : Fin (r + 2),
        scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a i := by
      rw [Finset.mul_sum]
    _ = source.C0 := by
      rw [Finset.sum_congr rfl (fun i _ ↦ hphaseQ i),
        factor.phaseWeightQ_sum_eq_one, mul_one]

private theorem twoRestartPhaseQ_canonicalMonicEnergy_eq_C0
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (a : ℝ)
    (hdetQ :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0) :
    canonicalMonicEnergy r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a) =
      source.C0 := by
  let factor := twoRestartScalarFactorAt source q hq
  have hphaseP (i : Fin (r + 2)) :
      scalarHopfPhaseWeightP source.Q source.germ.coreRoot q a i =
        factor.phaseWeightP source.restart_ge_two a i := by
    simpa only [twoRestartPhasePWeight] using
      twoRestartPhasePWeight_eq_factorWeight source hq a i
  have hphaseQ (i : Fin (r + 2)) :
      scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a i =
        factor.phaseWeightQ source.restart_ge_two a i := by
    simp only [ScalarEqualityFactorConfiguration.phaseWeightQ,
      scalarHopfPhaseWeightQ]
    rw [twoRestartScalarFactorAt_coreRoot source hq i,
      twoRestartScalarFactorAt_delta source hq]
    rfl
  have hcanonical : source.Q q = canonicalMonicPolynomial r
      (source.germ.coreRoot q)
      (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a) := by
    have ht := twoRestartPhaseCoefficientPolynomial_eq_canonical
      (source := source) (q := q) (a := a) (A := source.Q q)
      hq (source.Q_monic_on q hq) (source.core_Q_eval_ne_zero hq)
      (by
        simpa only [(twoRestartPhaseCoefficientWeight_Q_eq_phaseQ
          source hq a).2] using hdetQ)
    simpa only [(twoRestartPhaseCoefficientWeight_Q_eq_phaseQ
      source hq a).2] using ht
  unfold canonicalMonicEnergy
  rw [← hcanonical]
  calc
    (∑ i : Fin (r + 2),
      scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a i *
        (source.Q q).eval (source.germ.coreRoot q i) ^ 2) =
      ∑ i : Fin (r + 2), source.C0 *
        scalarHopfPhaseWeightP source.Q source.germ.coreRoot q a i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hphaseQ i, hphaseP i]
        rw [← twoRestartScalarFactorAt_coreRoot source hq i]
        change factor.phaseWeightQ source.restart_ge_two a i *
            factor.Q.eval (factor.coreRoot source.restart_ge_two i) ^ 2 =
          factor.C0 * factor.phaseWeightP source.restart_ge_two a i
        exact factor.phaseQ_weighted_square_eq' source.restart_ge_two a i
    _ = source.C0 * ∑ i : Fin (r + 2),
        scalarHopfPhaseWeightP source.Q source.germ.coreRoot q a i := by
      rw [Finset.mul_sum]
    _ = source.C0 := by
      rw [Finset.sum_congr rfl (fun i _ ↦ hphaseP i),
        factor.phaseWeightP_sum_eq_one, mul_one]

set_option maxHeartbeats 12000000 in
/-- Every algebraic denominator needed by two successive monic blocks
persists on a neighborhood of an arbitrary regular coefficient state. -/
theorem twoRestartPhaseTwoStepRegularData_eventually_of_regular
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q : ℝ} {c₀ : CoeffState r}
    (h₀ : TwoRestartPhaseTwoStepRegularData source q c₀) :
    ∀ᶠ c in nhds c₀,
      TwoRestartPhaseTwoStepRegularData source q c := by
  let raw : CoeffState r → CoreWeight r := fun c ↦
    twoRestartPhaseCoefficientRawWeight source q c.1
      (generalMonicPolynomial r c.2)
  let weight : CoeffState r → CoreWeight r :=
    twoRestartPhaseCoefficientChartToWeight source q
  let partnerRaw : CoeffState r → CoreWeight r := fun c ↦
    twoRestartPhasePartnerRawWeight source q c.1
      (generalMonicPolynomial r c.2)
  let partnerLower : CoeffState r → Fin r → ℝ :=
    twoRestartPhasePartnerLowerCoefficients source q
  let successor : CoeffState r → CoeffState r :=
    twoRestartPhaseSuccessorState source q
  let successorRaw : CoeffState r → CoreWeight r := fun c ↦
    twoRestartPhaseCoefficientRawWeight source q
      (successor c).1 (generalMonicPolynomial r (successor c).2)
  let successorWeight : CoeffState r → CoreWeight r := fun c ↦
    twoRestartPhaseCoefficientChartToWeight source q (successor c)
  have hIncomingEval (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun c : CoeffState r ↦
        (generalMonicPolynomial r c.2).eval (source.germ.coreRoot q i)) c₀ := by
    simp only [generalMonicPolynomial_eval, generalMonicEval,
      lowerPolynomialEval]
    apply analyticAt_const.add
    apply Finset.univ.analyticAt_fun_sum
    intro j _
    let proj : (Fin r → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    have hc : AnalyticAt ℝ (fun c : CoeffState r ↦ c.2 j) c₀ := by
      change AnalyticAt ℝ (proj ∘ fun c : CoeffState r ↦ c.2) c₀
      exact (proj.analyticAt c₀.2).comp analyticAt_snd
    exact hc.mul analyticAt_const
  have hIncomingZero : AnalyticAt ℝ
      (fun c : CoeffState r ↦ (generalMonicPolynomial r c.2).eval 0) c₀ := by
    simp only [generalMonicPolynomial_eval, generalMonicEval,
      lowerPolynomialEval]
    apply analyticAt_const.add
    apply Finset.univ.analyticAt_fun_sum
    intro j _
    let proj : (Fin r → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    have hc : AnalyticAt ℝ (fun c : CoeffState r ↦ c.2 j) c₀ := by
      change AnalyticAt ℝ (proj ∘ fun c : CoeffState r ↦ c.2) c₀
      exact (proj.analyticAt c₀.2).comp analyticAt_snd
    exact hc.mul analyticAt_const
  have hRawCoord (i : Fin (r + 2)) :
      AnalyticAt ℝ (fun c ↦ raw c i) c₀ := by
    have hden :
        (generalMonicPolynomial r c₀.2).eval (source.germ.coreRoot q i) *
          (scalarHopfDelta source.germ.coreRoot q).derivative.eval
            (source.germ.coreRoot q i) ≠ 0 :=
      mul_ne_zero (h₀.incoming_eval_ne i)
        (source.core_delta_derivative_ne_zero h₀.parameter_mem i)
    change AnalyticAt ℝ
      (fun c : CoeffState r ↦
        (source.germ.coreRoot q i - c.1) /
          ((generalMonicPolynomial r c.2).eval (source.germ.coreRoot q i) *
            (scalarHopfDelta source.germ.coreRoot q).derivative.eval
              (source.germ.coreRoot q i))) c₀
    exact (analyticAt_const.sub analyticAt_fst).div
      ((hIncomingEval i).mul analyticAt_const) hden
  have hRawSum : AnalyticAt ℝ (fun c ↦ ∑ i, raw c i) c₀ :=
    Finset.univ.analyticAt_fun_sum fun i _ ↦ hRawCoord i
  have hWeight : AnalyticAt ℝ weight c₀ := by
    simpa only [weight] using
      twoRestartPhaseCoefficientChartToWeight_analyticAt
        h₀.parameter_mem h₀.incoming_eval_ne h₀.incoming_raw_sum_ne
  have hWeightCoord (i : Fin (r + 2)) :
      AnalyticAt ℝ (fun c ↦ weight c i) c₀ := by
    let proj : CoreWeight r →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ weight) c₀
    exact (proj.analyticAt _).comp hWeight
  have hWeightDet : AnalyticAt ℝ
      (fun c ↦ (finiteMomentGram r (source.germ.coreRoot q)
        (weight c)).det) c₀ :=
    analyticAt_finiteMomentGram_comp_det r
      (fun _ : CoeffState r ↦ source.germ.coreRoot q) weight
      (fun _ ↦ analyticAt_const) hWeightCoord
  have hPartnerRaw : AnalyticAt ℝ partnerRaw c₀ := by
    simpa only [partnerRaw] using
      twoRestartPhasePartnerRawWeight_analyticAt_of_eval_ne
        source h₀.parameter_mem c₀ h₀.incoming_eval_ne
  have hPartnerRawCoord (i : Fin (r + 2)) :
      AnalyticAt ℝ (fun c ↦ partnerRaw c i) c₀ := by
    let proj : CoreWeight r →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ partnerRaw) c₀
    exact (proj.analyticAt _).comp hPartnerRaw
  have hPartnerDet : AnalyticAt ℝ
      (fun c ↦ (finiteMomentGram r (source.germ.coreRoot q)
        (partnerRaw c)).det) c₀ :=
    analyticAt_finiteMomentGram_comp_det r
      (fun _ : CoeffState r ↦ source.germ.coreRoot q) partnerRaw
      (fun _ ↦ analyticAt_const) hPartnerRawCoord
  have hPartnerLower : AnalyticAt ℝ partnerLower c₀ := by
    simpa only [partnerLower] using
      twoRestartPhasePartnerLowerCoefficients_analyticAt_of_regular
        source h₀.parameter_mem c₀ h₀.incoming_eval_ne
          h₀.partner_raw_det_ne
  have hPartnerLowerCoord (j : Fin r) :
      AnalyticAt ℝ (fun c ↦ partnerLower c j) c₀ := by
    let proj : (Fin r → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    change AnalyticAt ℝ (proj ∘ partnerLower) c₀
    exact (proj.analyticAt _).comp hPartnerLower
  have hPartnerEval (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun c : CoeffState r ↦
        (twoRestartPhasePartnerPolynomial source q c.1
          (generalMonicPolynomial r c.2)).eval
            (source.germ.coreRoot q i)) c₀ := by
    rw [show (fun c : CoeffState r ↦
        (twoRestartPhasePartnerPolynomial source q c.1
          (generalMonicPolynomial r c.2)).eval
            (source.germ.coreRoot q i)) =
      fun c ↦ (generalMonicPolynomial r (partnerLower c)).eval
        (source.germ.coreRoot q i) by
      funext c
      rw [twoRestartPhasePartnerPolynomial_eq_generalMonicPolynomial]]
    simp only [generalMonicPolynomial_eval, generalMonicEval,
      lowerPolynomialEval]
    apply analyticAt_const.add
    apply Finset.univ.analyticAt_fun_sum
    intro j _
    exact (hPartnerLowerCoord j).mul analyticAt_const
  have hPartnerZero : AnalyticAt ℝ
      (fun c : CoeffState r ↦
        (twoRestartPhasePartnerPolynomial source q c.1
          (generalMonicPolynomial r c.2)).eval 0) c₀ := by
    rw [show (fun c : CoeffState r ↦
        (twoRestartPhasePartnerPolynomial source q c.1
          (generalMonicPolynomial r c.2)).eval 0) =
      fun c ↦ (generalMonicPolynomial r (partnerLower c)).eval 0 by
      funext c
      rw [twoRestartPhasePartnerPolynomial_eq_generalMonicPolynomial]]
    simp only [generalMonicPolynomial_eval, generalMonicEval,
      lowerPolynomialEval]
    apply analyticAt_const.add
    apply Finset.univ.analyticAt_fun_sum
    intro j _
    exact (hPartnerLowerCoord j).mul analyticAt_const
  have hCoordinate : AnalyticAt ℝ
      (twoRestartPhaseCoordinateMap source q) c₀ :=
    twoRestartPhaseCoordinateMap_analyticAt_of_regular source
      h₀.parameter_mem c₀ h₀.incoming_eval_ne h₀.partner_raw_det_ne
  let iU : Fin r := ⟨0, by have hr := source.restart_ge_four; omega⟩
  let iC : Fin r := ⟨1, by have hr := source.restart_ge_four; omega⟩
  have hU : AnalyticAt ℝ (fun c : CoeffState r ↦
      twoRestartPhaseFactorU
        (scalarHopfDelta source.germ.coreRoot q) c.1
        (generalMonicPolynomial r c.2)
        (twoRestartPhasePartnerPolynomial source q c.1
          (generalMonicPolynomial r c.2))) c₀ := by
    let proj : TwoRestartPhaseFactorState r →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) iU).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin r → ℝ))
    have hp := (proj.analyticAt _).comp hCoordinate
    have heq : (proj ∘ twoRestartPhaseCoordinateMap source q) =
        fun c : CoeffState r ↦
          twoRestartPhaseFactorU
            (scalarHopfDelta source.germ.coreRoot q) c.1
            (generalMonicPolynomial r c.2)
            (twoRestartPhasePartnerPolynomial source q c.1
              (generalMonicPolynomial r c.2)) := by
      funext c
      simp [proj, iU, twoRestartPhaseCoordinateMap,
        twoRestartPhaseIncomingPolynomial,
        twoRestartPhaseCoefficientPartner,
        twoRestartPhaseFactorCoordinates]
    rw [← heq]
    exact hp
  have hFactorC : AnalyticAt ℝ
      (twoRestartGeneralFactorC source q) c₀ := by
    let proj : TwoRestartPhaseFactorState r →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) iC).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin r → ℝ))
    have hp := (proj.analyticAt _).comp hCoordinate
    have heq : (proj ∘ twoRestartPhaseCoordinateMap source q) =
        twoRestartGeneralFactorC source q := by
      funext c
      simp [proj, iC, twoRestartPhaseCoordinateMap,
        twoRestartPhaseIncomingPolynomial,
        twoRestartPhaseCoefficientPartner,
        twoRestartPhaseFactorCoordinates,
        twoRestartGeneralFactorC]
    rw [← heq]
    exact hp
  have hSuccessor : AnalyticAt ℝ successor c₀ := by
    have hDeltaEval : AnalyticAt ℝ (fun c : CoeffState r ↦
        (scalarHopfDelta source.germ.coreRoot q).eval c.1) c₀ := by
      simp only [scalarHopfDelta, eval_prod, eval_sub, eval_X, eval_C]
      apply Finset.analyticAt_fun_prod
      intro i _
      exact analyticAt_fst.sub analyticAt_const
    have hfirst : AnalyticAt ℝ (fun c : CoeffState r ↦
        c.1 + (scalarHopfDelta source.germ.coreRoot q).eval c.1 *
          twoRestartPhaseFactorU
            (scalarHopfDelta source.germ.coreRoot q) c.1
            (generalMonicPolynomial r c.2)
            (twoRestartPhasePartnerPolynomial source q c.1
              (generalMonicPolynomial r c.2)) /
          twoRestartGeneralFactorC source q c) c₀ := by
      exact analyticAt_fst.add
        ((hDeltaEval.mul hU).div hFactorC h₀.factorC_ne)
    have hp := hfirst.prod hPartnerLower
    have heq : successor = fun c : CoeffState r ↦
        (c.1 + (scalarHopfDelta source.germ.coreRoot q).eval c.1 *
            twoRestartPhaseFactorU
              (scalarHopfDelta source.germ.coreRoot q) c.1
              (generalMonicPolynomial r c.2)
              (twoRestartPhasePartnerPolynomial source q c.1
                (generalMonicPolynomial r c.2)) /
            twoRestartGeneralFactorC source q c,
          partnerLower c) := by
      funext c
      simp [successor, twoRestartPhaseSuccessorState,
        twoRestartPhaseNextRecoveryRoot,
        twoRestartGeneralFactorC,
        twoRestartPhasePartnerPolynomial_eq_generalMonicPolynomial,
        partnerLower]
    rw [heq]
    exact hp
  have hSuccessorFst : AnalyticAt ℝ (fun c ↦ (successor c).1) c₀ :=
    analyticAt_fst.comp hSuccessor
  have hSuccessorSndCoord (j : Fin r) :
      AnalyticAt ℝ (fun c ↦ (successor c).2 j) c₀ := by
    let proj : (Fin r → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    change AnalyticAt ℝ ((proj ∘ Prod.snd) ∘ successor) c₀
    exact ((proj.analyticAt _).comp analyticAt_snd).comp hSuccessor
  have hSuccessorEval (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun c ↦ (generalMonicPolynomial r (successor c).2).eval
        (source.germ.coreRoot q i)) c₀ := by
    simp only [generalMonicPolynomial_eval, generalMonicEval,
      lowerPolynomialEval]
    apply analyticAt_const.add
    apply Finset.univ.analyticAt_fun_sum
    intro j _
    exact (hSuccessorSndCoord j).mul analyticAt_const
  have hSuccessorRawCoord (i : Fin (r + 2)) :
      AnalyticAt ℝ (fun c ↦ successorRaw c i) c₀ := by
    have hden :
        (generalMonicPolynomial r (successor c₀).2).eval
              (source.germ.coreRoot q i) *
            (scalarHopfDelta source.germ.coreRoot q).derivative.eval
              (source.germ.coreRoot q i) ≠ 0 := by
      rw [show generalMonicPolynomial r (successor c₀).2 =
          twoRestartPhasePartnerPolynomial source q c₀.1
            (generalMonicPolynomial r c₀.2) by
        exact twoRestartPhaseSuccessorState_polynomial source q c₀]
      exact mul_ne_zero (h₀.partner_eval_ne i)
        (source.core_delta_derivative_ne_zero h₀.parameter_mem i)
    change AnalyticAt ℝ
      (fun c : CoeffState r ↦
        (source.germ.coreRoot q i - (successor c).1) /
          ((generalMonicPolynomial r (successor c).2).eval
              (source.germ.coreRoot q i) *
            (scalarHopfDelta source.germ.coreRoot q).derivative.eval
              (source.germ.coreRoot q i))) c₀
    exact (analyticAt_const.sub hSuccessorFst).div
      ((hSuccessorEval i).mul analyticAt_const) hden
  have hSuccessorRawSum : AnalyticAt ℝ
      (fun c ↦ ∑ i, successorRaw c i) c₀ :=
    Finset.univ.analyticAt_fun_sum fun i _ ↦ hSuccessorRawCoord i
  have hSuccessorWeight : AnalyticAt ℝ successorWeight c₀ := by
    have ha := twoRestartPhaseCoefficientChartToWeight_analyticAt
      h₀.parameter_mem
      (c := successor c₀)
      (by
        intro i
        rw [twoRestartPhaseSuccessorState_polynomial]
        exact h₀.partner_eval_ne i)
      (by simpa only [successorRaw, successor] using h₀.successor_raw_sum_ne)
    exact ha.comp hSuccessor
  have hSuccessorWeightCoord (i : Fin (r + 2)) :
      AnalyticAt ℝ (fun c ↦ successorWeight c i) c₀ := by
    let proj : CoreWeight r →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ successorWeight) c₀
    exact (proj.analyticAt _).comp hSuccessorWeight
  have hSuccessorDet : AnalyticAt ℝ
      (fun c ↦ (finiteMomentGram r (source.germ.coreRoot q)
        (successorWeight c)).det) c₀ :=
    analyticAt_finiteMomentGram_comp_det r
      (fun _ : CoeffState r ↦ source.germ.coreRoot q) successorWeight
      (fun _ ↦ analyticAt_const) hSuccessorWeightCoord
  have hIncomingEnergy : AnalyticAt ℝ
      (fun c ↦ canonicalMonicEnergy r (source.germ.coreRoot q)
        (weight c)) c₀ :=
    (analyticAt_canonicalMonicEnergy r (source.germ.coreRoot q)
      h₀.incoming_weight_det_ne).comp hWeight
  have hSuccessorEnergy : AnalyticAt ℝ
      (fun c ↦ canonicalMonicEnergy r (source.germ.coreRoot q)
        (successorWeight c)) c₀ :=
    (analyticAt_canonicalMonicEnergy r (source.germ.coreRoot q)
      h₀.successor_weight_det_ne).comp
        (f := successorWeight) hSuccessorWeight
  have eIncomingEval : ∀ᶠ c in nhds c₀, ∀ i : Fin (r + 2),
      (generalMonicPolynomial r c.2).eval (source.germ.coreRoot q i) ≠ 0 := by
    rw [eventually_all]
    intro i
    exact (hIncomingEval i).continuousAt.eventually_ne
      (h₀.incoming_eval_ne i)
  have ePartnerEval : ∀ᶠ c in nhds c₀, ∀ i : Fin (r + 2),
      (twoRestartPhasePartnerPolynomial source q c.1
        (generalMonicPolynomial r c.2)).eval
          (source.germ.coreRoot q i) ≠ 0 := by
    rw [eventually_all]
    intro i
    exact (hPartnerEval i).continuousAt.eventually_ne (h₀.partner_eval_ne i)
  filter_upwards [eIncomingEval,
      hIncomingZero.continuousAt.eventually_ne h₀.incoming_zero_ne,
      hRawSum.continuousAt.eventually_ne h₀.incoming_raw_sum_ne,
      hWeightDet.continuousAt.eventually_ne h₀.incoming_weight_det_ne,
      hPartnerDet.continuousAt.eventually_ne h₀.partner_raw_det_ne,
      hFactorC.continuousAt.eventually_ne h₀.factorC_ne,
      ePartnerEval,
      hPartnerZero.continuousAt.eventually_ne h₀.partner_zero_ne,
      hSuccessorRawSum.continuousAt.eventually_ne h₀.successor_raw_sum_ne,
      hSuccessorDet.continuousAt.eventually_ne h₀.successor_weight_det_ne,
      hIncomingEnergy.continuousAt.eventually_ne h₀.incoming_energy_ne,
      hSuccessorEnergy.continuousAt.eventually_ne h₀.successor_energy_ne] with
      c hEval hZero hRaw hDet hPartnerDet hC hPartnerEval hPartnerZero
        hNextRaw hNextDet
        hEnergy hNextEnergy
  exact {
    parameter_mem := h₀.parameter_mem
    incoming_eval_ne := hEval
    incoming_zero_ne := hZero
    incoming_raw_sum_ne := hRaw
    incoming_weight_det_ne := hDet
    partner_raw_det_ne := hPartnerDet
    factorC_ne := hC
    partner_eval_ne := hPartnerEval
    partner_zero_ne := hPartnerZero
    successor_raw_sum_ne := hNextRaw
    successor_weight_det_ne := hNextDet
    incoming_energy_ne := hEnergy
    successor_energy_ne := hNextEnergy }

set_option maxHeartbeats 2400000 in
/-- The moving `P(q)` sheet itself has all two-step regular data whenever
the two phase Gram determinants and the two value-at-zero conditions are
nonzero. -/
private theorem twoRestartPhaseTwoStepRegularData_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q a : ℝ} (hq : q ∈ source.parameterDomain)
    (hPzero : (source.P q).eval 0 ≠ 0)
    (hQzero : (source.Q q).eval 0 ≠ 0)
    (hdetP :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightP source.Q source.germ.coreRoot q a)).det ≠ 0)
    (hdetQ :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0) :
    TwoRestartPhaseTwoStepRegularData source q
      (twoRestartPhaseCoefficientBase source q a) := by
  let c₀ := twoRestartPhaseCoefficientBase source q a
  let c₁ := twoRestartPhaseSuccessorState source q c₀
  let wP := twoRestartPhaseCoefficientChartToWeight source q c₀
  let wQ := twoRestartPhaseCoefficientChartToWeight source q c₁
  have hPpoly : generalMonicPolynomial r c₀.2 = source.P q := by
    dsimp only [c₀, twoRestartPhaseCoefficientBase]
    exact twoRestart_generalMonicPolynomial_lowerCoefficients_eq
      (lt_of_lt_of_le (by norm_num) source.restart_ge_four)
      (source.P_monic_on q hq)
  have hPeval : ∀ i : Fin (r + 2),
      (generalMonicPolynomial r c₀.2).eval (source.germ.coreRoot q i) ≠ 0 := by
    intro i
    rw [hPpoly]
    exact source.core_P_eval_ne_zero hq i
  have hrawP : (∑ i : Fin (r + 2),
      twoRestartPhaseCoefficientRawWeight source q c₀.1
        (generalMonicPolynomial r c₀.2) i) ≠ 0 := by
    have hc₀fst : c₀.1 = a := rfl
    rw [hc₀fst, hPpoly]
    exact twoRestartPhaseCoefficientRawWeight_P_sum_ne_zero source hq a
  have hwP : wP = scalarHopfPhaseWeightP
      source.Q source.germ.coreRoot q a := by
    simpa only [wP, c₀, twoRestartPhasePWeight] using
      twoRestartPhaseCoefficientChartToWeight_base source hq a
  have hdetW : (finiteMomentGram r (source.germ.coreRoot q) wP).det ≠ 0 := by
    rw [hwP]
    exact hdetP
  have hpartner :
      twoRestartPhasePartnerPolynomial source q c₀.1
          (generalMonicPolynomial r c₀.2) = source.Q q := by
    rw [hPpoly]
    simpa only [c₀, twoRestartPhaseCoefficientBase] using
      twoRestartPhasePartnerPolynomial_P_eq_Q source hq a hdetQ
  have hpartnerRaw :
      twoRestartPhasePartnerRawWeight source q c₀.1
          (generalMonicPolynomial r c₀.2) =
        scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a := by
    rw [hPpoly]
    simpa only [c₀, twoRestartPhaseCoefficientBase] using
      twoRestartPhasePartnerRawWeight_P_eq_phaseQ source hq a
  have hpartnerDet :
      (finiteMomentGram r (source.germ.coreRoot q)
        (twoRestartPhasePartnerRawWeight source q c₀.1
          (generalMonicPolynomial r c₀.2))).det ≠ 0 := by
    rw [hpartnerRaw]
    exact hdetQ
  have hmap := twoRestartPhaseCoordinateMap_base source hq a hdetQ
  have hU : twoRestartPhaseFactorU
      (scalarHopfDelta source.germ.coreRoot q) c₀.1
      (generalMonicPolynomial r c₀.2)
      (twoRestartPhasePartnerPolynomial source q c₀.1
        (generalMonicPolynomial r c₀.2)) = 0 := by
    have hu := congrFun (congrArg Prod.snd hmap)
      (⟨0, by have hr := source.restart_ge_four; omega⟩ : Fin r)
    simpa [c₀, twoRestartPhaseCoordinateMap,
      twoRestartPhaseIncomingPolynomial,
      twoRestartPhaseCoefficientPartner,
      twoRestartPhaseIntrinsicBase,
      twoRestartPhaseFactorCoordinates] using hu
  have hC : twoRestartGeneralFactorC source q c₀ = source.C0 := by
    have hc := congrFun (congrArg Prod.snd hmap)
      (⟨1, by have hr := source.restart_ge_four; omega⟩ : Fin r)
    simpa [c₀, twoRestartGeneralFactorC,
      twoRestartPhaseCoordinateMap,
      twoRestartPhaseIncomingPolynomial,
      twoRestartPhaseCoefficientPartner,
      twoRestartPhaseIntrinsicBase,
      twoRestartPhaseFactorCoordinates] using hc
  have hCne : twoRestartGeneralFactorC source q c₀ ≠ 0 := by
    rw [hC]
    exact source.C0_pos.ne'
  have hQeval : ∀ i : Fin (r + 2),
      (twoRestartPhasePartnerPolynomial source q c₀.1
        (generalMonicPolynomial r c₀.2)).eval
          (source.germ.coreRoot q i) ≠ 0 := by
    intro i
    rw [hpartner]
    exact source.core_Q_eval_ne_zero hq i
  have hc₁root : c₁.1 = a := by
    simpa only [c₁, c₀, twoRestartPhaseCoefficientBase] using
      twoRestartPhaseSuccessorState_fst_eq_of_factorU_zero
        hq hPeval hpartnerDet hCne hU
  have hc₁poly : generalMonicPolynomial r c₁.2 = source.Q q := by
    rw [show generalMonicPolynomial r c₁.2 =
        twoRestartPhasePartnerPolynomial source q c₀.1
          (generalMonicPolynomial r c₀.2) by
      exact twoRestartPhaseSuccessorState_polynomial source q c₀]
    exact hpartner
  have hrawQ : (∑ i : Fin (r + 2),
      twoRestartPhaseCoefficientRawWeight source q a
        (source.Q q) i) ≠ 0 := by
    have hnormalizer :=
      (twoRestartPhaseCoefficientWeight_Q_eq_phaseQ source hq a).1
    unfold twoRestartPhaseCoefficientNormalizer at hnormalizer
    intro hzero
    rw [hzero, inv_zero] at hnormalizer
    exact source.C0_pos.ne' hnormalizer.symm
  have hrawNext : (∑ i : Fin (r + 2),
      twoRestartPhaseCoefficientRawWeight source q c₁.1
        (generalMonicPolynomial r c₁.2) i) ≠ 0 := by
    rw [hc₁root, hc₁poly]
    exact hrawQ
  have hwQ : wQ = scalarHopfPhaseWeightQ
      source.P source.germ.coreRoot q a := by
    dsimp only [wQ]
    unfold twoRestartPhaseCoefficientChartToWeight
    rw [hc₁root, hc₁poly]
    exact (twoRestartPhaseCoefficientWeight_Q_eq_phaseQ source hq a).2
  have hdetNext :
      (finiteMomentGram r (source.germ.coreRoot q) wQ).det ≠ 0 := by
    rw [hwQ]
    exact hdetQ
  have henergyP : canonicalMonicEnergy r (source.germ.coreRoot q)
      (scalarHopfPhaseWeightP source.Q source.germ.coreRoot q a) ≠ 0 := by
    rw [twoRestartPhaseP_canonicalMonicEnergy_eq_C0
      source hq a hdetP]
    exact source.C0_pos.ne'
  have henergyQ : canonicalMonicEnergy r (source.germ.coreRoot q)
      (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a) ≠ 0 := by
    rw [twoRestartPhaseQ_canonicalMonicEnergy_eq_C0
      source hq a hdetQ]
    exact source.C0_pos.ne'
  have henergyPW : canonicalMonicEnergy r (source.germ.coreRoot q) wP ≠ 0 := by
    rw [hwP]
    exact henergyP
  have henergyQW : canonicalMonicEnergy r (source.germ.coreRoot q) wQ ≠ 0 := by
    rw [hwQ]
    exact henergyQ
  exact {
    parameter_mem := hq
    incoming_eval_ne := hPeval
    incoming_zero_ne := by
      change (generalMonicPolynomial r c₀.2).eval 0 ≠ 0
      rw [hPpoly]
      exact hPzero
    incoming_raw_sum_ne := hrawP
    incoming_weight_det_ne := hdetW
    partner_raw_det_ne := hpartnerDet
    factorC_ne := hCne
    partner_eval_ne := hQeval
    partner_zero_ne := by rw [hpartner]; exact hQzero
    successor_raw_sum_ne := hrawNext
    successor_weight_det_ne := hdetNext
    incoming_energy_ne := henergyPW
    successor_energy_ne := henergyQW }

/-- Caller-ready open collar at an arbitrary moving `P(q)` sheet. All
nonvanishing hypotheses are base-sheet conditions; no fixed restart
length or positivity neighborhood is assumed. -/
theorem twoRestartPhaseTwoStepRegularData_eventually_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q a : ℝ} (hq : q ∈ source.parameterDomain)
    (hPzero : (source.P q).eval 0 ≠ 0)
    (hQzero : (source.Q q).eval 0 ≠ 0)
    (hdetP :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightP source.Q source.germ.coreRoot q a)).det ≠ 0)
    (hdetQ :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0) :
    ∀ᶠ c in nhds (twoRestartPhaseCoefficientBase source q a),
      TwoRestartPhaseTwoStepRegularData source q c :=
  twoRestartPhaseTwoStepRegularData_eventually_of_regular
    (twoRestartPhaseTwoStepRegularData_base
      source hq hPzero hQzero hdetP hdetQ)

end

end ProofProject
