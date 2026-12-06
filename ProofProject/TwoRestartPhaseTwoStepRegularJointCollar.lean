module

public import ProofProject.TwoRestartPhaseTwoStepRegularCollar
public import ProofProject.TwoRestartFactorCoordinateJointAnalyticity

@[expose] public section


/-!
# Joint parameter collars for two-step phase regularity

This is the parameter-dependent companion of the fixed-sheet collar.  It
keeps every denominator used by the two monic squared-weight blocks nonzero
while both the source parameter and the nonlinear phase coordinates move.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

local notation "QCState" =>
  (fun r : ℕ ↦ (TwoRestartParameterCoefficientState r))
local notation "CoreWeight" => (fun r : ℕ ↦ (Fin (r + 2) → ℝ))

private theorem analyticAt_canonicalMonicEnergy_comp
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (r : ℕ) (lam w : E → ι → ℝ) {x : E}
    (hlam : ∀ i, AnalyticAt ℝ (fun y ↦ lam y i) x)
    (hw : ∀ i, AnalyticAt ℝ (fun y ↦ w y i) x)
    (hdet : (finiteMomentGram r (lam x) (w x)).det ≠ 0) :
    AnalyticAt ℝ (fun y ↦ canonicalMonicEnergy r (lam y) (w y)) x := by
  unfold canonicalMonicEnergy
  apply Finset.univ.analyticAt_fun_sum
  intro i _
  exact (hw i).mul
    ((analyticAt_canonicalMonicPolynomial_comp_eval
      r lam w (fun y ↦ lam y i) hlam hw (hlam i) hdet).pow 2)

set_option maxHeartbeats 16000000 in
/-- Joint open collar at the retained moving `P` sheet.  In particular, the
collar is uniform in the parameter rather than a family of fixed-parameter
neighborhoods. -/
theorem twoRestartPhaseTwoStepRegularData_eventually_joint_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hPzero : (source.P source.parameter).eval 0 ≠ 0)
    (hQzero : (source.Q source.parameter).eval 0 ≠ 0)
    (hdetP :
      (finiteMomentGram r (source.germ.coreRoot source.parameter)
        (scalarHopfPhaseWeightP source.Q source.germ.coreRoot source.parameter
          (source.germ.recovery source.parameter))).det ≠ 0)
    (hdetQ :
      (finiteMomentGram r (source.germ.coreRoot source.parameter)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot source.parameter
          (source.germ.recovery source.parameter))).det ≠ 0) :
    ∀ᶠ qc in nhds
        ((source.parameter,
          twoRestartPhaseCoefficientBase source source.parameter
            (source.germ.recovery source.parameter)) : QCState r),
      TwoRestartPhaseTwoStepRegularData source qc.1 qc.2 := by
  let q₀ := source.parameter
  let a₀ := source.germ.recovery q₀
  let c₀ := twoRestartPhaseCoefficientBase source q₀ a₀
  let p : QCState r := (q₀, c₀)
  let incoming : QCState r → ℝ[X] := fun qc ↦
    generalMonicPolynomial r qc.2.2
  let raw : QCState r → CoreWeight r := fun qc ↦
    twoRestartPhaseCoefficientRawWeight source qc.1 qc.2.1
      (incoming qc)
  let weight : QCState r → CoreWeight r := fun qc ↦
    twoRestartPhaseCoefficientChartToWeight source qc.1 qc.2
  let partnerRaw : QCState r → CoreWeight r := fun qc ↦
    twoRestartPhasePartnerRawWeight source qc.1 qc.2.1
      (incoming qc)
  let partnerLower : QCState r → Fin r → ℝ := fun qc ↦
    generalMonicCoefficients r (source.germ.coreRoot qc.1) (partnerRaw qc)
  let partner : QCState r → ℝ[X] := fun qc ↦
    twoRestartPhasePartnerPolynomial source qc.1 qc.2.1 (incoming qc)
  let successor : QCState r → TwoRestartPhaseCoefficientState r := fun qc ↦
    twoRestartPhaseSuccessorState source qc.1 qc.2
  let successorRaw : QCState r → CoreWeight r := fun qc ↦
    twoRestartPhaseCoefficientRawWeight source qc.1
      (successor qc).1 (generalMonicPolynomial r (successor qc).2)
  let successorWeight : QCState r → CoreWeight r := fun qc ↦
    twoRestartPhaseCoefficientChartToWeight source qc.1 (successor qc)
  have h₀ : TwoRestartPhaseTwoStepRegularData source q₀ c₀ := by
    exact (twoRestartPhaseTwoStepRegularData_eventually_base
      source source.parameter_mem hPzero hQzero hdetP hdetQ).self_of_nhds
  have hq : AnalyticAt ℝ (fun qc : QCState r ↦ qc.1) p := analyticAt_fst
  have ha : AnalyticAt ℝ (fun qc : QCState r ↦ qc.2.1) p := by
    change AnalyticAt ℝ (Prod.fst ∘ Prod.snd) p
    exact analyticAt_fst.comp analyticAt_snd
  have hc : AnalyticAt ℝ (fun qc : QCState r ↦ qc.2.2) p :=
    analyticAt_snd.comp analyticAt_snd
  have hcCoord (j : Fin r) : AnalyticAt ℝ
      (fun qc : QCState r ↦ qc.2.2 j) p := by
    let proj : (Fin r → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) j
    change AnalyticAt ℝ (proj ∘ Prod.snd ∘ Prod.snd) p
    exact (proj.analyticAt _).comp hc
  have hroot (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qc : QCState r ↦ source.germ.coreRoot qc.1 i) p := by
    change AnalyticAt ℝ ((fun q ↦ source.germ.coreRoot q i) ∘ Prod.fst) p
    exact (source.coreRoot_analyticAt i).comp
      (f := fun qc : QCState r ↦ qc.1) hq
  have hincomingEval (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qc : QCState r ↦
        (incoming qc).eval (source.germ.coreRoot qc.1 i)) p := by
    simp only [incoming, generalMonicPolynomial_eval, generalMonicEval,
      lowerPolynomialEval]
    exact ((hroot i).pow r).add
      (Finset.univ.analyticAt_fun_sum fun j _ ↦
        (hcCoord j).mul ((hroot i).pow (j : ℕ)))
  have hincomingZero : AnalyticAt ℝ
      (fun qc : QCState r ↦ (incoming qc).eval 0) p := by
    simp only [incoming, generalMonicPolynomial_eval, generalMonicEval,
      lowerPolynomialEval]
    exact analyticAt_const.add
      (Finset.univ.analyticAt_fun_sum fun j _ ↦
        (hcCoord j).mul analyticAt_const)
  have hdeltaDeriv (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qc : QCState r ↦
        (scalarHopfDelta source.germ.coreRoot qc.1).derivative.eval
          (source.germ.coreRoot qc.1 i)) p := by
    rw [show (fun qc : QCState r ↦
        (scalarHopfDelta source.germ.coreRoot qc.1).derivative.eval
          (source.germ.coreRoot qc.1 i)) =
      fun qc ↦ ∏ j ∈ (Finset.univ.erase i),
        (source.germ.coreRoot qc.1 i - source.germ.coreRoot qc.1 j) by
      funext qc
      simpa only [scalarHopfDelta, Lagrange.nodal, eval_prod, eval_sub,
        eval_X, eval_C] using
        (Lagrange.eval_nodal_derivative_eval_node_eq
          (R := ℝ) (s := (Finset.univ : Finset (Fin (r + 2))))
          (v := source.germ.coreRoot qc.1) (Finset.mem_univ i))]
    apply Finset.analyticAt_fun_prod
    intro j _
    exact (hroot i).sub (hroot j)
  have hrawCoord (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qc ↦ raw qc i) p := by
    have hden : (incoming p).eval (source.germ.coreRoot p.1 i) *
        (scalarHopfDelta source.germ.coreRoot p.1).derivative.eval
          (source.germ.coreRoot p.1 i) ≠ 0 :=
      mul_ne_zero (h₀.incoming_eval_ne i)
        (source.core_delta_derivative_ne_zero h₀.parameter_mem i)
    change AnalyticAt ℝ
      (fun qc : QCState r ↦
        (source.germ.coreRoot qc.1 i - qc.2.1) /
          ((incoming qc).eval (source.germ.coreRoot qc.1 i) *
            (scalarHopfDelta source.germ.coreRoot qc.1).derivative.eval
              (source.germ.coreRoot qc.1 i))) p
    exact ((hroot i).sub ha).div
      ((hincomingEval i).mul (hdeltaDeriv i)) hden
  have hrawSum : AnalyticAt ℝ (fun qc ↦ ∑ i, raw qc i) p :=
    Finset.univ.analyticAt_fun_sum fun i _ ↦ hrawCoord i
  have hweight : AnalyticAt ℝ weight p := by
    simpa only [weight, p, q₀, a₀, c₀] using
      twoRestartPhaseCoefficientChartToWeight_joint_analyticAt_base source
  have hweightCoord (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qc ↦ weight qc i) p := by
    let proj : CoreWeight r →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ weight) p
    exact (proj.analyticAt _).comp hweight
  have hweightDet : AnalyticAt ℝ
      (fun qc ↦ (finiteMomentGram r (source.germ.coreRoot qc.1)
        (weight qc)).det) p :=
    analyticAt_finiteMomentGram_comp_det r
      (fun qc : QCState r ↦ source.germ.coreRoot qc.1) weight hroot hweightCoord
  have hpartnerRawCoord (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qc ↦ partnerRaw qc i) p := by
    change AnalyticAt ℝ
      (fun qc : QCState r ↦ raw qc i *
        (incoming qc).eval (source.germ.coreRoot qc.1 i) ^ 2) p
    exact (hrawCoord i).mul ((hincomingEval i).pow 2)
  have hpartnerDet : AnalyticAt ℝ
      (fun qc ↦ (finiteMomentGram r (source.germ.coreRoot qc.1)
        (partnerRaw qc)).det) p :=
    analyticAt_finiteMomentGram_comp_det r
      (fun qc : QCState r ↦ source.germ.coreRoot qc.1) partnerRaw
      hroot hpartnerRawCoord
  have hpartnerLower : AnalyticAt ℝ partnerLower p :=
    analyticAt_generalMonicCoefficients_comp r
      (fun qc : QCState r ↦ source.germ.coreRoot qc.1) partnerRaw
      hroot hpartnerRawCoord h₀.partner_raw_det_ne
  have hpartnerLowerCoord (j : Fin r) : AnalyticAt ℝ
      (fun qc ↦ partnerLower qc j) p := by
    let proj : (Fin r → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) j
    change AnalyticAt ℝ (proj ∘ partnerLower) p
    exact (proj.analyticAt _).comp hpartnerLower
  have hpartnerEq (qc : QCState r) :
      partner qc = generalMonicPolynomial r (partnerLower qc) := by
    exact twoRestartPhasePartnerPolynomial_eq_generalMonicPolynomial
      source qc.1 qc.2
  have hpartnerEval (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qc ↦ (partner qc).eval (source.germ.coreRoot qc.1 i)) p := by
    rw [show (fun qc ↦ (partner qc).eval (source.germ.coreRoot qc.1 i)) =
      fun qc ↦ (generalMonicPolynomial r (partnerLower qc)).eval
        (source.germ.coreRoot qc.1 i) by funext qc; rw [hpartnerEq]]
    simp only [generalMonicPolynomial_eval, generalMonicEval,
      lowerPolynomialEval]
    exact ((hroot i).pow r).add
      (Finset.univ.analyticAt_fun_sum fun j _ ↦
        (hpartnerLowerCoord j).mul ((hroot i).pow (j : ℕ)))
  have hpartnerZero : AnalyticAt ℝ (fun qc ↦ (partner qc).eval 0) p := by
    rw [show (fun qc ↦ (partner qc).eval 0) =
      fun qc ↦ (generalMonicPolynomial r (partnerLower qc)).eval 0 by
        funext qc; rw [hpartnerEq]]
    simp only [generalMonicPolynomial_eval, generalMonicEval,
      lowerPolynomialEval]
    exact analyticAt_const.add
      (Finset.univ.analyticAt_fun_sum fun j _ ↦
        (hpartnerLowerCoord j).mul analyticAt_const)
  have hcoordinate : AnalyticAt ℝ
      (twoRestartPhaseCoordinateJointMap source) p := by
    simpa only [p, q₀, a₀, c₀] using
      twoRestartPhaseCoordinateJointMap_analyticAt_base source
  let iU : Fin r := ⟨0, by have hr := source.restart_ge_four; omega⟩
  let iC : Fin r := ⟨1, by have hr := source.restart_ge_four; omega⟩
  have hU : AnalyticAt ℝ (fun qc : QCState r ↦
      twoRestartPhaseFactorU
        (scalarHopfDelta source.germ.coreRoot qc.1) qc.2.1
        (incoming qc) (partner qc)) p := by
    let proj : QCState r →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) iU).comp
        ((ContinuousLinearMap.snd ℝ ℝ (Fin r → ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ
            (TwoRestartPhaseCoefficientState r)))
    have hp := (proj.analyticAt _).comp hcoordinate
    have heq : (proj ∘ twoRestartPhaseCoordinateJointMap source) =
        fun qc : QCState r ↦
          twoRestartPhaseFactorU
            (scalarHopfDelta source.germ.coreRoot qc.1) qc.2.1
            (incoming qc) (partner qc) := by
      funext qc
      simp [proj, iU, twoRestartPhaseCoordinateJointMap,
        twoRestartPhaseCoordinateMap,
        twoRestartPhaseIncomingPolynomial,
        twoRestartPhaseCoefficientPartner,
        twoRestartPhaseFactorCoordinates, incoming, partner]
    rw [← heq]
    exact hp
  have hC : AnalyticAt ℝ
      (fun qc : QCState r ↦ twoRestartGeneralFactorC source qc.1 qc.2) p := by
    let proj : QCState r →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) iC).comp
        ((ContinuousLinearMap.snd ℝ ℝ (Fin r → ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ
            (TwoRestartPhaseCoefficientState r)))
    have hp := (proj.analyticAt _).comp hcoordinate
    have heq : (proj ∘ twoRestartPhaseCoordinateJointMap source) =
        fun qc : QCState r ↦
          twoRestartGeneralFactorC source qc.1 qc.2 := by
      funext qc
      simp [proj, iC, twoRestartPhaseCoordinateJointMap,
        twoRestartPhaseCoordinateMap,
        twoRestartPhaseIncomingPolynomial,
        twoRestartPhaseCoefficientPartner,
        twoRestartPhaseFactorCoordinates,
        twoRestartGeneralFactorC]
    rw [← heq]
    exact hp
  have hdeltaAtRecovery : AnalyticAt ℝ
      (fun qc : QCState r ↦
        (scalarHopfDelta source.germ.coreRoot qc.1).eval qc.2.1) p := by
    simp only [scalarHopfDelta, eval_prod, eval_sub, eval_X, eval_C]
    apply Finset.analyticAt_fun_prod
    intro i _
    exact ha.sub (hroot i)
  have hsuccessor : AnalyticAt ℝ successor p := by
    have hfirst : AnalyticAt ℝ (fun qc : QCState r ↦
        qc.2.1 +
          (scalarHopfDelta source.germ.coreRoot qc.1).eval qc.2.1 *
            twoRestartPhaseFactorU
              (scalarHopfDelta source.germ.coreRoot qc.1) qc.2.1
              (incoming qc) (partner qc) /
            twoRestartGeneralFactorC source qc.1 qc.2) p :=
      ha.add ((hdeltaAtRecovery.mul hU).div hC h₀.factorC_ne)
    have hp := hfirst.prod hpartnerLower
    have heq : successor = fun qc : QCState r ↦
        (qc.2.1 +
          (scalarHopfDelta source.germ.coreRoot qc.1).eval qc.2.1 *
            twoRestartPhaseFactorU
              (scalarHopfDelta source.germ.coreRoot qc.1) qc.2.1
              (incoming qc) (partner qc) /
            twoRestartGeneralFactorC source qc.1 qc.2,
          partnerLower qc) := by
      funext qc
      simp [successor, twoRestartPhaseSuccessorState,
        twoRestartPhaseNextRecoveryRoot,
        twoRestartGeneralFactorC, incoming, partner, partnerLower,
        partnerRaw, twoRestartPhasePartnerLowerCoefficients,
        twoRestartPhasePartnerPolynomial_eq_generalMonicPolynomial]
    rw [heq]
    exact hp
  have hsuccessorFst : AnalyticAt ℝ (fun qc ↦ (successor qc).1) p :=
    analyticAt_fst.comp hsuccessor
  have hsuccessorSndCoord (j : Fin r) : AnalyticAt ℝ
      (fun qc ↦ (successor qc).2 j) p := by
    let proj : (Fin r → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) j
    change AnalyticAt ℝ ((proj ∘ Prod.snd) ∘ successor) p
    exact ((proj.analyticAt _).comp analyticAt_snd).comp hsuccessor
  have hsuccessorEval (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qc ↦ (generalMonicPolynomial r (successor qc).2).eval
        (source.germ.coreRoot qc.1 i)) p := by
    simp only [generalMonicPolynomial_eval, generalMonicEval,
      lowerPolynomialEval]
    exact ((hroot i).pow r).add
      (Finset.univ.analyticAt_fun_sum fun j _ ↦
        (hsuccessorSndCoord j).mul ((hroot i).pow (j : ℕ)))
  have hsuccessorRawCoord (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qc ↦ successorRaw qc i) p := by
    have hden :
        (generalMonicPolynomial r (successor p).2).eval
              (source.germ.coreRoot p.1 i) *
            (scalarHopfDelta source.germ.coreRoot p.1).derivative.eval
              (source.germ.coreRoot p.1 i) ≠ 0 := by
      rw [twoRestartPhaseSuccessorState_polynomial]
      exact mul_ne_zero (h₀.partner_eval_ne i)
        (source.core_delta_derivative_ne_zero h₀.parameter_mem i)
    change AnalyticAt ℝ
      (fun qc : QCState r ↦
        (source.germ.coreRoot qc.1 i - (successor qc).1) /
          ((generalMonicPolynomial r (successor qc).2).eval
              (source.germ.coreRoot qc.1 i) *
            (scalarHopfDelta source.germ.coreRoot qc.1).derivative.eval
              (source.germ.coreRoot qc.1 i))) p
    exact ((hroot i).sub hsuccessorFst).div
      ((hsuccessorEval i).mul (hdeltaDeriv i)) hden
  have hsuccessorRawSum : AnalyticAt ℝ (fun qc ↦ ∑ i, successorRaw qc i) p :=
    Finset.univ.analyticAt_fun_sum fun i _ ↦ hsuccessorRawCoord i
  have hsuccessorWeightCoord (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qc ↦ successorWeight qc i) p := by
    change AnalyticAt ℝ
      (fun qc : QCState r ↦
        (∑ j, successorRaw qc j)⁻¹ * successorRaw qc i) p
    exact (hsuccessorRawSum.inv h₀.successor_raw_sum_ne).mul
      (hsuccessorRawCoord i)
  have hsuccessorDet : AnalyticAt ℝ
      (fun qc ↦ (finiteMomentGram r (source.germ.coreRoot qc.1)
        (successorWeight qc)).det) p :=
    analyticAt_finiteMomentGram_comp_det r
      (fun qc : QCState r ↦ source.germ.coreRoot qc.1) successorWeight
      hroot hsuccessorWeightCoord
  have hincomingEnergy : AnalyticAt ℝ
      (fun qc ↦ canonicalMonicEnergy r (source.germ.coreRoot qc.1)
        (weight qc)) p :=
    analyticAt_canonicalMonicEnergy_comp r
      (fun qc : QCState r ↦ source.germ.coreRoot qc.1) weight
      hroot hweightCoord h₀.incoming_weight_det_ne
  have hsuccessorEnergy : AnalyticAt ℝ
      (fun qc ↦ canonicalMonicEnergy r (source.germ.coreRoot qc.1)
        (successorWeight qc)) p :=
    analyticAt_canonicalMonicEnergy_comp r
      (fun qc : QCState r ↦ source.germ.coreRoot qc.1) successorWeight
      hroot hsuccessorWeightCoord h₀.successor_weight_det_ne
  have eparameter : ∀ᶠ qc in nhds p, qc.1 ∈ source.parameterDomain :=
    hq.continuousAt.eventually source.parameterDomain_mem_nhds
  have eincomingEval : ∀ᶠ qc in nhds p, ∀ i : Fin (r + 2),
      (incoming qc).eval (source.germ.coreRoot qc.1 i) ≠ 0 := by
    rw [eventually_all]
    intro i
    exact (hincomingEval i).continuousAt.eventually_ne (h₀.incoming_eval_ne i)
  have epartnerEval : ∀ᶠ qc in nhds p, ∀ i : Fin (r + 2),
      (partner qc).eval (source.germ.coreRoot qc.1 i) ≠ 0 := by
    rw [eventually_all]
    intro i
    exact (hpartnerEval i).continuousAt.eventually_ne (h₀.partner_eval_ne i)
  filter_upwards [eparameter, eincomingEval,
      hincomingZero.continuousAt.eventually_ne h₀.incoming_zero_ne,
      hrawSum.continuousAt.eventually_ne h₀.incoming_raw_sum_ne,
      hweightDet.continuousAt.eventually_ne h₀.incoming_weight_det_ne,
      hpartnerDet.continuousAt.eventually_ne h₀.partner_raw_det_ne,
      hC.continuousAt.eventually_ne h₀.factorC_ne,
      epartnerEval,
      hpartnerZero.continuousAt.eventually_ne h₀.partner_zero_ne,
      hsuccessorRawSum.continuousAt.eventually_ne h₀.successor_raw_sum_ne,
      hsuccessorDet.continuousAt.eventually_ne h₀.successor_weight_det_ne,
      hincomingEnergy.continuousAt.eventually_ne h₀.incoming_energy_ne,
      hsuccessorEnergy.continuousAt.eventually_ne h₀.successor_energy_ne] with
      qc hparam hinEval hinZero hraw hdet hpartnerDet hfactorC
        hpartnerEval hpartnerZero hnextRaw hnextDet henergy hnextEnergy
  exact {
    parameter_mem := hparam
    incoming_eval_ne := hinEval
    incoming_zero_ne := hinZero
    incoming_raw_sum_ne := hraw
    incoming_weight_det_ne := hdet
    partner_raw_det_ne := hpartnerDet
    factorC_ne := hfactorC
    partner_eval_ne := hpartnerEval
    partner_zero_ne := hpartnerZero
    successor_raw_sum_ne := hnextRaw
    successor_weight_det_ne := hnextDet
    incoming_energy_ne := henergy
    successor_energy_ne := hnextEnergy }

end

end ProofProject
