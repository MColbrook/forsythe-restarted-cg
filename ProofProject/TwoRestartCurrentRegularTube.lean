module

public import ProofProject.TwoRestartCurrentRealScaleAnalyticity

@[expose] public section


/-!
# Uniform regular collar for the current chart

All non-positivity hypotheses of the returned-weight decoder are open at the
retained `P` sheet. Positivity of the two vanishing external weights is kept
out of this lemma and is proved on the punctured real-scale collar.
-/

namespace ProofProject

noncomputable section

open Filter
open Polynomial
open scoped BigOperators Topology

local notation "TwoRestartWeight" => (fun r : ℕ ↦ (Fin (r + 4) → ℝ))

set_option maxHeartbeats 2400000 in
/-- Every output decoder hypothesis which is open at the retained `P` sheet
holds on one joint parameter-weight neighborhood. -/
theorem twoRestartCurrentOutputCoreRegularData_eventually
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    ∀ᶠ qw in nhds
        (configuration.source.parameter,
          twoRestartEmbeddedPhasePWeight configuration.source),
      TwoRestartCurrentOutputCoreRegularData configuration.source
        configuration.phase_coprime qw.1 qw.2 := by
  let source := configuration.source
  let q₀ := source.parameter
  let a₀ := source.germ.recovery q₀
  let wP := twoRestartEmbeddedPhasePWeight source
  let coreP := twoRestartPhasePWeight source q₀ a₀
  let p : ℝ × TwoRestartWeight r := (q₀, wP)
  let core : (ℝ × TwoRestartWeight r) → Fin (r + 2) → ℝ :=
    fun qw ↦ twoRestartCurrentNormalizeCoreWeight qw.2
  have hbase := twoRestartCurrentOutputCoreRegularData_base configuration
  have hbaseLocal : TwoRestartCurrentOutputCoreRegularData source
      configuration.phase_coprime q₀ wP := by
    simpa only [source, q₀, wP] using hbase
  have hnormalizedW :
      twoRestartCurrentNormalizeCoreWeight wP = coreP := by
    simpa only [q₀, a₀, wP, coreP] using
      twoRestartCurrentNormalizeCoreWeight_embeddedPhaseP source
  have hbaseDet :
      (finiteMomentGram r (source.germ.coreRoot q₀) coreP).det ≠ 0 := by
    simpa only [hnormalizedW] using hbaseLocal.gram_det_ne
  have hbaseScale :
      twoRestartRecoveredCoefficientScale source q₀ coreP
        (canonicalMonicPolynomial r (source.germ.coreRoot q₀) coreP) ≠ 0 := by
    simpa only [hnormalizedW] using hbaseLocal.recovered_scale_ne
  have hbaseEval : ∀ i : Fin (r + 2),
      (canonicalMonicPolynomial r (source.germ.coreRoot q₀) coreP).eval
        (source.germ.coreRoot q₀ i) ≠ 0 := by
    simpa only [hnormalizedW] using hbaseLocal.recovered_eval_ne
  have hq : AnalyticAt ℝ
      (fun qw : ℝ × TwoRestartWeight r ↦ qw.1) p := analyticAt_fst
  have hweight (i : Fin (r + 4)) : AnalyticAt ℝ
      (fun qw : ℝ × TwoRestartWeight r ↦ qw.2 i) p := by
    let proj : TwoRestartWeight r →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ Prod.snd) p
    exact (proj.analyticAt _).comp analyticAt_snd
  have hremaining : AnalyticAt ℝ
      (fun qw : ℝ × TwoRestartWeight r ↦
        1 - ∑ g : Fin 2, twoRestartUncastExternalWeight
          (qw.2 ∘ (twoRestartWeightIndexEquiv r).symm) g) p := by
    apply analyticAt_const.sub
    apply Finset.univ.analyticAt_fun_sum
    intro g _
    exact hweight _
  have hremainingBase :
      1 - ∑ g : Fin 2, twoRestartUncastExternalWeight
        (p.2 ∘ (twoRestartWeightIndexEquiv r).symm) g ≠ 0 := by
    simpa only [p, q₀, wP, source] using hbase.remaining_ne
  have hnormalize : AnalyticAt ℝ core p := by
    apply AnalyticAt.pi
    intro i
    change AnalyticAt ℝ
      (fun qw : ℝ × TwoRestartWeight r ↦
        qw.2 ((twoRestartWeightIndexEquiv r).symm
            (Fin.castAdd 2 i)) /
          (1 - ∑ g : Fin 2,
            qw.2 ((twoRestartWeightIndexEquiv r).symm
              (Fin.natAdd (r + 2) g)))) p
    exact (hweight _).div hremaining hremainingBase
  have hnormalizeBase : core p = coreP := by
    simpa only [core, p, q₀, a₀, wP, coreP] using
      twoRestartCurrentNormalizeCoreWeight_embeddedPhaseP source
  have hlam (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qw : ℝ × TwoRestartWeight r ↦
        source.germ.coreRoot qw.1 i) p := by
    exact (source.coreRoot_analyticAt i).comp
      (f := fun qw : ℝ × TwoRestartWeight r ↦ qw.1) hq
  have hw (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qw : ℝ × TwoRestartWeight r ↦ core qw i) p := by
    let proj : (Fin (r + 2) → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ core) p
    exact (proj.analyticAt _).comp hnormalize
  have adet : AnalyticAt ℝ
      (fun qw : ℝ × TwoRestartWeight r ↦
        (finiteMomentGram r (source.germ.coreRoot qw.1) (core qw)).det) p :=
    analyticAt_finiteMomentGram_comp_det r
      (fun qw : ℝ × TwoRestartWeight r ↦
        source.germ.coreRoot qw.1) core hlam hw
  have aeval (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qw : ℝ × TwoRestartWeight r ↦
        (canonicalMonicPolynomial r (source.germ.coreRoot qw.1)
          (core qw)).eval (source.germ.coreRoot qw.1 i)) p :=
    analyticAt_canonicalMonicPolynomial_comp_eval r
      (fun qw : ℝ × TwoRestartWeight r ↦
        source.germ.coreRoot qw.1) core
      (fun qw ↦ source.germ.coreRoot qw.1 i) hlam hw (hlam i)
      (by simpa only [p, hnormalizeBase] using hbaseDet)
  have adelta (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qw : ℝ × TwoRestartWeight r ↦
        (scalarHopfDelta source.germ.coreRoot qw.1).derivative.eval
          (source.germ.coreRoot qw.1 i)) p := by
    rw [show (fun qw : ℝ × TwoRestartWeight r ↦
        (scalarHopfDelta source.germ.coreRoot qw.1).derivative.eval
          (source.germ.coreRoot qw.1 i)) =
      fun qw ↦ ∏ j ∈ (Finset.univ.erase i),
        (source.germ.coreRoot qw.1 i - source.germ.coreRoot qw.1 j) by
      funext qw
      simpa only [scalarHopfDelta, Lagrange.nodal, eval_prod, eval_sub,
        eval_X, eval_C] using
        (Lagrange.eval_nodal_derivative_eval_node_eq
          (R := ℝ) (s := (Finset.univ : Finset (Fin (r + 2))))
          (v := source.germ.coreRoot qw.1) (Finset.mem_univ i))]
    apply Finset.analyticAt_fun_prod
    intro j _
    exact (hlam i).sub (hlam j)
  have aordinate (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qw : ℝ × TwoRestartWeight r ↦
        twoRestartWeightedPhaseOrdinate source qw.1 (core qw)
          (canonicalMonicPolynomial r (source.germ.coreRoot qw.1)
            (core qw)) i) p := by
    unfold twoRestartWeightedPhaseOrdinate
    exact ((hw i).mul (aeval i)).mul (adelta i)
  have hrootDiff :
      source.germ.coreRoot p.1 (1 : Fin (r + 2)) -
        source.germ.coreRoot p.1 (0 : Fin (r + 2)) ≠ 0 := by
    apply sub_ne_zero.mpr
    apply (source.coreRoot_injective_on source.parameter
      source.parameter_mem).ne
    intro h
    have := congrArg Fin.val h
    norm_num at this
  have ascale : AnalyticAt ℝ
      (fun qw : ℝ × TwoRestartWeight r ↦
        twoRestartRecoveredCoefficientScale source qw.1 (core qw)
          (canonicalMonicPolynomial r (source.germ.coreRoot qw.1)
            (core qw))) p := by
    unfold twoRestartRecoveredCoefficientScale
    exact ((aordinate 1).sub (aordinate 0)).div
      ((hlam 1).sub (hlam 0)) hrootDiff
  have acoefficient : AnalyticAt ℝ
      (fun qw : ℝ × TwoRestartWeight r ↦
        twoRestartPhaseWeightToCoefficientChart source qw.1
          (core qw)) p := by
    exact (twoRestartPhaseWeightToCoefficientChart_joint_analyticAt_base
      source).comp_of_eq (hq.prod hnormalize) (by
        apply Prod.ext
        · rfl
        · exact hnormalizeBase)
  have aphase : AnalyticAt ℝ
      (fun qw : ℝ × TwoRestartWeight r ↦
        (qw.1, twoRestartPhaseWeightToCoefficientChart source qw.1
          (core qw))) p := hq.prod acoefficient
  have eRemaining : ∀ᶠ qw in nhds p,
      1 - ∑ g : Fin 2, twoRestartUncastExternalWeight
        (qw.2 ∘ (twoRestartWeightIndexEquiv r).symm) g ≠ 0 :=
    hremaining.continuousAt.eventually_ne hremainingBase
  have eDet : ∀ᶠ qw in nhds p,
      (finiteMomentGram r (source.germ.coreRoot qw.1) (core qw)).det ≠ 0 := by
    apply adet.continuousAt.eventually_ne
    simpa only [p, hnormalizeBase] using hbaseDet
  have eScale : ∀ᶠ qw in nhds p,
      twoRestartRecoveredCoefficientScale source qw.1 (core qw)
        (canonicalMonicPolynomial r (source.germ.coreRoot qw.1)
          (core qw)) ≠ 0 := by
    apply ascale.continuousAt.eventually_ne
    simpa only [p, hnormalizeBase] using hbaseScale
  have eEval : ∀ᶠ qw in nhds p, ∀ i : Fin (r + 2),
      (canonicalMonicPolynomial r (source.germ.coreRoot qw.1)
        (core qw)).eval (source.germ.coreRoot qw.1 i) ≠ 0 := by
    rw [eventually_all]
    intro i
    apply (aeval i).continuousAt.eventually_ne
    simpa only [p, hnormalizeBase] using hbaseEval i
  have eSource : ∀ᶠ qw in nhds p,
      (qw.1, twoRestartPhaseWeightToCoefficientChart source qw.1
          (core qw)) ∈
        (twoRestartPhaseCoordinateJointHomeomorph
          source configuration.phase_coprime).source := by
    have ht : Tendsto
        (fun qw : ℝ × TwoRestartWeight r ↦
          (qw.1, twoRestartPhaseWeightToCoefficientChart source qw.1
            (core qw))) (nhds p)
        (nhds ((fun qw : ℝ × TwoRestartWeight r ↦
          (qw.1, twoRestartPhaseWeightToCoefficientChart source qw.1
            (core qw))) p)) := aphase.continuousAt
    exact ht.eventually
      ((twoRestartPhaseCoordinateJointHomeomorph
        source configuration.phase_coprime).open_source.mem_nhds (by
          simpa only [p, q₀, core, hnormalizeBase, source] using
            hbaseLocal.phase_source))
  change ∀ᶠ qw in nhds p, _
  filter_upwards [eRemaining, eDet, eScale, eEval, eSource] with
      qw hremaining' hdet hscale heval hsource
  exact {
    remaining_ne := hremaining'
    gram_det_ne := hdet
    recovered_scale_ne := hscale
    recovered_eval_ne := heval
    phase_source := hsource }

end

end ProofProject
