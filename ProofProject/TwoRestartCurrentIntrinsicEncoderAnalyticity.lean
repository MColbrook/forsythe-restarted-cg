module

public import ProofProject.TwoRestartCurrentIntrinsicAnalyticity

@[expose] public section


/-!
# Joint analyticity of the current intrinsic encoder
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

set_option maxHeartbeats 1200000 in
/-- The nonlinear intrinsic scalar encoder is jointly analytic at
the retained parameter and equilibrium. -/
theorem twoRestartCurrentIntrinsicChartToWeight_joint_analyticAt_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter)) :
    AnalyticAt ℝ
      (fun qz : TwoRestartParameterState r ↦
        twoRestartCurrentIntrinsicChartToWeight
          source hcoprime qz.1 qz.2)
      (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter) := by
  let z₀ := source.germ.equilibrium source.restart_ge_two source.parameter
  let p : TwoRestartParameterState r := (source.parameter, z₀)
  let c₀ := twoRestartPhaseCoefficientBase source source.parameter
    (source.germ.recovery source.parameter)
  have hq : AnalyticAt ℝ
      (fun qz : TwoRestartParameterState r ↦ qz.1) p := analyticAt_fst
  have hz : AnalyticAt ℝ
      (fun qz : TwoRestartParameterState r ↦ qz.2) p := analyticAt_snd
  have hzCoord (i : Fin (r + 3)) : AnalyticAt ℝ
      (fun qz : TwoRestartParameterState r ↦ qz.2 i) p := by
    let proj : (Fin (r + 3) → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ Prod.snd) p
    exact (proj.analyticAt _).comp analyticAt_snd
  have hraw : AnalyticAt ℝ
      (fun qz : TwoRestartParameterState r ↦
        twoRestartCurrentScalarToRawPhase source qz.1 qz.2) p := by
    simpa only [p, z₀] using
      twoRestartCurrentScalarToRawPhase_joint_analyticAt_base source
  have hpair : AnalyticAt ℝ
      (fun qz : TwoRestartParameterState r ↦
        (qz.1, twoRestartCurrentScalarToRawPhase
          source qz.1 qz.2)) p := hq.prod hraw
  have hdetQ := twoRestartPhasePartner_base_det_ne_zero source
  have hpairBase :
      (p.1, twoRestartCurrentScalarToRawPhase source p.1 p.2) =
        twoRestartPhaseCoordinateJointMap source
          (source.parameter, c₀) := by
    apply Prod.ext
    · rfl
    · rw [show p.1 = source.parameter by rfl,
        show p.2 = z₀ by rfl,
        twoRestartCurrentScalarToRawPhase_equilibrium]
      exact (twoRestartPhaseCoordinateMap_base source
        source.parameter_mem (source.germ.recovery source.parameter)
          hdetQ).symm
  have hcore : AnalyticAt ℝ
      (fun qz : TwoRestartParameterState r ↦
        twoRestartCurrentIntrinsicCoreChartToWeight source hcoprime
          qz.1 (twoRestartCurrentScalarToRawPhase
            source qz.1 qz.2)) p := by
    exact
      (twoRestartCurrentIntrinsicCoreChartToWeight_joint_analyticAt_base
        source hcoprime).comp_of_eq hpair hpairBase
  have hcoreCoord (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qz : TwoRestartParameterState r ↦
        twoRestartCurrentIntrinsicCoreChartToWeight source hcoprime
          qz.1 (twoRestartCurrentScalarToRawPhase
            source qz.1 qz.2) i) p := by
    let proj : (Fin (r + 2) → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ
      (proj ∘ fun qz : TwoRestartParameterState r ↦
        twoRestartCurrentIntrinsicCoreChartToWeight source hcoprime
          qz.1 (twoRestartCurrentScalarToRawPhase
            source qz.1 qz.2)) p
    exact (proj.analyticAt _).comp hcore
  have hphi (g : Fin 2) : AnalyticAt ℝ
      (fun qz : TwoRestartParameterState r ↦
        scalarHopfStatePhi qz.2 g) p := by
    let proj : (Fin (r + 3) → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ)
        (Fin.natAdd (r + 1) g)
    change AnalyticAt ℝ (proj ∘ Prod.snd) p
    exact (proj.analyticAt _).comp analyticAt_snd
  have hremaining : AnalyticAt ℝ
      (fun qz : TwoRestartParameterState r ↦
        twoRestartPhysicalRemainingMass qz.2) p := by
    unfold twoRestartPhysicalRemainingMass
    exact analyticAt_const.sub
      (Finset.univ.analyticAt_fun_sum fun g _ ↦ hphi g)
  have hmul {f g : TwoRestartParameterState r → ℝ}
      (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p) :
      AnalyticAt ℝ (fun x ↦ f x * g x) p := by
    apply (hf.mul hg).congr
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  have huncast : AnalyticAt ℝ
      (fun qz : TwoRestartParameterState r ↦
        twoRestartCurrentIntrinsicChartToUncastWeight
          source hcoprime qz.1 qz.2) p := by
    apply AnalyticAt.pi
    intro k
    refine Fin.addCases (motive := fun k ↦ AnalyticAt ℝ
      (fun qz : TwoRestartParameterState r ↦
        twoRestartCurrentIntrinsicChartToUncastWeight
          source hcoprime qz.1 qz.2 k) p) ?_ ?_ k
    · intro i
      simpa [twoRestartCurrentIntrinsicChartToUncastWeight] using
        hmul hremaining (hcoreCoord i)
    · intro g
      simpa [twoRestartCurrentIntrinsicChartToUncastWeight] using hphi g
  apply AnalyticAt.pi
  intro i
  let proj : TwoRestartUncastWeight r →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (twoRestartWeightIndexEquiv r i)
  change AnalyticAt ℝ
    (proj ∘ fun qz : TwoRestartParameterState r ↦
      twoRestartCurrentIntrinsicChartToUncastWeight
        source hcoprime qz.1 qz.2) p
  exact (proj.analyticAt _).comp huncast

end

end ProofProject
