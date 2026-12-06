module

public import ProofProject.TwoRestartParametricCoreRealizedCubicTube
public import ProofProject.TwoRestartPhysicalWeightedAnalyticity

@[expose] public section


/-!
# Core physical zero face and core first jet

The realized cubic theorem already forces the physical core defect and its
first derivative to vanish on the zero-external face.  External columns are
handled separately by the exact multiplier/return-column transport.
-/

namespace ProofProject

noncomputable section

open Asymptotics Filter

local notation "CoreDisplacement" => (fun r : ℕ ↦ (Fin r → ℝ))

/-- The physical core remainder vanishes at zero and has zero derivative in
every weight-one core direction, uniformly on a nearby moving sheet. -/
theorem twoRestartCurrentPhysicalRemainderCore_eventually_zero_coreFderiv
    {r : ℕ}
    (configuration : TwoRestartRealizedRegularHopfConfiguration r) :
    ∀ᶠ qa in nhds
        (configuration.source.parameter,
          configuration.source.germ.recovery configuration.source.parameter),
      twoRestartCurrentPhysicalRemainderCore configuration qa 0 = 0 ∧
      ∀ x : CoreDisplacement r,
        (fderiv ℝ
          (twoRestartCurrentPhysicalRemainderCore configuration qa) 0)
            (x, 0) = 0 := by
  filter_upwards [
    twoRestartCurrentPhysicalRemainders_eventually_analyticAt configuration,
    twoRestartCurrentPhysicalRemainderCore_zeroExternal_isBigO_cubic_eventually
      configuration] with qa hsmooth hcubic
  have hzero : twoRestartCurrentPhysicalRemainderCore configuration qa 0 = 0 := by
    have hz := hcubic.eq_zero_imp.self_of_nhds
    change twoRestartCurrentPhysicalRemainderCore configuration qa
      ((0 : CoreDisplacement r), (0 : Fin 2 → ℝ)) = 0
    exact hz (by simp)
  refine ⟨hzero, ?_⟩
  intro x
  let line : ℝ → CoreDisplacement r := fun t ↦ t • x
  let curve : ℝ → CoreDisplacement r := fun t ↦
    twoRestartCurrentPhysicalRemainderCore configuration qa (line t, 0)
  have hline : HasDerivAt line x 0 := by
    simpa [line] using (hasDerivAt_id (x := (0 : ℝ))).smul_const x
  have hlineZero : line 0 = 0 := by simp [line]
  have hlineTendsto : Tendsto line (nhds 0) (nhds 0) := by
    simpa only [hlineZero] using hline.continuousAt.tendsto
  have hright : (fun t : ℝ ↦ ‖line t‖ ^ 3) =O[nhds 0]
      (fun t : ℝ ↦ t ^ 3) := by
    apply IsBigO.of_bound (‖x‖ ^ 3)
    exact Filter.Eventually.of_forall fun t ↦ by
      simp [line, norm_smul, Real.norm_eq_abs, mul_pow, mul_comm]
  have hcurveO : curve =O[nhds 0] (fun t : ℝ ↦ t ^ 3) := by
    exact (hcubic.comp_tendsto hlineTendsto).trans hright
  have hcurveLittle : curve =o[nhds 0] (fun t : ℝ ↦ t) :=
    hcurveO.trans_isLittleO (isLittleO_pow_id (by norm_num : 1 < 3))
  have hcurveZero : curve 0 = 0 := by
    simp only [curve, hlineZero]
    exact hzero
  have hexplicit : HasDerivAt curve 0 0 := by
    apply HasDerivAt.of_isLittleO
    simpa only [hcurveZero, sub_zero, smul_zero] using hcurveLittle
  have hweightedLine : HasDerivAt
      (fun t : ℝ ↦ ((line t, (0 : Fin 2 → ℝ)))) (x, 0) 0 :=
    hline.prodMk (hasDerivAt_const 0 0)
  have hweightedZero :
      ((line 0, (0 : Fin 2 → ℝ))) = 0 := by
    simp [hlineZero]
  have hchain : HasDerivAt curve
      ((fderiv ℝ
        (twoRestartCurrentPhysicalRemainderCore configuration qa) 0)
          (x, 0)) 0 := by
    exact hsmooth.2.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hweightedLine hweightedZero.symm
  exact hchain.unique hexplicit

/-- The exact projected external column of the physical return gives cancellation of the full first jet. -/
theorem twoRestartCurrentPhysicalRemainderCore_eventually_fderiv_zero_of_externalColumn
    {r : ℕ}
    (configuration : TwoRestartRealizedRegularHopfConfiguration r)
    (hexternal : ∀ᶠ qa in nhds
        (configuration.source.parameter,
          configuration.source.germ.recovery configuration.source.parameter),
      ∀ e : Fin 2 → ℝ,
        (fderiv ℝ
          (fun w : CoreDisplacement r × (Fin 2 → ℝ) ↦
            twoRestartNormalVectorCLM configuration.source
              (twoRestartCurrentParametricPhysicalReturn
                configuration.regular qa w)) 0) (0, e) =
          twoRestartCurrentExternalCoreResponse
            configuration.source qa e) :
    ∀ᶠ qa in nhds
        (configuration.source.parameter,
          configuration.source.germ.recovery configuration.source.parameter),
      ∀ w : CoreDisplacement r × (Fin 2 → ℝ),
        (fderiv ℝ
          (twoRestartCurrentPhysicalRemainderCore configuration qa) 0) w = 0 := by
  let source := configuration.source
  have hreturnJoint :=
    twoRestartCurrentParametricPhysicalReturn_joint_analyticAt
      configuration.regular
  have htend : Tendsto (fun qa : ℝ × ℝ ↦
      ((qa, 0) : (ℝ × ℝ) ×
        (CoreDisplacement r × (Fin 2 → ℝ))))
      (nhds (source.parameter, source.germ.recovery source.parameter))
      (nhds (((source.parameter, source.germ.recovery source.parameter), 0) :
        (ℝ × ℝ) × (CoreDisplacement r × (Fin 2 → ℝ)))) := by
    change ContinuousAt (fun qa : ℝ × ℝ ↦
      ((qa, 0) : (ℝ × ℝ) ×
        (CoreDisplacement r × (Fin 2 → ℝ)))) _
    fun_prop
  have hreturn : ∀ᶠ qa in nhds
      (source.parameter, source.germ.recovery source.parameter),
      AnalyticAt ℝ
        (fun w : CoreDisplacement r × (Fin 2 → ℝ) ↦
          twoRestartNormalVectorCLM source
            (twoRestartCurrentParametricPhysicalReturn
              configuration.regular qa w)) 0 := by
    have hproj : AnalyticAt ℝ
        (fun qaw : (ℝ × ℝ) ×
            (CoreDisplacement r × (Fin 2 → ℝ)) ↦
          twoRestartNormalVectorCLM source
            (twoRestartCurrentParametricPhysicalReturn
              configuration.regular qaw.1 qaw.2))
        ((source.parameter, source.germ.recovery source.parameter), 0) :=
      ((twoRestartNormalVectorCLM source).analyticAt _).comp hreturnJoint
    have hslice (qa : ℝ × ℝ) : AnalyticAt ℝ
        (fun w : CoreDisplacement r × (Fin 2 → ℝ) ↦ (qa, w)) 0 :=
      analyticAt_const.prod analyticAt_id
    filter_upwards [htend.eventually hproj.eventually_analyticAt] with qa hqa
    exact hqa.comp (hslice qa)
  filter_upwards [
    twoRestartCurrentPhysicalRemainderCore_eventually_zero_coreFderiv
      configuration,
    twoRestartCurrentPhysicalRemainders_eventually_analyticAt configuration,
    hreturn, hexternal] with qa hcore hsmooth hretAnalytic hext
  intro w
  have hextDeriv :
      (fderiv ℝ
        (twoRestartCurrentPhysicalRemainderCore configuration qa) 0)
          ((0 : CoreDisplacement r), w.2) = 0 := by
    let line : ℝ → CoreDisplacement r × (Fin 2 → ℝ) :=
      fun s ↦ (0, s • w.2)
    have hline : HasDerivAt line (0, w.2) 0 := by
      exact (hasDerivAt_const 0 0).prodMk
        (by simpa using
          (hasDerivAt_id (x := (0 : ℝ))).smul_const w.2)
    have hlineZero : line 0 = 0 := by simp [line]
    have hreturned : HasDerivAt
        (fun s ↦ twoRestartNormalVectorCLM source
          (twoRestartCurrentParametricPhysicalReturn
            configuration.regular qa (line s)))
        (twoRestartCurrentExternalCoreResponse source qa w.2) 0 := by
      have hc := hretAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
        0 hline hlineZero.symm
      exact hc.congr_deriv (hext w.2)
    have hstate : HasDerivAt
        (fun s ↦ twoRestartNormalVectorCLM source
          (twoRestartCurrentParametricPhysicalState source qa (line s)))
        0 0 := by
      have heq : (fun s ↦ twoRestartNormalVectorCLM source
          (twoRestartCurrentParametricPhysicalState source qa (line s))) =
          fun _ ↦ twoRestartNormalVectorCLM source
            (twoRestartCurrentFixedSheetState source qa.1 qa.2) := by
        funext s
        funext i
        simp [line, twoRestartNormalVectorCLM_apply,
          twoRestartNormalVector,
          twoRestartCurrentParametricPhysicalState,
          twoRestartCurrentFixedSheetState]
      rw [heq]
      exact hasDerivAt_const 0 _
    have hquadratic : HasDerivAt
        (fun s ↦ (line s).1
            ⟨0, by have hr := source.restart_ge_four; omega⟩ ^ 2 •
          twoRestartCurrentStoredCoreQuadraticVector source qa) 0 0 := by
      have heq : (fun s ↦ (line s).1
            ⟨0, by have hr := source.restart_ge_four; omega⟩ ^ 2 •
          twoRestartCurrentStoredCoreQuadraticVector source qa) =
          fun _ ↦ 0 := by
        funext s
        simp [line]
      rw [heq]
      exact hasDerivAt_const 0 0
    have hresponse : HasDerivAt
        (fun s ↦ twoRestartCurrentExternalCoreResponse
          source qa (line s).2)
        (twoRestartCurrentExternalCoreResponse source qa w.2) 0 := by
      have heq : (fun s ↦ twoRestartCurrentExternalCoreResponse
          source qa (line s).2) =
          fun s ↦ s • twoRestartCurrentExternalCoreResponse
            source qa w.2 := by
        funext s
        unfold twoRestartCurrentExternalCoreResponse
        rw [← map_smul]
        congr 1
        change scalarHopfStateJoinCLM source.restart_ge_two
            ((0, ∑ g : Fin 2, scalarHopfNormalCoeff source.P source.Q
              source.germ.externalRoot qa.1 qa.2 g * (s • w.2) g),
              ((fun j ↦ ∑ g : Fin 2,
                source.germ.tangent qa.1 qa.2 g j * (s • w.2) g), 0)) =
          s • scalarHopfStateJoinCLM source.restart_ge_two
            ((0, ∑ g : Fin 2, scalarHopfNormalCoeff source.P source.Q
              source.germ.externalRoot qa.1 qa.2 g * w.2 g),
              ((fun j ↦ ∑ g : Fin 2,
                source.germ.tangent qa.1 qa.2 g j * w.2 g), 0))
        rw [← map_smul]
        congr 1
        apply Prod.ext
        · apply Prod.ext
          · simp
          · simp only [Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
            rw [Prod.smul_fst, Prod.smul_snd]
            simp only [smul_eq_mul]
            ring
        · apply Prod.ext
          · funext j
            simp only [Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
            rw [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply]
            simp only [smul_eq_mul]
            ring
          · simp
      rw [heq]
      simpa using (hasDerivAt_id (x := (0 : ℝ))).smul_const
        (twoRestartCurrentExternalCoreResponse source qa w.2)
    have hexplicit : HasDerivAt
        (fun s ↦ twoRestartCurrentPhysicalRemainderCore
          configuration qa (line s)) 0 0 := by
      have hc := (((hreturned.sub hstate).sub hquadratic).sub hresponse)
      have hderiv :
          twoRestartCurrentExternalCoreResponse source qa w.2 - 0 - 0 -
              twoRestartCurrentExternalCoreResponse source qa w.2 = 0 := by
        abel
      apply hc.congr_deriv hderiv
    have hchain : HasDerivAt
        (fun s ↦ twoRestartCurrentPhysicalRemainderCore
          configuration qa (line s))
        ((fderiv ℝ
          (twoRestartCurrentPhysicalRemainderCore configuration qa) 0)
            (0, w.2)) 0 :=
      hsmooth.2.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
        0 hline hlineZero.symm
    exact hchain.unique hexplicit
  let L := fderiv ℝ
    (twoRestartCurrentPhysicalRemainderCore configuration qa) 0
  have hsplit : w = (w.1, (0 : Fin 2 → ℝ)) +
      ((0 : CoreDisplacement r), w.2) := by
    ext <;> simp
  rw [show (fderiv ℝ
      (twoRestartCurrentPhysicalRemainderCore configuration qa) 0) w =
      L w by rfl, hsplit, map_add, hcore.2 w.1, hextDeriv, add_zero]

end

end ProofProject
