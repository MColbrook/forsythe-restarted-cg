module

public import ProofProject.TwoRestartPhysicalWeightedRemainders

@[expose] public section


/-!
# Joint analyticity of the physical weighted defects

This is the analytic half of the arbitrary-restart weighted Taylor
calculation. It is kept separate from the first-jet identities: the latter
use the exact normal and external columns, whereas the statements here use
only the analytic source data and the exact-return chart.
-/

namespace ProofProject

noncomputable section

open Filter

local notation "State" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))
local notation "CoreDisplacement" => (fun r : ℕ ↦ (Fin r → ℝ))
local notation "ExternalDisplacement" => (Fin 2 → ℝ)
local notation "WeightedDisplacement" =>
  (fun r : ℕ ↦ (CoreDisplacement r × ExternalDisplacement))
local notation "PhysicalParameter" =>
  (fun r : ℕ ↦ ((ℝ × ℝ) × WeightedDisplacement r))

/-- The source external normal coefficient is jointly analytic at the
retained parameter/recovery sheet. -/
theorem twoRestartNormalCoeff_analyticAt_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (g : Fin 2) :
    AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ scalarHopfNormalCoeff source.P source.Q
        source.germ.externalRoot qa.1 qa.2 g)
      (source.parameter, source.germ.recovery source.parameter) := by
  let p : ℝ × ℝ :=
    (source.parameter, source.germ.recovery source.parameter)
  let x : ℝ × ℝ → ℝ := fun qa ↦ source.germ.externalRoot qa.1 g
  have hx : AnalyticAt ℝ x p := by
    change AnalyticAt ℝ
      ((fun q ↦ source.germ.externalRoot q g) ∘ Prod.fst) p
    exact (source.externalRoot_analyticAt g).comp
      (f := Prod.fst) analyticAt_fst
  have hqx : AnalyticAt ℝ (fun qa : ℝ × ℝ ↦ (qa.1, x qa)) p :=
    analyticAt_fst.prod hx
  have hqa : AnalyticAt ℝ (fun qa : ℝ × ℝ ↦ (qa.1, qa.2)) p :=
    analyticAt_fst.prod analyticAt_snd
  have hPx : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ (source.P qa.1).eval (x qa)) p := by
    change AnalyticAt ℝ
      (parameterizedPolynomialEval source.P ∘
        fun qa : ℝ × ℝ ↦ (qa.1, x qa)) p
    exact (source.evalP_analyticAt
      (source.germ.externalRoot source.parameter g)).comp_of_eq hqx rfl
  have hQx : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ (source.Q qa.1).eval (x qa)) p := by
    change AnalyticAt ℝ
      (parameterizedPolynomialEval source.Q ∘
        fun qa : ℝ × ℝ ↦ (qa.1, x qa)) p
    exact (source.evalQ_analyticAt
      (source.germ.externalRoot source.parameter g)).comp_of_eq hqx rfl
  have hPa : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ (source.P qa.1).eval qa.2) p := by
    change AnalyticAt ℝ
      (parameterizedPolynomialEval source.P ∘
        fun qa : ℝ × ℝ ↦ (qa.1, qa.2)) p
    exact (source.evalP_analyticAt
      (source.germ.recovery source.parameter)).comp_of_eq hqa rfl
  have hQa : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ (source.Q qa.1).eval qa.2) p := by
    change AnalyticAt ℝ
      (parameterizedPolynomialEval source.Q ∘
        fun qa : ℝ × ℝ ↦ (qa.1, qa.2)) p
    exact (source.evalQ_analyticAt
      (source.germ.recovery source.parameter)).comp_of_eq hqa rfl
  have hxa : x p - p.2 ≠ 0 := by
    exact sub_ne_zero.mpr (by
      simpa [x, p] using source.recovery_external_ne g)
  unfold scalarHopfNormalCoeff
  exact ((analyticAt_const.mul hPx).div (hx.sub analyticAt_snd) hxa).mul
    ((hPx.div hPa source.P_recovery_ne).sub
      (hQx.div hQa source.Q_recovery_ne))

/-- Joint analyticity of the moving fixed-sheet physical insertion. -/
theorem twoRestartCurrentParametricPhysicalJointState_analyticAt
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    AnalyticAt ℝ
      (fun qaw : PhysicalParameter r ↦
        (qaw.1.1, twoRestartCurrentParametricPhysicalState
          configuration.source qaw.1 qaw.2))
      (((configuration.source.parameter,
          configuration.source.germ.recovery configuration.source.parameter),
        0) : PhysicalParameter r) := by
  let source := configuration.source
  let p : PhysicalParameter r :=
    ((source.parameter, source.germ.recovery source.parameter), 0)
  have hq : AnalyticAt ℝ (fun qaw : PhysicalParameter r ↦ qaw.1.1) p :=
    analyticAt_fst.comp analyticAt_fst
  have ha : AnalyticAt ℝ (fun qaw : PhysicalParameter r ↦ qaw.1.2) p :=
    analyticAt_snd.comp analyticAt_fst
  have hx (i : Fin r) : AnalyticAt ℝ
      (fun qaw : PhysicalParameter r ↦ qaw.2.1 i) p := by
    let proj : CoreDisplacement r →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    exact (proj.analyticAt _).comp (analyticAt_fst.comp analyticAt_snd)
  have he (g : Fin 2) : AnalyticAt ℝ
      (fun qaw : PhysicalParameter r ↦ qaw.2.2 g) p := by
    let proj : ExternalDisplacement →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) g
    exact (proj.analyticAt _).comp (analyticAt_snd.comp analyticAt_snd)
  have hequilibrium : AnalyticAt ℝ
      (source.germ.equilibrium source.restart_ge_two) source.parameter := by
    simpa [source.hopf_parameter, source.hopf_equilibrium_eq] using
      source.hopfFamily.equilibrium_analyticAt
  have hcritical (j : Fin (r - 1)) : AnalyticAt ℝ
      (fun qaw : PhysicalParameter r ↦ source.germ.criticalB qaw.1.1 j) p := by
    let proj : State r →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) ⟨(j : ℕ) + 2, by omega⟩
    have hcomp : AnalyticAt ℝ
        (fun qaw : PhysicalParameter r ↦
          source.germ.equilibrium source.restart_ge_two qaw.1.1) p :=
      by
        change AnalyticAt ℝ
          ((source.germ.equilibrium source.restart_ge_two) ∘
            fun qaw : PhysicalParameter r ↦ qaw.1.1) p
        exact hequilibrium.comp_of_eq hq rfl
    have hcoord : AnalyticAt ℝ
        (fun qaw : PhysicalParameter r ↦ scalarHopfStateB
          (source.germ.equilibrium source.restart_ge_two qaw.1.1) j) p := by
      change AnalyticAt ℝ
        (proj ∘ fun qaw : PhysicalParameter r ↦
          source.germ.equilibrium source.restart_ge_two qaw.1.1) p
      exact (proj.analyticAt _).comp hcomp
    simpa [ScalarHopfLeadingGerm.equilibrium] using hcoord
  have hB : AnalyticAt ℝ
      (fun qaw : PhysicalParameter r ↦ fun j : Fin (r - 1) ↦
        source.germ.criticalB qaw.1.1 j +
          qaw.2.1 ⟨(j : ℕ) + 1,
            by have hr := source.restart_ge_four; omega⟩) p := by
    apply AnalyticAt.pi
    intro j
    exact (hcritical j).add
      (hx ⟨(j : ℕ) + 1, by have hr := source.restart_ge_four; omega⟩)
  have hcore : AnalyticAt ℝ
      (fun qaw : PhysicalParameter r ↦
        qaw.2.1 ⟨0, by have hr := source.restart_ge_four; omega⟩) p :=
    hx ⟨0, by have hr := source.restart_ge_four; omega⟩
  have hext : AnalyticAt ℝ
      (fun qaw : PhysicalParameter r ↦ qaw.2.2) p :=
    analyticAt_snd.comp analyticAt_snd
  have hblocks : AnalyticAt ℝ
      (fun qaw : PhysicalParameter r ↦
        ((qaw.1.2,
          qaw.2.1 ⟨0, by have hr := source.restart_ge_four; omega⟩),
          ((fun j : Fin (r - 1) ↦ source.germ.criticalB qaw.1.1 j +
            qaw.2.1 ⟨(j : ℕ) + 1,
              by have hr := source.restart_ge_four; omega⟩), qaw.2.2))) p :=
    (ha.prod hcore).prod (hB.prod hext)
  have hstate : AnalyticAt ℝ
      (fun qaw : PhysicalParameter r ↦
        twoRestartCurrentParametricPhysicalState source qaw.1 qaw.2) p := by
    change AnalyticAt ℝ
      ((scalarHopfStateJoinCLM source.restart_ge_two) ∘
        fun qaw : PhysicalParameter r ↦
          ((qaw.1.2,
            qaw.2.1 ⟨0, by have hr := source.restart_ge_four; omega⟩),
            ((fun j : Fin (r - 1) ↦ source.germ.criticalB qaw.1.1 j +
              qaw.2.1 ⟨(j : ℕ) + 1,
                by have hr := source.restart_ge_four; omega⟩), qaw.2.2))) p
    exact ((scalarHopfStateJoinCLM source.restart_ge_two).analyticAt _).comp hblocks
  exact hq.prod hstate

@[simp] theorem twoRestartCurrentParametricPhysicalJointState_base
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    (configuration.source.parameter,
      twoRestartCurrentParametricPhysicalState configuration.source
        (configuration.source.parameter,
          configuration.source.germ.recovery configuration.source.parameter) 0) =
      (configuration.source.parameter,
        configuration.source.germ.equilibrium
          configuration.source.restart_ge_two configuration.source.parameter) := by
  rw [twoRestartCurrentParametricPhysicalState_zero]
  rfl

/-- The moving-sheet physical return is jointly analytic in
`((q,a),(x,e))` at the retained sheet. -/
theorem twoRestartCurrentParametricPhysicalReturn_joint_analyticAt
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    AnalyticAt ℝ
      (fun qaw : PhysicalParameter r ↦
        twoRestartCurrentParametricPhysicalReturn configuration qaw.1 qaw.2)
      (((configuration.source.parameter,
          configuration.source.germ.recovery configuration.source.parameter),
        0) : PhysicalParameter r) := by
  have hstate :=
    twoRestartCurrentParametricPhysicalJointState_analyticAt configuration
  change AnalyticAt ℝ
    (twoRestartCurrentIntrinsicPhysicalJointReturn
      configuration.source configuration.phase_coprime ∘
      fun qaw : PhysicalParameter r ↦
        (qaw.1.1, twoRestartCurrentParametricPhysicalState
          configuration.source qaw.1 qaw.2)) _
  exact (twoRestartCurrentIntrinsicPhysicalJointReturn_analyticAt_base
    configuration).comp_of_eq hstate
      (twoRestartCurrentParametricPhysicalJointState_base configuration)

/-- The retained external core columns vary analytically with `(q,a,e)`. -/
theorem twoRestartCurrentExternalCoreResponse_joint_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ExternalDisplacement ↦
        twoRestartCurrentExternalCoreResponse source qae.1 qae.2)
      (((source.parameter, source.germ.recovery source.parameter), 0) :
        (ℝ × ℝ) × ExternalDisplacement) := by
  let p : (ℝ × ℝ) × ExternalDisplacement :=
    ((source.parameter, source.germ.recovery source.parameter), 0)
  have hqa : AnalyticAt ℝ (fun qae : (ℝ × ℝ) × ExternalDisplacement ↦ qae.1) p :=
    analyticAt_fst
  have he (g : Fin 2) : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ExternalDisplacement ↦ qae.2 g) p := by
    let proj : ExternalDisplacement →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) g
    exact (proj.analyticAt _).comp analyticAt_snd
  have hnormal (g : Fin 2) : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ExternalDisplacement ↦
        scalarHopfNormalCoeff source.P source.Q source.germ.externalRoot
          qae.1.1 qae.1.2 g) p := by
    change AnalyticAt ℝ
      ((fun qa : ℝ × ℝ ↦ scalarHopfNormalCoeff source.P source.Q
        source.germ.externalRoot qa.1 qa.2 g) ∘ Prod.fst) p
    exact (twoRestartNormalCoeff_analyticAt_base source g).comp_of_eq
      hqa rfl
  have htangent (g : Fin 2) (j : Fin (r - 1)) : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ExternalDisplacement ↦
        source.germ.tangent qae.1.1 qae.1.2 g j) p := by
    change AnalyticAt ℝ
      ((fun qa : ℝ × ℝ ↦ source.germ.tangent qa.1 qa.2 g j) ∘ Prod.fst) p
    exact (source.tangent_analyticAt g j).comp_of_eq hqa rfl
  have hU : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ExternalDisplacement ↦
        ∑ g : Fin 2, scalarHopfNormalCoeff source.P source.Q
          source.germ.externalRoot qae.1.1 qae.1.2 g * qae.2 g) p :=
    Finset.univ.analyticAt_fun_sum fun g _ ↦ (hnormal g).mul (he g)
  have hB : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ExternalDisplacement ↦ fun j : Fin (r - 1) ↦
        ∑ g : Fin 2, source.germ.tangent qae.1.1 qae.1.2 g j * qae.2 g) p := by
    apply AnalyticAt.pi
    intro j
    exact Finset.univ.analyticAt_fun_sum fun g _ ↦ (htangent g j).mul (he g)
  have hstate : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ExternalDisplacement ↦
        scalarHopfStateJoin source.restart_ge_two 0
          (∑ g : Fin 2, scalarHopfNormalCoeff source.P source.Q
            source.germ.externalRoot qae.1.1 qae.1.2 g * qae.2 g)
          (fun j ↦ ∑ g : Fin 2,
            source.germ.tangent qae.1.1 qae.1.2 g j * qae.2 g) 0) p := by
    change AnalyticAt ℝ
      ((scalarHopfStateJoinCLM source.restart_ge_two) ∘
        fun qae : (ℝ × ℝ) × ExternalDisplacement ↦
          ((0, ∑ g : Fin 2, scalarHopfNormalCoeff source.P source.Q
            source.germ.externalRoot qae.1.1 qae.1.2 g * qae.2 g),
            ((fun j ↦ ∑ g : Fin 2,
              source.germ.tangent qae.1.1 qae.1.2 g j * qae.2 g), 0))) p
    exact ((scalarHopfStateJoinCLM source.restart_ge_two).analyticAt _).comp
      ((analyticAt_const.prod hU).prod (hB.prod analyticAt_const))
  change AnalyticAt ℝ
    ((twoRestartNormalVectorCLM source) ∘
      fun qae : (ℝ × ℝ) × ExternalDisplacement ↦
        scalarHopfStateJoin source.restart_ge_two 0
          (∑ g : Fin 2, scalarHopfNormalCoeff source.P source.Q
            source.germ.externalRoot qae.1.1 qae.1.2 g * qae.2 g)
          (fun j ↦ ∑ g : Fin 2,
            source.germ.tangent qae.1.1 qae.1.2 g j * qae.2 g) 0) p
  exact ((twoRestartNormalVectorCLM source).analyticAt _).comp hstate

/-- Both physical defects are jointly analytic at the retained moving sheet. -/
theorem twoRestartCurrentPhysicalRemainders_joint_analyticAt
    {r : ℕ}
    (configuration : TwoRestartRealizedRegularHopfConfiguration r) :
    AnalyticAt ℝ
        (fun qaw : PhysicalParameter r ↦
          twoRestartCurrentPhysicalRemainderA configuration qaw.1 qaw.2)
        (((configuration.source.parameter,
            configuration.source.germ.recovery configuration.source.parameter),
          0) : PhysicalParameter r) ∧
      AnalyticAt ℝ
        (fun qaw : PhysicalParameter r ↦
          twoRestartCurrentPhysicalRemainderCore configuration qaw.1 qaw.2)
        (((configuration.source.parameter,
            configuration.source.germ.recovery configuration.source.parameter),
          0) : PhysicalParameter r) := by
  let source := configuration.source
  let p : PhysicalParameter r :=
    ((source.parameter, source.germ.recovery source.parameter), 0)
  have hreturn :=
    twoRestartCurrentParametricPhysicalReturn_joint_analyticAt
      configuration.regular
  have hstate :=
    twoRestartCurrentParametricPhysicalJointState_analyticAt
      configuration.regular
  have hreturnedProj : AnalyticAt ℝ
      (fun qaw : PhysicalParameter r ↦ twoRestartNormalVectorCLM source
        (twoRestartCurrentParametricPhysicalReturn
          configuration.regular qaw.1 qaw.2)) p :=
    ((twoRestartNormalVectorCLM source).analyticAt _).comp hreturn
  have hstateProj : AnalyticAt ℝ
      (fun qaw : PhysicalParameter r ↦ twoRestartNormalVectorCLM source
        (twoRestartCurrentParametricPhysicalState source qaw.1 qaw.2)) p := by
    have hs : AnalyticAt ℝ
        (fun qaw : PhysicalParameter r ↦
          twoRestartCurrentParametricPhysicalState source qaw.1 qaw.2) p :=
      by
        change AnalyticAt ℝ
          ((fun qs : ℝ × State r ↦ qs.2) ∘
            fun qaw : PhysicalParameter r ↦
              (qaw.1.1, twoRestartCurrentParametricPhysicalState
                source qaw.1 qaw.2)) p
        exact analyticAt_snd.comp hstate
    exact ((twoRestartNormalVectorCLM source).analyticAt _).comp hs
  have hbeta : AnalyticAt ℝ
      (fun qaw : PhysicalParameter r ↦ source.germ.beta qaw.1) p := by
    change AnalyticAt ℝ (source.germ.beta ∘ Prod.fst) p
    exact source.beta_analyticAt.comp_of_eq analyticAt_fst rfl
  have hqTwo : AnalyticAt ℝ
      (fun qaw : PhysicalParameter r ↦ source.germ.qTwo qaw.1) p := by
    apply AnalyticAt.pi
    intro j
    change AnalyticAt ℝ
      ((fun qa : ℝ × ℝ ↦ source.germ.qTwo qa j) ∘ Prod.fst) p
    exact (source.qTwo_analyticAt j).comp_of_eq analyticAt_fst rfl
  have hstored : AnalyticAt ℝ
      (fun qaw : PhysicalParameter r ↦
        twoRestartCurrentStoredCoreQuadraticVector source qaw.1) p := by
    unfold twoRestartCurrentStoredCoreQuadraticVector
    have hjoin : AnalyticAt ℝ
        (fun qaw : PhysicalParameter r ↦ scalarHopfStateJoin
          source.restart_ge_two 0 (source.germ.beta qaw.1)
            (source.germ.qTwo qaw.1) 0) p := by
      change AnalyticAt ℝ
        ((scalarHopfStateJoinCLM source.restart_ge_two) ∘
          fun qaw : PhysicalParameter r ↦
            ((0, source.germ.beta qaw.1), (source.germ.qTwo qaw.1, 0))) p
      exact ((scalarHopfStateJoinCLM source.restart_ge_two).analyticAt _).comp
        ((analyticAt_const.prod hbeta).prod (hqTwo.prod analyticAt_const))
    exact ((twoRestartNormalVectorCLM source).analyticAt _).comp hjoin
  have hext : AnalyticAt ℝ
      (fun qaw : PhysicalParameter r ↦
        twoRestartCurrentExternalCoreResponse source qaw.1 qaw.2.2) p := by
    let proj : PhysicalParameter r → (ℝ × ℝ) × ExternalDisplacement :=
      fun qaw ↦ (qaw.1, qaw.2.2)
    have hproj : AnalyticAt ℝ proj p :=
      analyticAt_fst.prod (analyticAt_snd.comp analyticAt_snd)
    change AnalyticAt ℝ
      ((fun qae : (ℝ × ℝ) × ExternalDisplacement ↦
        twoRestartCurrentExternalCoreResponse source qae.1 qae.2) ∘
          proj) p
    exact (twoRestartCurrentExternalCoreResponse_joint_analyticAt source
      ).comp_of_eq hproj rfl
  have hAout : AnalyticAt ℝ
      (fun qaw : PhysicalParameter r ↦ scalarHopfStateA
        (twoRestartCurrentParametricPhysicalReturn
          configuration.regular qaw.1 qaw.2)) p := by
    let proj : State r →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 0
    change AnalyticAt ℝ
      (proj ∘ fun qaw : PhysicalParameter r ↦
        twoRestartCurrentParametricPhysicalReturn
          configuration.regular qaw.1 qaw.2) p
    exact (proj.analyticAt _).comp hreturn
  have hdelta : AnalyticAt ℝ
      (fun qaw : PhysicalParameter r ↦
        (scalarHopfDelta source.germ.coreRoot qaw.1.1).eval qaw.1.2) p := by
    have hroot (i : Fin (r + 2)) : AnalyticAt ℝ
        (fun qaw : PhysicalParameter r ↦ source.germ.coreRoot qaw.1.1 i) p := by
      change AnalyticAt ℝ
        ((fun q ↦ source.germ.coreRoot q i) ∘
          fun qaw : PhysicalParameter r ↦ qaw.1.1) p
      exact (source.coreRoot_analyticAt i).comp_of_eq
        (analyticAt_fst.comp analyticAt_fst) rfl
    have hprod := Finset.univ.analyticAt_fun_prod fun i _ ↦
      (analyticAt_snd.comp analyticAt_fst).sub (hroot i)
    simpa [scalarHopfDelta, Polynomial.eval_prod] using hprod
  have hx0 : AnalyticAt ℝ
      (fun qaw : PhysicalParameter r ↦
        qaw.2.1 ⟨0, by have hr := source.restart_ge_four; omega⟩) p := by
    let proj : CoreDisplacement r →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ)
        ⟨0, by have hr := source.restart_ge_four; omega⟩
    exact (proj.analyticAt _).comp
      (analyticAt_fst.comp analyticAt_snd)
  constructor
  · exact ((hAout.sub (analyticAt_snd.comp analyticAt_fst)).sub
      (((analyticAt_const.mul hdelta).div analyticAt_const
        source.C0_pos.ne').mul hx0))
  · exact (((hreturnedProj.sub hstateProj).sub
      ((hx0.pow 2).smul hstored)).sub hext)

/-- Fixed-`(q,a)` analyticity of both physical defects holds throughout one
common parameter neighbourhood. -/
theorem twoRestartCurrentPhysicalRemainders_eventually_analyticAt
    {r : ℕ}
    (configuration : TwoRestartRealizedRegularHopfConfiguration r) :
    ∀ᶠ qa in nhds
        (configuration.source.parameter,
          configuration.source.germ.recovery configuration.source.parameter),
      AnalyticAt ℝ
          (twoRestartCurrentPhysicalRemainderA configuration qa) 0 ∧
        AnalyticAt ℝ
          (twoRestartCurrentPhysicalRemainderCore configuration qa) 0 := by
  have hjoint :=
    twoRestartCurrentPhysicalRemainders_joint_analyticAt configuration
  have hslice (qa : ℝ × ℝ) : AnalyticAt ℝ
      (fun w : WeightedDisplacement r ↦ (qa, w)) 0 :=
    analyticAt_const.prod analyticAt_id
  have htend : Tendsto (fun qa : ℝ × ℝ ↦
      ((qa, 0) : PhysicalParameter r))
      (nhds (configuration.source.parameter,
        configuration.source.germ.recovery configuration.source.parameter))
      (nhds (((configuration.source.parameter,
        configuration.source.germ.recovery configuration.source.parameter), 0) :
          PhysicalParameter r)) := by
    change ContinuousAt (fun qa : ℝ × ℝ ↦
      ((qa, 0) : PhysicalParameter r)) _
    fun_prop
  filter_upwards [htend.eventually hjoint.1.eventually_analyticAt,
      htend.eventually hjoint.2.eventually_analyticAt] with qa hA hcore
  constructor
  · exact hA.comp (hslice qa)
  · exact hcore.comp (hslice qa)

end

end ProofProject
