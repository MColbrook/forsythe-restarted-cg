module

public import ProofProject.TwoRestartPhysicalWeightedScaling
public import ProofProject.TwoRestartCurrentParametricExternalMultiplier

@[expose] public section


/-!
# The cancelled external logarithmic remainder

The external physical multiplier equals one on the moving fixed sheet. Its
logarithm is therefore analytic there. Subtracting the complete weight-one core jet (`ell * U + D(B)`) produces the external remainder that
is divided by the square of the anisotropic scale in the two-restart expansion.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

local notation "State" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))
local notation "CoreDisplacement" => (fun r : ℕ ↦ (Fin r → ℝ))
local notation "ExternalDisplacement" => (Fin 2 → ℝ)
local notation "WeightedDisplacement" =>
  (fun r : ℕ ↦ (CoreDisplacement r × ExternalDisplacement))
local notation "PhysicalParameter" =>
  (fun r : ℕ ↦ ((ℝ × ℝ) × WeightedDisplacement r))
local notation "ScaledPoint" => (fun r : ℕ ↦ ((ℝ × State r) × ℝ))

/-- Drop the distinguished `U` entry from the packed core direction. -/
def twoRestartCurrentCoreBDisplacement
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (x : CoreDisplacement r) : Fin (r - 1) → ℝ :=
  fun j ↦ x ⟨(j : ℕ) + 1,
    by have hr := source.restart_ge_four; omega⟩

/-- The scalar external coefficient is jointly analytic on the
retained `(q,a)` sheet. -/
theorem twoRestartEll_analyticAt_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (g : Fin 2) :
    AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ scalarHopfEll source.germ.coreRoot
        source.germ.externalRoot source.C0 qa.1 qa.2 g)
      (source.parameter, source.germ.recovery source.parameter) := by
  let p : ℝ × ℝ :=
    (source.parameter, source.germ.recovery source.parameter)
  have hcore (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ source.germ.coreRoot qa.1 i) p := by
    change AnalyticAt ℝ
      ((fun q ↦ source.germ.coreRoot q i) ∘ Prod.fst) p
    exact (source.coreRoot_analyticAt i).comp_of_eq analyticAt_fst rfl
  have hext : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ source.germ.externalRoot qa.1 g) p := by
    change AnalyticAt ℝ
      ((fun q ↦ source.germ.externalRoot q g) ∘ Prod.fst) p
    exact (source.externalRoot_analyticAt g).comp_of_eq analyticAt_fst rfl
  have hdeltaA : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦
        (scalarHopfDelta source.germ.coreRoot qa.1).eval qa.2) p := by
    have hprod := Finset.univ.analyticAt_fun_prod fun i _ ↦
      analyticAt_snd.sub (hcore i)
    simpa [scalarHopfDelta, eval_prod] using hprod
  have hdeltaX : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦
        (scalarHopfDelta source.germ.coreRoot qa.1).eval
          (source.germ.externalRoot qa.1 g)) p := by
    have hprod := Finset.univ.analyticAt_fun_prod fun i _ ↦
      hext.sub (hcore i)
    simpa [scalarHopfDelta, eval_prod] using hprod
  have hxa : source.germ.externalRoot p.1 g - p.2 ≠ 0 := by
    exact sub_ne_zero.mpr (by
      simpa [p] using source.recovery_external_ne g)
  unfold scalarHopfEll
  exact (analyticAt_const.mul (hdeltaX.sub hdeltaA)).div
    (hext.sub analyticAt_snd) hxa

/-- The linear `D` functional, evaluated on the packed physical core
direction, is jointly analytic in `(q,a,x)`. -/
theorem twoRestartDApply_coreDisplacement_joint_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (g : Fin 2) :
    AnalyticAt ℝ
      (fun qax : (ℝ × ℝ) × CoreDisplacement r ↦
        scalarHopfDApply source.restart_ge_two source.germ.coreRoot
          source.germ.externalRoot source.C0 qax.1.1 g
          (twoRestartCurrentCoreBDisplacement source qax.2))
      (((source.parameter, source.germ.recovery source.parameter), 0) :
        (ℝ × ℝ) × CoreDisplacement r) := by
  let p : (ℝ × ℝ) × CoreDisplacement r :=
    ((source.parameter, source.germ.recovery source.parameter), 0)
  have hcore (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qax : (ℝ × ℝ) × CoreDisplacement r ↦
        source.germ.coreRoot qax.1.1 i) p := by
    change AnalyticAt ℝ
      ((fun q ↦ source.germ.coreRoot q i) ∘
        fun qax : (ℝ × ℝ) × CoreDisplacement r ↦ qax.1.1) p
    exact (source.coreRoot_analyticAt i).comp_of_eq
      (analyticAt_fst.comp analyticAt_fst) rfl
  have hext : AnalyticAt ℝ
      (fun qax : (ℝ × ℝ) × CoreDisplacement r ↦
        source.germ.externalRoot qax.1.1 g) p := by
    change AnalyticAt ℝ
      ((fun q ↦ source.germ.externalRoot q g) ∘
        fun qax : (ℝ × ℝ) × CoreDisplacement r ↦ qax.1.1) p
    exact (source.externalRoot_analyticAt g).comp_of_eq
      (analyticAt_fst.comp analyticAt_fst) rfl
  have hdeltaX : AnalyticAt ℝ
      (fun qax : (ℝ × ℝ) × CoreDisplacement r ↦
        (scalarHopfDelta source.germ.coreRoot qax.1.1).eval
          (source.germ.externalRoot qax.1.1 g)) p := by
    have hprod := Finset.univ.analyticAt_fun_prod fun i _ ↦
      hext.sub (hcore i)
    simpa [scalarHopfDelta, eval_prod] using hprod
  have hx (i : Fin r) : AnalyticAt ℝ
      (fun qax : (ℝ × ℝ) × CoreDisplacement r ↦ qax.2 i) p := by
    let proj : CoreDisplacement r →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    exact (proj.analyticAt _).comp analyticAt_snd
  have hB (j : Fin (r - 1)) : AnalyticAt ℝ
      (fun qax : (ℝ × ℝ) × CoreDisplacement r ↦
        twoRestartCurrentCoreBDisplacement source qax.2 j) p := by
    exact hx ⟨(j : ℕ) + 1,
      by have hr := source.restart_ge_four; omega⟩
  have hH : AnalyticAt ℝ
      (fun qax : (ℝ × ℝ) × CoreDisplacement r ↦
        (scalarHopfHVariation source.restart_ge_two
          (twoRestartCurrentCoreBDisplacement source qax.2)).eval
            (source.germ.externalRoot qax.1.1 g)) p := by
    have hsum := Finset.univ.analyticAt_fun_sum fun j _ ↦
      (hB (scalarHopfHIndex source.restart_ge_two j)).mul
        (hext.pow (j : ℕ))
    simpa [scalarHopfHVariation, eval_finsetSum] using hsum
  unfold scalarHopfDApply
  exact analyticAt_const.mul
    ((hdeltaX.mul hH).add
      (analyticAt_const.mul
        (hB (scalarHopfCIndex source.restart_ge_two))))

/-- The actual logarithmic multiplier after subtracting its entire
weight-one core jet. -/
def twoRestartCurrentPhysicalFullLogMultiplierRemainder
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    (qa : ℝ × ℝ) (g : Fin 2) (w : WeightedDisplacement r) : ℝ :=
  Real.log (twoRestartCurrentPhysicalExternalMultiplier
      configuration.source configuration.phase_coprime qa.1
      (twoRestartCurrentParametricPhysicalState
        configuration.source qa w) g) -
    scalarHopfEll configuration.source.germ.coreRoot
      configuration.source.germ.externalRoot configuration.source.C0
      qa.1 qa.2 g *
      w.1 ⟨0, by have hr := configuration.source.restart_ge_four; omega⟩ -
    scalarHopfDApply configuration.source.restart_ge_two
      configuration.source.germ.coreRoot
      configuration.source.germ.externalRoot configuration.source.C0 qa.1 g
      (twoRestartCurrentCoreBDisplacement configuration.source w.1)

/-- The cancelled full logarithmic remainder is jointly analytic at the
retained physical fixed sheet. -/
theorem twoRestartCurrentPhysicalFullLogMultiplierRemainder_joint_analyticAt
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    (g : Fin 2) :
    AnalyticAt ℝ
      (fun qaw : PhysicalParameter r ↦
        twoRestartCurrentPhysicalFullLogMultiplierRemainder
          configuration qaw.1 g qaw.2)
      (((configuration.source.parameter,
          configuration.source.germ.recovery configuration.source.parameter),
        0) : PhysicalParameter r) := by
  let source := configuration.source
  let p : PhysicalParameter r :=
    ((source.parameter, source.germ.recovery source.parameter), 0)
  let insert : PhysicalParameter r → ℝ × State r := fun qaw ↦
    (qaw.1.1, twoRestartCurrentParametricPhysicalState
      source qaw.1 qaw.2)
  have hinsert : AnalyticAt ℝ insert p := by
    simpa only [insert, source, p] using
      twoRestartCurrentParametricPhysicalJointState_analyticAt
        configuration
  have hinsertBase : insert p =
      (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter) := by
    simpa only [insert, source, p] using
      twoRestartCurrentParametricPhysicalJointState_base configuration
  have hmult : AnalyticAt ℝ
      (fun qaw : PhysicalParameter r ↦
        twoRestartCurrentPhysicalExternalMultiplier source
          configuration.phase_coprime qaw.1.1
          (twoRestartCurrentParametricPhysicalState
            source qaw.1 qaw.2) g) p := by
    change AnalyticAt ℝ
      ((fun qz : ℝ × State r ↦
        twoRestartCurrentPhysicalExternalMultiplier source
          configuration.phase_coprime qz.1 qz.2 g) ∘ insert) p
    exact (twoRestartCurrentPhysicalExternalMultiplier_joint_analyticAt
      configuration g).comp_of_eq hinsert hinsertBase
  have hmultBase :
      (fun qaw : PhysicalParameter r ↦
        twoRestartCurrentPhysicalExternalMultiplier source
          configuration.phase_coprime qaw.1.1
          (twoRestartCurrentParametricPhysicalState
            source qaw.1 qaw.2) g) p = 1 := by
    have hsheet : twoRestartCurrentFixedSheetState source
        source.parameter (source.germ.recovery source.parameter) =
        source.germ.equilibrium source.restart_ge_two source.parameter := by
      apply scalarHopfState_ext source.restart_ge_two <;>
        simp [twoRestartCurrentFixedSheetState,
          ScalarHopfLeadingGerm.equilibrium]
    simpa only [p, source,
      twoRestartCurrentParametricPhysicalState_zero, hsheet] using
      twoRestartCurrentPhysicalExternalMultiplier_base configuration g
  have hlog : AnalyticAt ℝ
      (fun qaw : PhysicalParameter r ↦ Real.log
        (twoRestartCurrentPhysicalExternalMultiplier source
          configuration.phase_coprime qaw.1.1
          (twoRestartCurrentParametricPhysicalState
            source qaw.1 qaw.2) g)) p := by
    have h := (analyticAt_log (show 0 < (1 : ℝ) by norm_num)).comp_of_eq
      hmult hmultBase
    simpa only [Function.comp_def] using h
  have hell : AnalyticAt ℝ
      (fun qaw : PhysicalParameter r ↦ scalarHopfEll source.germ.coreRoot
        source.germ.externalRoot source.C0 qaw.1.1 qaw.1.2 g) p := by
    change AnalyticAt ℝ
      ((fun qa : ℝ × ℝ ↦ scalarHopfEll source.germ.coreRoot
        source.germ.externalRoot source.C0 qa.1 qa.2 g) ∘ Prod.fst) p
    exact (twoRestartEll_analyticAt_base source g).comp_of_eq
      analyticAt_fst rfl
  have hx0 : AnalyticAt ℝ
      (fun qaw : PhysicalParameter r ↦
        qaw.2.1 ⟨0, by have hr := source.restart_ge_four; omega⟩) p := by
    let proj : CoreDisplacement r →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ)
        ⟨0, by have hr := source.restart_ge_four; omega⟩
    exact (proj.analyticAt _).comp
      (analyticAt_fst.comp analyticAt_snd)
  have hdapply : AnalyticAt ℝ
      (fun qaw : PhysicalParameter r ↦
        scalarHopfDApply source.restart_ge_two source.germ.coreRoot
          source.germ.externalRoot source.C0 qaw.1.1 g
          (twoRestartCurrentCoreBDisplacement source qaw.2.1)) p := by
    let proj : PhysicalParameter r → (ℝ × ℝ) × CoreDisplacement r :=
      fun qaw ↦ (qaw.1, qaw.2.1)
    have hproj : AnalyticAt ℝ proj p :=
      analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)
    change AnalyticAt ℝ
      ((fun qax : (ℝ × ℝ) × CoreDisplacement r ↦
        scalarHopfDApply source.restart_ge_two source.germ.coreRoot
          source.germ.externalRoot source.C0 qax.1.1 g
          (twoRestartCurrentCoreBDisplacement source qax.2)) ∘ proj) p
    exact (twoRestartDApply_coreDisplacement_joint_analyticAt source g
      ).comp_of_eq hproj rfl
  exact (hlog.sub (hell.mul hx0)).sub hdapply

/-- Directly scaled form on `(q,z,t)`. -/
def twoRestartCurrentPhysicalScaledFullLogMultiplierRemainder
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    (g : Fin 2) (x : ScaledPoint r) : ℝ :=
  twoRestartCurrentPhysicalFullLogMultiplierRemainder configuration
    (twoRestartCurrentPhysicalWeightedScaleInput
      configuration.source x).1 g
    (twoRestartCurrentPhysicalWeightedScaleInput
      configuration.source x).2

/-- The scaled cancelled logarithmic remainder is analytic at the critical
state tube and zero scale. -/
theorem twoRestartCurrentPhysicalScaledFullLogMultiplierRemainder_analyticAt_base
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    (g : Fin 2) :
    AnalyticAt ℝ
      (twoRestartCurrentPhysicalScaledFullLogMultiplierRemainder
        configuration g)
      ((configuration.source.parameter,
        configuration.source.germ.equilibrium
          configuration.source.restart_ge_two configuration.source.parameter), 0) := by
  change AnalyticAt ℝ
    ((fun qaw : PhysicalParameter r ↦
      twoRestartCurrentPhysicalFullLogMultiplierRemainder
        configuration qaw.1 g qaw.2) ∘
      twoRestartCurrentPhysicalWeightedScaleInput configuration.source) _
  exact (twoRestartCurrentPhysicalFullLogMultiplierRemainder_joint_analyticAt
    configuration g).comp_of_eq
      (twoRestartCurrentPhysicalWeightedScaleInput_analyticAt_base
        configuration.source)
      (twoRestartCurrentPhysicalWeightedScaleInput_base
        configuration.source)

end

end ProofProject
