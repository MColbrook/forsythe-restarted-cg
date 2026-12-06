module

public import ProofProject.TwoRestartPhysicalFullLogWeightedOrder

@[expose] public section


/-!
# Moving-collar weighted order for the full logarithmic defect

This module gives the generic passage from a parameter-uniform fixed-sheet
multiplier jet to anisotropic order two of the cancelled full-log remainder.
It is independent of how the multiplier jet is proved.
-/

namespace ProofProject

noncomputable section

open Asymptotics Filter

local notation "State" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))
local notation "CoreDisplacement" => (fun r : ℕ ↦ (Fin r → ℝ))
local notation "ExternalDisplacement" => (Fin 2 → ℝ)
local notation "WeightedDisplacement" =>
  (fun r : ℕ ↦ (CoreDisplacement r × ExternalDisplacement))
local notation "PhysicalParameter" =>
  (fun r : ℕ ↦ ((ℝ × ℝ) × WeightedDisplacement r))

/-- One eventual fixed-sheet value/jet collar gives a common moving collar
on which both full-log defects have anisotropic order two. -/
theorem twoRestartCurrentPhysicalFullLogMultiplierRemainder_weightedOrder_eventually_of_fixedSheetJet
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    (hjet : ∀ᶠ qa in nhds
        (configuration.source.parameter,
          configuration.source.germ.recovery configuration.source.parameter),
      ∀ g : Fin 2,
        twoRestartCurrentPhysicalExternalMultiplier
            configuration.source configuration.phase_coprime qa.1
            (twoRestartCurrentFixedSheetState
              configuration.source qa.1 qa.2) g = 1 ∧
        ∀ (u : ℝ) (B : Fin (r - 1) → ℝ),
          (fderiv ℝ
            (fun z : State r ↦ twoRestartCurrentPhysicalExternalMultiplier
              configuration.source configuration.phase_coprime qa.1 z g)
            (twoRestartCurrentFixedSheetState
              configuration.source qa.1 qa.2))
              (scalarHopfStateJoin configuration.source.restart_ge_two
                0 u B 0) =
            scalarHopfEll configuration.source.germ.coreRoot
                configuration.source.germ.externalRoot
                configuration.source.C0 qa.1 qa.2 g * u +
              scalarHopfDApply configuration.source.restart_ge_two
                configuration.source.germ.coreRoot
                configuration.source.germ.externalRoot
                configuration.source.C0 qa.1 g B) :
    ∀ᶠ qa in nhds
        (configuration.source.parameter,
          configuration.source.germ.recovery configuration.source.parameter),
      ∀ g : Fin 2, ∀ x : CoreDisplacement r, ∀ e : ExternalDisplacement,
        (fun t : ℝ ↦
          twoRestartCurrentPhysicalFullLogMultiplierRemainder
            configuration qa g (t • x, t ^ 2 • e)) =O[nhds 0]
          (fun t : ℝ ↦ t ^ 2) := by
  let source := configuration.source
  let p : ℝ × ℝ :=
    (source.parameter, source.germ.recovery source.parameter)
  let insertZero : ℝ × ℝ → PhysicalParameter r := fun qa ↦ (qa, 0)
  have hinsertZero : Tendsto insertZero (nhds p) (nhds (p, 0)) := by
    change ContinuousAt insertZero p
    dsimp only [insertZero]
    fun_prop
  have hrem : ∀ᶠ qa in nhds p, ∀ g : Fin 2,
      AnalyticAt ℝ
        (twoRestartCurrentPhysicalFullLogMultiplierRemainder
          configuration qa g) (0 : WeightedDisplacement r) := by
    rw [eventually_all]
    intro g
    have hevent := hinsertZero.eventually
      (twoRestartCurrentPhysicalFullLogMultiplierRemainder_joint_analyticAt
        configuration g).eventually_analyticAt
    filter_upwards [hevent] with qa hqa
    change AnalyticAt ℝ
      ((fun qaw : PhysicalParameter r ↦
        twoRestartCurrentPhysicalFullLogMultiplierRemainder
          configuration qaw.1 g qaw.2) ∘ fun w ↦ (qa, w)) 0
    exact hqa.comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl
  let qfixed : ℝ × ℝ → ℝ × State r := fun qa ↦
    (qa.1, twoRestartCurrentFixedSheetState source qa.1 qa.2)
  have hqfixed : AnalyticAt ℝ qfixed p := by
    let insert : ℝ × ℝ →
        ((ℝ × ℝ) × (CoreDisplacement r × (Fin 2 → ℝ))) :=
      fun qa ↦ (qa, 0)
    have hinsert : AnalyticAt ℝ insert p :=
      analyticAt_id.prod analyticAt_const
    have hstate :=
      twoRestartCurrentParametricPhysicalJointState_analyticAt
        configuration
    have heq :
        ((fun qaw ↦
          (qaw.1.1, twoRestartCurrentParametricPhysicalState
            source qaw.1 qaw.2)) ∘ insert) = qfixed := by
      funext qa
      simp [insert, qfixed,
        twoRestartCurrentParametricPhysicalState_zero]
    rw [← heq]
    exact hstate.comp_of_eq hinsert rfl
  have hqfixedBase : qfixed p =
      (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter) := by
    apply Prod.ext
    · rfl
    · simp [qfixed, p, twoRestartCurrentFixedSheetState,
        ScalarHopfLeadingGerm.equilibrium]
  have hqfixedTendsto : Tendsto qfixed (nhds p)
      (nhds (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter)) := by
    simpa only [hqfixedBase] using hqfixed.continuousAt.tendsto
  have hactual : ∀ᶠ qa in nhds p, ∀ g : Fin 2,
      AnalyticAt ℝ
        (fun z : State r ↦ twoRestartCurrentPhysicalExternalMultiplier
          source configuration.phase_coprime qa.1 z g)
        (twoRestartCurrentFixedSheetState source qa.1 qa.2) := by
    rw [eventually_all]
    intro g
    have hevent := hqfixedTendsto.eventually
      (twoRestartCurrentPhysicalExternalMultiplier_joint_analyticAt
        configuration g).eventually_analyticAt
    filter_upwards [hevent] with qa hqa
    change AnalyticAt ℝ
      ((fun qz : ℝ × State r ↦
        twoRestartCurrentPhysicalExternalMultiplier source
          configuration.phase_coprime qz.1 qz.2 g) ∘ fun z ↦ (qa.1, z)) _
    exact hqa.comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl
  filter_upwards [hrem, hactual, hjet] with qa hremqa hactualqa hjetqa
  intro g x e
  have hzero :
      twoRestartCurrentPhysicalFullLogMultiplierRemainder
        configuration qa g 0 = 0 := by
    have hBzero : twoRestartCurrentCoreBDisplacement source
        (0 : CoreDisplacement r) = 0 := by
      funext j
      simp [twoRestartCurrentCoreBDisplacement]
    have hDzero : scalarHopfDApply source.restart_ge_two
        source.germ.coreRoot source.germ.externalRoot source.C0 qa.1 g
          (twoRestartCurrentCoreBDisplacement source
            (0 : CoreDisplacement r)) = 0 := by
      rw [hBzero]
      simpa using scalarHopfDApply_smul source.restart_ge_two
        source.germ.coreRoot source.germ.externalRoot source.C0 qa.1 g
          0 (0 : Fin (r - 1) → ℝ)
    dsimp only [source] at hDzero
    simp [twoRestartCurrentPhysicalFullLogMultiplierRemainder,
      twoRestartCurrentParametricPhysicalState_zero,
      (hjetqa g).1, hDzero]
  have hcore :=
    twoRestartCurrentPhysicalFullLogMultiplierRemainder_coreFirstZero
      configuration qa g (hremqa g) (hactualqa g) (hjetqa g).1
        (fun x ↦ (hjetqa g).2
          (x ⟨0, by have hr := source.restart_ge_four; omega⟩)
          (twoRestartCurrentCoreBDisplacement source x))
  exact
    twoRestartCurrentPhysicalFullLogMultiplierRemainder_weightedOrder
      configuration qa g (hremqa g) hzero hcore x e

end

end ProofProject
