module

public import ProofProject.TwoRestartParametricCoreCubicConclusion
public import ProofProject.TwoRestartCurrentRealScaleAnalyticity
public import ProofProject.WeightedTaylorToolkit

@[expose] public section


/-!
# Physical weighted remainders for the arbitrary-restart return

The logarithmic chart is singular at zero external mass. As 
argument, Taylor division is therefore performed first in physical
coordinates: core variables have weight one and the two external masses
have weight two.
-/

namespace ProofProject

noncomputable section

open Asymptotics Filter
open scoped BigOperators

local notation "State" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))
local notation "CoreDisplacement" => (fun r : ℕ ↦ (Fin r → ℝ))
local notation "ExternalDisplacement" => (Fin 2 → ℝ)
local notation "WeightedDisplacement" =>
  (fun r : ℕ ↦ (CoreDisplacement r × ExternalDisplacement))

/-- Insert a physical core/external displacement above a moving fixed
sheet. -/
def twoRestartCurrentParametricPhysicalState
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (qa : ℝ × ℝ) (w : WeightedDisplacement r) : State r :=
  scalarHopfStateJoin source.restart_ge_two qa.2
    (w.1 ⟨0, by have hr := source.restart_ge_four; omega⟩)
    (fun j ↦ source.germ.criticalB qa.1 j +
      w.1 ⟨(j : ℕ) + 1,
        by have hr := source.restart_ge_four; omega⟩)
    w.2

@[simp] theorem twoRestartCurrentParametricPhysicalState_zero
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (qa : ℝ × ℝ) :
    twoRestartCurrentParametricPhysicalState source qa 0 =
      twoRestartCurrentFixedSheetState source qa.1 qa.2 := by
  apply scalarHopfState_ext source.restart_ge_two <;>
    simp [twoRestartCurrentParametricPhysicalState,
      twoRestartCurrentFixedSheetState]

/-- Current physical return on the weighted displacement chart. -/
def twoRestartCurrentParametricPhysicalReturn
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    (qa : ℝ × ℝ) (w : WeightedDisplacement r) : State r :=
  twoRestartCurrentIntrinsicPhysicalReturn configuration.source
    configuration.phase_coprime qa.1
      (twoRestartCurrentParametricPhysicalState
        configuration.source qa w)

/-- The core response retained from one physical external column. -/
def twoRestartCurrentExternalCoreResponse
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (qa : ℝ × ℝ) (e : ExternalDisplacement) : CoreDisplacement r :=
  twoRestartNormalVectorCLM source
    (scalarHopfStateJoin source.restart_ge_two 0
      (∑ g : Fin 2, scalarHopfNormalCoeff source.P source.Q
        source.germ.externalRoot qa.1 qa.2 g * e g)
      (fun j ↦ ∑ g : Fin 2, source.germ.tangent qa.1 qa.2 g j * e g) 0)

/-- Recovery-coordinate physical defect.  External columns are of weighted
order two and are intentionally retained in this remainder. -/
def twoRestartCurrentPhysicalRemainderA
    {r : ℕ} (configuration : TwoRestartRealizedRegularHopfConfiguration r)
    (qa : ℝ × ℝ) (w : WeightedDisplacement r) : ℝ :=
  scalarHopfStateA
      (twoRestartCurrentParametricPhysicalReturn
        configuration.regular qa w) - qa.2 -
    (2 * (scalarHopfDelta configuration.source.germ.coreRoot qa.1).eval qa.2 /
      configuration.source.C0) *
      w.1 ⟨0, by have hr := configuration.source.restart_ge_four; omega⟩

/-- Physical core defect after removing the identity, realized pure-normal
quadratic term, and both exact external source columns. -/
def twoRestartCurrentPhysicalRemainderCore
    {r : ℕ} (configuration : TwoRestartRealizedRegularHopfConfiguration r)
    (qa : ℝ × ℝ) (w : WeightedDisplacement r) : CoreDisplacement r :=
  twoRestartNormalVectorCLM configuration.source
      (twoRestartCurrentParametricPhysicalReturn
        configuration.regular qa w) -
    twoRestartNormalVectorCLM configuration.source
      (twoRestartCurrentParametricPhysicalState
        configuration.source qa w) -
    w.1 ⟨0, by have hr := configuration.source.restart_ge_four; omega⟩ ^ 2 •
      twoRestartCurrentStoredCoreQuadraticVector
        configuration.source qa -
    twoRestartCurrentExternalCoreResponse configuration.source qa w.2

/-- Zero physical external mass reduces the physical return to the moving
core return. -/
theorem twoRestartCurrentParametricPhysicalReturn_zeroExternal
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    (qa : ℝ × ℝ) (x : CoreDisplacement r) :
    twoRestartCurrentParametricPhysicalReturn configuration qa (x, 0) =
      twoRestartCurrentParametricCoreReturn configuration.source
        configuration.phase_coprime qa x := by
  unfold twoRestartCurrentParametricPhysicalReturn
    twoRestartCurrentParametricCoreReturn
  congr 2

/-- On the zero-external face, the physical core defect is exactly the
cubic core defect proved by the nonlinear factor-chart calculation. -/
theorem twoRestartCurrentPhysicalRemainderCore_zeroExternal
    {r : ℕ} (configuration : TwoRestartRealizedRegularHopfConfiguration r)
    (qa : ℝ × ℝ) (x : CoreDisplacement r) :
    twoRestartCurrentPhysicalRemainderCore configuration qa (x, 0) =
      twoRestartCurrentParametricCoreIncrement configuration.source
          configuration.regular.phase_coprime qa x -
        x ⟨0, by have hr := configuration.source.restart_ge_four; omega⟩ ^ 2 •
          twoRestartCurrentStoredCoreQuadraticVector
            configuration.source qa := by
  rw [twoRestartCurrentPhysicalRemainderCore,
    twoRestartCurrentParametricPhysicalReturn_zeroExternal]
  rw [show twoRestartCurrentParametricPhysicalState
      configuration.source qa (x, 0) =
      twoRestartCurrentParametricCoreState configuration.source qa x by
    apply scalarHopfState_ext configuration.source.restart_ge_two <;>
      simp [twoRestartCurrentParametricPhysicalState,
        twoRestartCurrentParametricCoreState]]
  have hextzero : twoRestartCurrentExternalCoreResponse
      configuration.source qa 0 = 0 := by
    unfold twoRestartCurrentExternalCoreResponse
    rw [show scalarHopfStateJoin configuration.source.restart_ge_two
        0 (∑ g : Fin 2, scalarHopfNormalCoeff configuration.source.P
          configuration.source.Q configuration.source.germ.externalRoot
          qa.1 qa.2 g * (0 : Fin 2 → ℝ) g)
        (fun j ↦ ∑ g : Fin 2,
          configuration.source.germ.tangent qa.1 qa.2 g j *
            (0 : Fin 2 → ℝ) g) 0 = 0 by
      have hu : (∑ g : Fin 2, scalarHopfNormalCoeff configuration.source.P
          configuration.source.Q configuration.source.germ.externalRoot
          qa.1 qa.2 g * (0 : Fin 2 → ℝ) g) = 0 := by simp
      have hB : (fun j ↦ ∑ g : Fin 2,
          configuration.source.germ.tangent qa.1 qa.2 g j *
            (0 : Fin 2 → ℝ) g) = 0 := by
        funext j
        simp
      rw [hu, hB]
      change scalarHopfStateJoinCLM configuration.source.restart_ge_two
        ((0, 0), (0, 0)) = 0
      exact map_zero _]
    exact map_zero _
  rw [hextzero, sub_zero]
  rfl

/-- Unscaled physical directions encoded by a logarithmic state. -/
def twoRestartCurrentRescaledPhysicalDirection
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (z : State r) : WeightedDisplacement r :=
  (twoRestartNormalVectorCLM source z,
    fun g ↦ source.germ.amplitude q g * Real.exp (scalarHopfStatePhi z g))

/-- The real physical scale is exactly weighted scaling of the preceding
unscaled direction over the moving recovery-root sheet. -/
theorem twoRestartCurrentParametricPhysicalState_weightedScale
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q t : ℝ) (z : State r) :
    twoRestartCurrentParametricPhysicalState source
        (q, scalarHopfStateA z)
        (t • (twoRestartCurrentRescaledPhysicalDirection source q z).1,
          t ^ 2 •
            (twoRestartCurrentRescaledPhysicalDirection source q z).2) =
      twoRestartCurrentRealPhysicalScaleState source q t z := by
  apply scalarHopfState_ext source.restart_ge_two
  · simp [twoRestartCurrentParametricPhysicalState,
      twoRestartCurrentRealPhysicalScaleState]
  · rw [show scalarHopfStateU
        (twoRestartCurrentParametricPhysicalState source
          (q, scalarHopfStateA z)
          (t • (twoRestartCurrentRescaledPhysicalDirection source q z).1,
            t ^ 2 •
              (twoRestartCurrentRescaledPhysicalDirection source q z).2)) =
        t * twoRestartNormalVectorCLM source z
          (twoRestartNormalUIndex source.restart_ge_two) by
        change t * twoRestartNormalVectorCLM source z
            ⟨0, by have hr := source.restart_ge_four; omega⟩ = _
        rw [show (⟨0, by have hr := source.restart_ge_four; omega⟩ : Fin r) =
            twoRestartNormalUIndex source.restart_ge_two by
          apply Fin.ext
          rfl]]
    rw [twoRestartNormalVectorCLM_apply,
      twoRestartNormalVector_zero]
    simp [twoRestartCurrentRealPhysicalScaleState]
  · funext j
    rw [show scalarHopfStateB
        (twoRestartCurrentParametricPhysicalState source
          (q, scalarHopfStateA z)
          (t • (twoRestartCurrentRescaledPhysicalDirection source q z).1,
            t ^ 2 •
              (twoRestartCurrentRescaledPhysicalDirection source q z).2)) j =
        source.germ.criticalB q j +
          t * twoRestartNormalVectorCLM source z
            (twoRestartNormalBIndex source.restart_ge_two j) by
        simp [twoRestartCurrentParametricPhysicalState,
          twoRestartNormalBIndex,
          twoRestartCurrentRescaledPhysicalDirection]]
    rw [twoRestartNormalVectorCLM_apply,
      twoRestartNormalVector_succ]
    simp [twoRestartCurrentRealPhysicalScaleState]
  · funext g
    simp [twoRestartCurrentParametricPhysicalState,
      twoRestartCurrentRealPhysicalScaleState,
      twoRestartCurrentRescaledPhysicalDirection]
    ring

end

end ProofProject
