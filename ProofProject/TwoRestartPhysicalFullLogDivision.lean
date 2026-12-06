module

public import ProofProject.TwoRestartPhysicalFullLogWeightedOrder
public import ProofProject.AnalyticHadamardJetDivisionExtensions

@[expose] public section


/-!
# Analytic square division of the external log defect

The theorem at the end is an adapter with exactly two moving-sheet inputs:
the multiplier is one on the fixed sheet, and the cancelled log defect has
weighted order two. The nonlinear multiplier jet gives these identities. Hadamard division then applies on a neighbourhood of the fixed sheet.
-/

namespace ProofProject

noncomputable section

open Asymptotics Filter

local notation "State" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))
local notation "CoreDisplacement" => (fun r : ℕ ↦ (Fin r → ℝ))
local notation "ExternalDisplacement" => (Fin 2 → ℝ)
local notation "WeightedDisplacement" =>
  (fun r : ℕ ↦ (CoreDisplacement r × ExternalDisplacement))
local notation "PassivePoint" => (fun r : ℕ ↦ (ℝ × State r))
local notation "ScaledPoint" => (fun r : ℕ ↦ (PassivePoint r × ℝ))

/-- The moving fixed-sheet coordinates selected by a rescaled state. -/
def twoRestartCurrentQAFromRescaledState
    {r : ℕ} (p : PassivePoint r) : ℝ × ℝ :=
  (p.1, scalarHopfStateA p.2)

theorem twoRestartCurrentQAFromRescaledState_tendsto_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    Tendsto twoRestartCurrentQAFromRescaledState
      (nhds (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter))
      (nhds (source.parameter,
        source.germ.recovery source.parameter)) := by
  have h : ContinuousAt (@twoRestartCurrentQAFromRescaledState r)
      (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter) := by
    let proj : State r →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (0 : Fin (r + 3))
    have hA : AnalyticAt ℝ
        (fun p : PassivePoint r ↦ scalarHopfStateA p.2)
        (source.parameter,
          source.germ.equilibrium source.restart_ge_two source.parameter) := by
      change AnalyticAt ℝ (proj ∘ Prod.snd) _
      exact (proj.analyticAt _).comp analyticAt_snd
    exact (analyticAt_fst.prod hA).continuousAt
  have hv : twoRestartCurrentQAFromRescaledState
      (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter) =
      (source.parameter, source.germ.recovery source.parameter) := by
    apply Prod.ext
    · rfl
    · simp [twoRestartCurrentQAFromRescaledState,
        ScalarHopfLeadingGerm.equilibrium]
  simpa only [hv] using h.tendsto

private theorem twoRestartCurrentPhysicalFullLogMultiplierRemainder_zero_of_one
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    (qa : ℝ × ℝ) (g : Fin 2)
    (hone : twoRestartCurrentPhysicalExternalMultiplier
      configuration.source configuration.phase_coprime qa.1
      (twoRestartCurrentFixedSheetState
        configuration.source qa.1 qa.2) g = 1) :
    twoRestartCurrentPhysicalFullLogMultiplierRemainder
      configuration qa g 0 = 0 := by
  have hB : twoRestartCurrentCoreBDisplacement
      configuration.source (0 : CoreDisplacement r) = 0 := by
    funext j
    simp [twoRestartCurrentCoreBDisplacement]
  simp [twoRestartCurrentPhysicalFullLogMultiplierRemainder,
    twoRestartCurrentParametricPhysicalState_zero, hone, hB,
    scalarHopfDApply, scalarHopfHVariation]

private theorem twoRestartCurrentPhysicalScaledFullLogMultiplierRemainder_face
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    (hone : ∀ᶠ qa in nhds
        (configuration.source.parameter,
          configuration.source.germ.recovery configuration.source.parameter),
      ∀ g : Fin 2,
        twoRestartCurrentPhysicalExternalMultiplier
          configuration.source configuration.phase_coprime qa.1
          (twoRestartCurrentFixedSheetState
            configuration.source qa.1 qa.2) g = 1) :
    ∀ᶠ p in nhds
        (configuration.source.parameter,
          configuration.source.germ.equilibrium
            configuration.source.restart_ge_two configuration.source.parameter),
      ∀ g : Fin 2,
        twoRestartCurrentPhysicalScaledFullLogMultiplierRemainder
          configuration g (p, 0) = 0 := by
  have hqa := twoRestartCurrentQAFromRescaledState_tendsto_base
    configuration.source
  filter_upwards [hqa.eventually hone] with p hp
  intro g
  change twoRestartCurrentPhysicalFullLogMultiplierRemainder
    configuration (twoRestartCurrentQAFromRescaledState p) g
      ((0 : ℝ) •
          (twoRestartCurrentRescaledPhysicalDirection
            configuration.source p.1 p.2).1,
        (0 : ℝ) ^ 2 •
          (twoRestartCurrentRescaledPhysicalDirection
            configuration.source p.1 p.2).2) = 0
  have hwzero : (((0 : CoreDisplacement r),
      (0 : ExternalDisplacement)) : WeightedDisplacement r) = 0 := by
    ext <;> simp
  rw [zero_smul, zero_pow (by decide), zero_smul, hwzero]
  exact twoRestartCurrentPhysicalFullLogMultiplierRemainder_zero_of_one
    configuration (twoRestartCurrentQAFromRescaledState p) g (hp g)

private theorem twoRestartCurrentPhysicalScaledFullLogMultiplierRemainder_fderiv_last
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    (hone : ∀ᶠ qa in nhds
        (configuration.source.parameter,
          configuration.source.germ.recovery configuration.source.parameter),
      ∀ g : Fin 2,
        twoRestartCurrentPhysicalExternalMultiplier
          configuration.source configuration.phase_coprime qa.1
          (twoRestartCurrentFixedSheetState
            configuration.source qa.1 qa.2) g = 1)
    (horder : ∀ᶠ qa in nhds
        (configuration.source.parameter,
          configuration.source.germ.recovery configuration.source.parameter),
      ∀ g : Fin 2, ∀ x : CoreDisplacement r, ∀ e : ExternalDisplacement,
        (fun t : ℝ ↦
          twoRestartCurrentPhysicalFullLogMultiplierRemainder
            configuration qa g (t • x, t ^ 2 • e)) =O[nhds 0]
          (fun t : ℝ ↦ t ^ 2)) :
    ∀ᶠ p in nhds
        (configuration.source.parameter,
          configuration.source.germ.equilibrium
            configuration.source.restart_ge_two configuration.source.parameter),
      ∀ g : Fin 2,
        fderiv ℝ
          (twoRestartCurrentPhysicalScaledFullLogMultiplierRemainder
            configuration g) (p, 0) (0, 1) = 0 := by
  let source := configuration.source
  let p₀ : PassivePoint r :=
    (source.parameter,
      source.germ.equilibrium source.restart_ge_two source.parameter)
  have hqa := twoRestartCurrentQAFromRescaledState_tendsto_base source
  have hface :=
    twoRestartCurrentPhysicalScaledFullLogMultiplierRemainder_face
      configuration hone
  have hanalytic (g : Fin 2) :=
    (twoRestartCurrentPhysicalScaledFullLogMultiplierRemainder_analyticAt_base
      configuration g).eventually_analyticAt
  let insert : PassivePoint r → ScaledPoint r := fun p ↦ (p, 0)
  have hinsert : Tendsto insert (nhds p₀) (nhds (p₀, 0)) := by
    change ContinuousAt insert p₀
    dsimp only [insert]
    fun_prop
  have hanalyticAll : ∀ᶠ p in nhds p₀, ∀ g : Fin 2,
      AnalyticAt ℝ
        (twoRestartCurrentPhysicalScaledFullLogMultiplierRemainder
          configuration g) (p, 0) := by
    rw [Filter.eventually_all]
    intro g
    exact hinsert.eventually (hanalytic g)
  filter_upwards [hqa.eventually horder, hface, hanalyticAll] with
      p hp hzero hsmooth
  intro g
  let qa := twoRestartCurrentQAFromRescaledState p
  let x := (twoRestartCurrentRescaledPhysicalDirection
    source p.1 p.2).1
  let e := (twoRestartCurrentRescaledPhysicalDirection
    source p.1 p.2).2
  let curve : ℝ → ℝ := fun t ↦
    twoRestartCurrentPhysicalFullLogMultiplierRemainder
      configuration qa g (t • x, t ^ 2 • e)
  have hO : curve =O[nhds 0] (fun t : ℝ ↦ t ^ 2) := by
    simpa only [curve, qa] using hp g x e
  have hlo : curve =o[nhds 0] (fun t : ℝ ↦ t) :=
    hO.trans_isLittleO (isLittleO_pow_id (by norm_num : 1 < 2))
  have hcurveZero : curve 0 = 0 := by
    change twoRestartCurrentPhysicalScaledFullLogMultiplierRemainder
      configuration g (p, 0) = 0
    exact hzero g
  have hderiv : HasDerivAt curve 0 0 := by
    apply HasDerivAt.of_isLittleO
    simpa only [hcurveZero, sub_zero, smul_zero] using hlo
  calc
    fderiv ℝ
        (twoRestartCurrentPhysicalScaledFullLogMultiplierRemainder
          configuration g) (p, 0) (0, 1) =
        deriv (fun t ↦
          twoRestartCurrentPhysicalScaledFullLogMultiplierRemainder
            configuration g (p, t)) 0 := by
      simpa [ContinuousLinearMap.comp_apply] using
        AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice (hsmooth g)
    _ = 0 := by
      change deriv curve 0 = 0
      exact hderiv.deriv

/-- Both external components admit one joint analytic quadratic coefficient
on the actual `(q,z,t)` tube. -/
theorem exists_twoRestartCurrentPhysicalFullLogMultiplier_weightedCoefficient
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    (hone : ∀ᶠ qa in nhds
        (configuration.source.parameter,
          configuration.source.germ.recovery configuration.source.parameter),
      ∀ g : Fin 2,
        twoRestartCurrentPhysicalExternalMultiplier
          configuration.source configuration.phase_coprime qa.1
          (twoRestartCurrentFixedSheetState
            configuration.source qa.1 qa.2) g = 1)
    (horder : ∀ᶠ qa in nhds
        (configuration.source.parameter,
          configuration.source.germ.recovery configuration.source.parameter),
      ∀ g : Fin 2, ∀ x : CoreDisplacement r, ∀ e : ExternalDisplacement,
        (fun t : ℝ ↦
          twoRestartCurrentPhysicalFullLogMultiplierRemainder
            configuration qa g (t • x, t ^ 2 • e)) =O[nhds 0]
          (fun t : ℝ ↦ t ^ 2)) :
    ∃ coefficient : ScaledPoint r → Fin 2 → ℝ,
      AnalyticAt ℝ coefficient
          ((configuration.source.parameter,
            configuration.source.germ.equilibrium
              configuration.source.restart_ge_two configuration.source.parameter), 0) ∧
        ∀ᶠ pt in nhds
            ((configuration.source.parameter,
              configuration.source.germ.equilibrium
                configuration.source.restart_ge_two configuration.source.parameter), 0),
          ∀ g : Fin 2,
            twoRestartCurrentPhysicalScaledFullLogMultiplierRemainder
                configuration g pt =
              pt.2 ^ 2 * coefficient pt g := by
  let base : ScaledPoint r :=
    ((configuration.source.parameter,
      configuration.source.germ.equilibrium
        configuration.source.restart_ge_two configuration.source.parameter), 0)
  have hface :=
    twoRestartCurrentPhysicalScaledFullLogMultiplierRemainder_face
      configuration hone
  have hlast :=
    twoRestartCurrentPhysicalScaledFullLogMultiplierRemainder_fderiv_last
      configuration hone horder
  choose coefficient hcoefficientAnalytic hcoefficient using
    fun g : Fin 2 ↦ exists_analyticAt_sq_factor_last_at
      (twoRestartCurrentPhysicalScaledFullLogMultiplierRemainder_analyticAt_base
        configuration g)
      (hface.mono fun p hp ↦ hp g)
      (hlast.mono fun p hp ↦ hp g)
  refine ⟨fun pt g ↦ coefficient g pt, ?_, ?_⟩
  · apply AnalyticAt.pi
    exact hcoefficientAnalytic
  · have hall : ∀ᶠ pt in nhds base, ∀ g : Fin 2,
        twoRestartCurrentPhysicalScaledFullLogMultiplierRemainder
            configuration g pt = pt.2 ^ 2 * coefficient g pt := by
      rw [Filter.eventually_all]
      exact hcoefficient
    exact hall

end

end ProofProject
