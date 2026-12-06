module

public import ProofProject.TwoRestartPhysicalWeightedAnalyticity

@[expose] public section


/-!
# Weighted physical scaling on the state tube

The passive variables are the actual parameter and logarithmic rescaled
state. This avoids an auxiliary translated direction chart: at scale `t`,
the core displacement is `t` times the visible `(U,B)` direction and the
external physical mass is `t² amplitude(q) exp(phi)`.
-/

namespace ProofProject

noncomputable section

local notation "State" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))
local notation "CoreDisplacement" => (fun r : ℕ ↦ (Fin r → ℝ))
local notation "ExternalDisplacement" => (Fin 2 → ℝ)
local notation "WeightedDisplacement" =>
  (fun r : ℕ ↦ (CoreDisplacement r × ExternalDisplacement))
local notation "ScaledPoint" => (fun r : ℕ ↦ ((ℝ × State r) × ℝ))
local notation "PhysicalParameter" =>
  (fun r : ℕ ↦ ((ℝ × ℝ) × WeightedDisplacement r))

/-- The weighted physical input represented by `(q,z,t)`. -/
def twoRestartCurrentPhysicalWeightedScaleInput
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (x : ScaledPoint r) : PhysicalParameter r :=
  ((x.1.1, scalarHopfStateA x.1.2),
    (x.2 • (twoRestartCurrentRescaledPhysicalDirection
      source x.1.1 x.1.2).1,
      x.2 ^ 2 • (twoRestartCurrentRescaledPhysicalDirection
        source x.1.1 x.1.2).2))

/-- Recovery defect after the exact weighted physical substitution. -/
def twoRestartCurrentPhysicalScaledRemainderA
    {r : ℕ}
    (configuration : TwoRestartRealizedRegularHopfConfiguration r)
    (x : ScaledPoint r) : ℝ :=
  twoRestartCurrentPhysicalRemainderA configuration
    (twoRestartCurrentPhysicalWeightedScaleInput
      configuration.source x).1
    (twoRestartCurrentPhysicalWeightedScaleInput
      configuration.source x).2

/-- Packed core defect after the exact weighted physical substitution. -/
def twoRestartCurrentPhysicalScaledRemainderCore
    {r : ℕ}
    (configuration : TwoRestartRealizedRegularHopfConfiguration r)
    (x : ScaledPoint r) : CoreDisplacement r :=
  twoRestartCurrentPhysicalRemainderCore configuration
    (twoRestartCurrentPhysicalWeightedScaleInput
      configuration.source x).1
    (twoRestartCurrentPhysicalWeightedScaleInput
      configuration.source x).2

/-- The weighted input is jointly analytic at the retained parameter-state
and zero scale. -/
theorem twoRestartCurrentPhysicalWeightedScaleInput_analyticAt_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    AnalyticAt ℝ (twoRestartCurrentPhysicalWeightedScaleInput source)
      ((source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter), 0) := by
  let z₀ := source.germ.equilibrium source.restart_ge_two source.parameter
  let p : ScaledPoint r := ((source.parameter, z₀), 0)
  have hq : AnalyticAt ℝ (fun x : ScaledPoint r ↦ x.1.1) p :=
    analyticAt_fst.comp analyticAt_fst
  have hz : AnalyticAt ℝ (fun x : ScaledPoint r ↦ x.1.2) p :=
    analyticAt_snd.comp analyticAt_fst
  have ht : AnalyticAt ℝ (fun x : ScaledPoint r ↦ x.2) p := analyticAt_snd
  have hzcoord (i : Fin (r + 3)) : AnalyticAt ℝ
      (fun x : ScaledPoint r ↦ x.1.2 i) p := by
    let proj : State r →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ fun x : ScaledPoint r ↦ x.1.2) p
    exact (proj.analyticAt _).comp hz
  have ha : AnalyticAt ℝ
      (fun x : ScaledPoint r ↦ scalarHopfStateA x.1.2) p := by
    simpa [scalarHopfStateA] using hzcoord 0
  have hnormal : AnalyticAt ℝ
      (fun x : ScaledPoint r ↦
        twoRestartNormalVectorCLM source x.1.2) p := by
    change AnalyticAt ℝ
      ((twoRestartNormalVectorCLM source) ∘
        fun x : ScaledPoint r ↦ x.1.2) p
    exact ((twoRestartNormalVectorCLM source).analyticAt _).comp hz
  have hnormalScaled : AnalyticAt ℝ
      (fun x : ScaledPoint r ↦
        x.2 • twoRestartNormalVectorCLM source x.1.2) p :=
    ht.smul hnormal
  have hamp (g : Fin 2) : AnalyticAt ℝ
      (fun x : ScaledPoint r ↦ source.germ.amplitude x.1.1 g) p := by
    change AnalyticAt ℝ
      ((fun q ↦ source.germ.amplitude q g) ∘
        fun x : ScaledPoint r ↦ x.1.1) p
    exact (source.amplitude_analyticAt g).comp_of_eq hq rfl
  have hphi (g : Fin 2) : AnalyticAt ℝ
      (fun x : ScaledPoint r ↦ scalarHopfStatePhi x.1.2 g) p := by
    simpa [scalarHopfStatePhi] using
      hzcoord ⟨r + 1 + (g : ℕ), by omega⟩
  have hext : AnalyticAt ℝ
      (fun x : ScaledPoint r ↦
        (twoRestartCurrentRescaledPhysicalDirection
          source x.1.1 x.1.2).2) p := by
    apply AnalyticAt.pi
    intro g
    exact (hamp g).mul (hphi g).rexp'
  have hextScaled : AnalyticAt ℝ
      (fun x : ScaledPoint r ↦
        x.2 ^ 2 • (twoRestartCurrentRescaledPhysicalDirection
          source x.1.1 x.1.2).2) p :=
    (ht.pow 2).smul hext
  change AnalyticAt ℝ
    (fun x : ScaledPoint r ↦
      ((x.1.1, scalarHopfStateA x.1.2),
        (x.2 • twoRestartNormalVectorCLM source x.1.2,
          x.2 ^ 2 • fun g ↦ source.germ.amplitude x.1.1 g *
            Real.exp (scalarHopfStatePhi x.1.2 g)))) p
  exact (hq.prod ha).prod (hnormalScaled.prod hextScaled)

@[simp] theorem twoRestartCurrentPhysicalWeightedScaleInput_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    twoRestartCurrentPhysicalWeightedScaleInput source
        ((source.parameter,
          source.germ.equilibrium source.restart_ge_two source.parameter), 0) =
      ((source.parameter, source.germ.recovery source.parameter), 0) := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · simp [twoRestartCurrentPhysicalWeightedScaleInput,
        ScalarHopfLeadingGerm.equilibrium]
  · ext <;> simp [twoRestartCurrentPhysicalWeightedScaleInput]

/-- Both physically scaled defects are jointly analytic at the base of the
logarithmic state tube. -/
theorem twoRestartCurrentPhysicalScaledRemainders_analyticAt_base
    {r : ℕ}
    (configuration : TwoRestartRealizedRegularHopfConfiguration r) :
    AnalyticAt ℝ
        (twoRestartCurrentPhysicalScaledRemainderA configuration)
        ((configuration.source.parameter,
          configuration.source.germ.equilibrium
            configuration.source.restart_ge_two configuration.source.parameter), 0) ∧
      AnalyticAt ℝ
        (twoRestartCurrentPhysicalScaledRemainderCore configuration)
        ((configuration.source.parameter,
          configuration.source.germ.equilibrium
            configuration.source.restart_ge_two configuration.source.parameter), 0) := by
  have hinput :=
    twoRestartCurrentPhysicalWeightedScaleInput_analyticAt_base
      configuration.source
  obtain ⟨hA, hcore⟩ :=
    twoRestartCurrentPhysicalRemainders_joint_analyticAt configuration
  constructor
  · exact hA.comp_of_eq hinput
      (twoRestartCurrentPhysicalWeightedScaleInput_base configuration.source)
  · exact hcore.comp_of_eq hinput
      (twoRestartCurrentPhysicalWeightedScaleInput_base configuration.source)

/-- The physical insertion used in the weighted defects is the
real-scale current state. -/
theorem twoRestartCurrentPhysicalWeightedScaleInput_state
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (x : ScaledPoint r) :
    twoRestartCurrentParametricPhysicalState source
        (twoRestartCurrentPhysicalWeightedScaleInput source x).1
        (twoRestartCurrentPhysicalWeightedScaleInput source x).2 =
      twoRestartCurrentRealPhysicalScaleState
        source x.1.1 x.2 x.1.2 := by
  exact twoRestartCurrentParametricPhysicalState_weightedScale
    source x.1.1 x.2 x.1.2

end

end ProofProject
