module

public import ProofProject.TwoRestartCurrentRegularBase

@[expose] public section


/-!
# A real rescaling parameter for the current chart

The logarithmic chart is only evaluated at positive integer scales. Its
physical weights, however, have an analytic extension through scale `t = 0`:
the normal variables are multiplied by `t` and the external masses by `t²`.
This module gives that joint extension and the analytic input and returned
weight maps used to obtain one uniform regular collar.
-/

namespace ProofProject

noncomputable section

local notation "TwoRestartState" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))
local notation "TwoRestartWeight" => (fun r : ℕ ↦ (Fin (r + 4) → ℝ))
local notation "TwoRestartScaledPoint" =>
  (fun r : ℕ ↦ ((ℝ × TwoRestartState r) × ℝ))

/-- Analytic physical extension of the scaling, with real scale `t`. -/
def twoRestartCurrentRealPhysicalScaleState
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q t : ℝ) (z : TwoRestartState r) : TwoRestartState r :=
  scalarHopfStateJoin source.restart_ge_two (scalarHopfStateA z)
    (t * scalarHopfStateU z)
    (fun j ↦ source.germ.criticalB q j + t * scalarHopfStateB z j)
    (fun g ↦ t ^ 2 * source.germ.amplitude q g *
      Real.exp (scalarHopfStatePhi z g))

/-- Parameter-state pair represented by a real physical scale. -/
def twoRestartCurrentRealPhysicalScaleJoint
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (x : TwoRestartScaledPoint r) : ℝ × TwoRestartState r :=
  (x.1.1, twoRestartCurrentRealPhysicalScaleState
    source x.1.1 x.2 x.1.2)

/-- The real extension specializes to the integer physical scaling at
`t = n⁻¹`. -/
theorem twoRestartCurrentRealPhysicalScaleState_invNat
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (n : ℕ) (z : TwoRestartState r) :
    twoRestartCurrentRealPhysicalScaleState source q (n : ℝ)⁻¹ z =
      twoRestartPhysicalScaleState source q n z := by
  rfl

/-- At real scale zero every state is projected to the moving fixed sheet. -/
theorem twoRestartCurrentRealPhysicalScaleState_zero
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (z : TwoRestartState r) :
    twoRestartCurrentRealPhysicalScaleState source q 0 z =
      twoRestartCurrentFixedSheetState source q
        (scalarHopfStateA z) := by
  apply scalarHopfState_ext source.restart_ge_two
  · simp [twoRestartCurrentRealPhysicalScaleState,
      twoRestartCurrentFixedSheetState]
  · simp [twoRestartCurrentRealPhysicalScaleState,
      twoRestartCurrentFixedSheetState]
  · funext j
    simp [twoRestartCurrentRealPhysicalScaleState,
      twoRestartCurrentFixedSheetState]
  · funext g
    simp [twoRestartCurrentRealPhysicalScaleState,
      twoRestartCurrentFixedSheetState]

/-- The joint real physical scaling is analytic at the retained state and
zero scale. -/
theorem twoRestartCurrentRealPhysicalScaleJoint_analyticAt_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    AnalyticAt ℝ (twoRestartCurrentRealPhysicalScaleJoint source)
      ((source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter), 0) := by
  let z₀ := source.germ.equilibrium source.restart_ge_two source.parameter
  let p : TwoRestartScaledPoint r := ((source.parameter, z₀), 0)
  have hq : AnalyticAt ℝ
      (fun x : TwoRestartScaledPoint r ↦ x.1.1) p :=
    analyticAt_fst.comp analyticAt_fst
  have hz : AnalyticAt ℝ
      (fun x : TwoRestartScaledPoint r ↦ x.1.2) p :=
    analyticAt_snd.comp analyticAt_fst
  have ht : AnalyticAt ℝ
      (fun x : TwoRestartScaledPoint r ↦ x.2) p := analyticAt_snd
  have hzcoord (i : Fin (r + 3)) : AnalyticAt ℝ
      (fun x : TwoRestartScaledPoint r ↦ x.1.2 i) p := by
    let proj : TwoRestartState r →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ fun x : TwoRestartScaledPoint r ↦ x.1.2) p
    exact (proj.analyticAt _).comp hz
  have ha : AnalyticAt ℝ
      (fun x : TwoRestartScaledPoint r ↦ scalarHopfStateA x.1.2) p := by
    simpa [scalarHopfStateA] using hzcoord (0 : Fin (r + 3))
  have hu : AnalyticAt ℝ
      (fun x : TwoRestartScaledPoint r ↦ scalarHopfStateU x.1.2) p := by
    simpa [scalarHopfStateU] using hzcoord (1 : Fin (r + 3))
  have hB (j : Fin (r - 1)) : AnalyticAt ℝ
      (fun x : TwoRestartScaledPoint r ↦ scalarHopfStateB x.1.2 j) p := by
    simpa [scalarHopfStateB] using hzcoord ⟨(j : ℕ) + 2, by omega⟩
  have hphi (g : Fin 2) : AnalyticAt ℝ
      (fun x : TwoRestartScaledPoint r ↦ scalarHopfStatePhi x.1.2 g) p := by
    simpa [scalarHopfStatePhi] using
      hzcoord ⟨r + 1 + (g : ℕ), by omega⟩
  have hequilibrium : AnalyticAt ℝ
      (source.germ.equilibrium source.restart_ge_two) source.parameter := by
    simpa [source.hopf_parameter, source.hopf_equilibrium_eq] using
      source.hopfFamily.equilibrium_analyticAt
  have hequilibriumComp : AnalyticAt ℝ
      (fun x : TwoRestartScaledPoint r ↦
        source.germ.equilibrium source.restart_ge_two x.1.1) p := by
    exact hequilibrium.comp
      (f := fun x : TwoRestartScaledPoint r ↦ x.1.1) hq
  have hcritical (j : Fin (r - 1)) : AnalyticAt ℝ
      (fun x : TwoRestartScaledPoint r ↦
        source.germ.criticalB x.1.1 j) p := by
    let proj : TwoRestartState r →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) ⟨(j : ℕ) + 2, by omega⟩
    have hcoord : AnalyticAt ℝ
        (fun x : TwoRestartScaledPoint r ↦
          scalarHopfStateB
            (source.germ.equilibrium source.restart_ge_two x.1.1) j) p := by
      change AnalyticAt ℝ
        (proj ∘ fun x : TwoRestartScaledPoint r ↦
          source.germ.equilibrium source.restart_ge_two x.1.1) p
      exact (proj.analyticAt _).comp hequilibriumComp
    simpa [ScalarHopfLeadingGerm.equilibrium] using hcoord
  have hamp (g : Fin 2) : AnalyticAt ℝ
      (fun x : TwoRestartScaledPoint r ↦
        source.germ.amplitude x.1.1 g) p := by
    exact (source.amplitude_analyticAt g).comp
      (f := fun x : TwoRestartScaledPoint r ↦ x.1.1) hq
  have huScaled : AnalyticAt ℝ
      (fun x : TwoRestartScaledPoint r ↦
        x.2 * scalarHopfStateU x.1.2) p := ht.mul hu
  have hBScaled : AnalyticAt ℝ
      (fun x : TwoRestartScaledPoint r ↦ fun j ↦
        source.germ.criticalB x.1.1 j +
          x.2 * scalarHopfStateB x.1.2 j) p := by
    apply AnalyticAt.pi
    intro j
    exact (hcritical j).add (ht.mul (hB j))
  have hext : AnalyticAt ℝ
      (fun x : TwoRestartScaledPoint r ↦ fun g ↦
        x.2 ^ 2 * source.germ.amplitude x.1.1 g *
          Real.exp (scalarHopfStatePhi x.1.2 g)) p := by
    apply AnalyticAt.pi
    intro g
    exact ((ht.pow 2).mul (hamp g)).mul (hphi g).rexp'
  have hblocks : AnalyticAt ℝ
      (fun x : TwoRestartScaledPoint r ↦
        (((scalarHopfStateA x.1.2,
            x.2 * scalarHopfStateU x.1.2),
          (fun j ↦ source.germ.criticalB x.1.1 j +
              x.2 * scalarHopfStateB x.1.2 j,
            fun g ↦ x.2 ^ 2 * source.germ.amplitude x.1.1 g *
              Real.exp (scalarHopfStatePhi x.1.2 g))))) p :=
    (ha.prod huScaled).prod (hBScaled.prod hext)
  have hstate : AnalyticAt ℝ
      (fun x : TwoRestartScaledPoint r ↦
        twoRestartCurrentRealPhysicalScaleState
          source x.1.1 x.2 x.1.2) p := by
    change AnalyticAt ℝ
      ((scalarHopfStateJoinCLM source.restart_ge_two) ∘
        fun x : TwoRestartScaledPoint r ↦
          (((scalarHopfStateA x.1.2,
              x.2 * scalarHopfStateU x.1.2),
            (fun j ↦ source.germ.criticalB x.1.1 j +
                x.2 * scalarHopfStateB x.1.2 j,
              fun g ↦ x.2 ^ 2 * source.germ.amplitude x.1.1 g *
                Real.exp (scalarHopfStatePhi x.1.2 g))))) p
    exact ((scalarHopfStateJoinCLM source.restart_ge_two).analyticAt _).comp
      hblocks
  exact hq.prod hstate

/-- Input specified weight along the analytic real-scale extension. -/
def twoRestartCurrentRealScaledInputWeight
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    (x : TwoRestartScaledPoint r) : TwoRestartWeight r :=
  twoRestartCurrentIntrinsicChartToWeight configuration.source
    configuration.phase_coprime x.1.1
      (twoRestartCurrentRealPhysicalScaleState
        configuration.source x.1.1 x.2 x.1.2)

/-- Returned specified weight along the analytic real-scale extension. -/
def twoRestartCurrentRealScaledReturnedWeight
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    (x : TwoRestartScaledPoint r) : TwoRestartWeight r :=
  spectralExactSquaredWeightReturn configuration.source x.1.1
    (twoRestartCurrentRealScaledInputWeight configuration x)

/-- The joint scale map sends the retained zero-scale point to the retained
physical equilibrium. -/
@[simp] theorem twoRestartCurrentRealPhysicalScaleJoint_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    twoRestartCurrentRealPhysicalScaleJoint source
        ((source.parameter,
          source.germ.equilibrium source.restart_ge_two source.parameter), 0) =
      (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter) := by
  apply Prod.ext
  · rfl
  · change twoRestartCurrentRealPhysicalScaleState source
        source.parameter 0
          (source.germ.equilibrium source.restart_ge_two source.parameter) = _
    rw [twoRestartCurrentRealPhysicalScaleState_zero]
    rfl

/-- The analytic real-scale input weight is the embedded positive `P` phase
at the retained zero-scale point. -/
@[simp] theorem twoRestartCurrentRealScaledInputWeight_base
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    twoRestartCurrentRealScaledInputWeight configuration
        ((configuration.source.parameter,
          configuration.source.germ.equilibrium
            configuration.source.restart_ge_two
            configuration.source.parameter), 0) =
      twoRestartEmbeddedPhasePWeight configuration.source := by
  unfold twoRestartCurrentRealScaledInputWeight
  rw [twoRestartCurrentRealPhysicalScaleState_zero]
  change twoRestartCurrentIntrinsicChartToWeight configuration.source
      configuration.phase_coprime configuration.source.parameter
        (configuration.source.germ.equilibrium
          configuration.source.restart_ge_two
          configuration.source.parameter) = _
  exact twoRestartCurrentIntrinsicChartToWeight_base
    configuration.source configuration.phase_coprime

/-- Input weight is jointly analytic in parameter, unscaled state, and real
scale at the retained zero-scale point. -/
theorem twoRestartCurrentRealScaledInputWeight_analyticAt_base
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    AnalyticAt ℝ (twoRestartCurrentRealScaledInputWeight configuration)
      ((configuration.source.parameter,
        configuration.source.germ.equilibrium
          configuration.source.restart_ge_two
          configuration.source.parameter), 0) := by
  let source := configuration.source
  let p : TwoRestartScaledPoint r :=
    ((source.parameter,
      source.germ.equilibrium source.restart_ge_two source.parameter), 0)
  change AnalyticAt ℝ
    ((fun qz : ℝ × TwoRestartState r ↦
        twoRestartCurrentIntrinsicChartToWeight source
          configuration.phase_coprime qz.1 qz.2) ∘
      twoRestartCurrentRealPhysicalScaleJoint source) p
  exact (twoRestartCurrentIntrinsicChartToWeight_joint_analyticAt_base
    source configuration.phase_coprime).comp_of_eq
      (twoRestartCurrentRealPhysicalScaleJoint_analyticAt_base source)
      (twoRestartCurrentRealPhysicalScaleJoint_base source)

/-- The returned weight has the same retained zero-scale value. -/
@[simp] theorem twoRestartCurrentRealScaledReturnedWeight_base
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    twoRestartCurrentRealScaledReturnedWeight configuration
        ((configuration.source.parameter,
          configuration.source.germ.equilibrium
            configuration.source.restart_ge_two
            configuration.source.parameter), 0) =
      twoRestartEmbeddedPhasePWeight configuration.source := by
  unfold twoRestartCurrentRealScaledReturnedWeight
  rw [twoRestartCurrentRealScaledInputWeight_base]
  exact twoRestartExactSquaredWeightReturn_phaseP configuration

/-- Returned weight is jointly analytic in parameter, unscaled state, and
real scale at the retained zero-scale point. -/
theorem twoRestartCurrentRealScaledReturnedWeight_analyticAt_base
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    AnalyticAt ℝ
      (twoRestartCurrentRealScaledReturnedWeight configuration)
      ((configuration.source.parameter,
        configuration.source.germ.equilibrium
          configuration.source.restart_ge_two
          configuration.source.parameter), 0) := by
  let source := configuration.source
  let p : TwoRestartScaledPoint r :=
    ((source.parameter,
      source.germ.equilibrium source.restart_ge_two source.parameter), 0)
  have hq : AnalyticAt ℝ
      (fun x : TwoRestartScaledPoint r ↦ x.1.1) p :=
    analyticAt_fst.comp analyticAt_fst
  have hw : AnalyticAt ℝ
      (twoRestartCurrentRealScaledInputWeight configuration) p := by
    simpa only [p, source] using
      twoRestartCurrentRealScaledInputWeight_analyticAt_base configuration
  have hpair : AnalyticAt ℝ
      (fun x : TwoRestartScaledPoint r ↦
        (x.1.1, twoRestartCurrentRealScaledInputWeight configuration x)) p :=
    hq.prod hw
  change AnalyticAt ℝ
    ((fun qw : ℝ × TwoRestartWeight r ↦
        spectralExactSquaredWeightReturn source qw.1 qw.2) ∘
      fun x : TwoRestartScaledPoint r ↦
        (x.1.1, twoRestartCurrentRealScaledInputWeight configuration x)) p
  exact (twoRestartExactSquaredWeightReturn_joint_analyticAt_phaseP
    configuration).comp_of_eq hpair (by
      apply Prod.ext
      · rfl
      · exact twoRestartCurrentRealScaledInputWeight_base configuration)

/-- At positive integer indices the analytic extension is the
input weight used by the logarithmic rescaled return. -/
theorem twoRestartCurrentRealScaledInputWeight_invNat
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    {n : ℕ} (hn : 1 ≤ n) (q : ℝ) (z : TwoRestartState r) :
    twoRestartCurrentRealScaledInputWeight configuration
        ((q, z), (n : ℝ)⁻¹) =
      twoRestartCurrentIntrinsicLogChartToWeight configuration.source
        configuration.phase_coprime q
          (twoRestartLogScaleState configuration.source q n z) := by
  unfold twoRestartCurrentRealScaledInputWeight
    twoRestartCurrentIntrinsicLogChartToWeight
  rw [twoRestartCurrentRealPhysicalScaleState_invNat,
    ← twoRestartLogExternalToPhysical_logScaleState
      configuration.source hn]

/-- The same specialization identifies the analytic returned weight with the
weight used in the exact logarithmic rescaled return. -/
theorem twoRestartCurrentRealScaledReturnedWeight_invNat
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    {n : ℕ} (hn : 1 ≤ n) (q : ℝ) (z : TwoRestartState r) :
    twoRestartCurrentRealScaledReturnedWeight configuration
        ((q, z), (n : ℝ)⁻¹) =
      twoRestartCurrentRescaledReturnedWeight configuration.source
        configuration.phase_coprime q n z := by
  unfold twoRestartCurrentRealScaledReturnedWeight
    twoRestartCurrentRescaledReturnedWeight
  rw [twoRestartCurrentRealScaledInputWeight_invNat configuration hn]

end

end ProofProject
