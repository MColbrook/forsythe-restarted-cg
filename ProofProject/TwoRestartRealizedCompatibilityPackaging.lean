module

public import ProofProject.TwoRestartCurrentRegularWeightTube
public import ProofProject.SpectralPeriodicOrbitTimeScale
public import ProofProject.AnalyticUniformC1Tube
public import ProofProject.TwoRestartRealizedSelectedExactShadow

@[expose] public section


/-!
# Packaging the concrete current remainder into uniform compatibility

This module isolates the only analytic input still required from the
weighted-jet calculation: a joint analytic extension of the
current logarithmic remainder which agrees with every sufficiently
large inverse-natural slice. From that input it constructs all compact
uniform-C1, regular-weight, and robust periodic-orbit data in
`TwoRestartLocalRescalingCompatibility`.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped Topology

local notation "SourceState" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))
local notation "ScaledPoint" => (fun r : ℕ ↦ ((ℝ × SourceState r) × ℝ))

namespace TwoRestartRealizedRegularHopfConfiguration

/-- The weighted-jet extension property. The extension is joint
in parameter, logarithmically rescaled state, and the real scale. Its local
slice identity is stated only at positive inverse-natural scales, exactly as
needed by the discrete reconstruction. -/
structure HasConcreteCurrentRemainderExtension {r : ℕ}
    (configuration : TwoRestartRealizedRegularHopfConfiguration r) where
  extension : ScaledPoint r → SourceState r
  extension_analyticAt : AnalyticAt ℝ extension
    ((configuration.source.parameter,
      configuration.source.germ.equilibrium
        configuration.source.restart_ge_two
        configuration.source.parameter), 0)
  eventually_eq_invNat :
    ∀ᶠ x in nhds
        ((configuration.source.parameter,
          configuration.source.germ.equilibrium
            configuration.source.restart_ge_two
            configuration.source.parameter), 0),
      ∀ n : ℕ, 1 ≤ n → x.2 = (n : ℝ)⁻¹ →
        twoRestartCurrentExactLogRescaledRemainder
            configuration.source configuration.regular.phase_coprime
            x.1.1 n x.1.2 = extension x

end TwoRestartRealizedRegularHopfConfiguration

/-- Restrict a uniformly controlled analytic map on
`((parameter × state) × scale)` to one fixed parameter and scale.  The
canonical state inclusion has operator norm at most one. -/
private theorem uniform_c1_on_fixed_parameter_scale_of_closedBall
    {r : ℕ} {f : ScaledPoint r → SourceState r}
    {base : ScaledPoint r} {rho C q t : ℝ} {V : Set (SourceState r)}
    (hC : 0 ≤ C)
    (hbound : ∀ p ∈ Metric.closedBall base rho,
      AnalyticAt ℝ f p ∧ ‖f p‖ ≤ C ∧ ‖fderiv ℝ f p‖ ≤ C)
    (hslice : ∀ z ∈ V, ((q, z), t) ∈ Metric.closedBall base rho) :
    ContDiffOn ℝ 1 (fun z : SourceState r ↦ f ((q, z), t)) V ∧
      ∀ z ∈ V, ‖f ((q, z), t)‖ ≤ C ∧
        ‖fderiv ℝ (fun y : SourceState r ↦ f ((q, y), t)) z‖ ≤ C := by
  have hanalytic (z : SourceState r) (hz : z ∈ V) :
      AnalyticAt ℝ (fun y : SourceState r ↦ f ((q, y), t)) z := by
    exact (hbound ((q, z), t) (hslice z hz)).1.comp_of_eq
      ((analyticAt_const.prod analyticAt_id).prod analyticAt_const) rfl
  constructor
  · intro z hz
    exact (hanalytic z hz).contDiffAt.contDiffWithinAt
  · intro z hz
    refine ⟨(hbound ((q, z), t) (hslice z hz)).2.1, ?_⟩
    let inc : SourceState r →L[ℝ] ScaledPoint r :=
      ((0 : SourceState r →L[ℝ] ℝ).prod
        (ContinuousLinearMap.id ℝ (SourceState r))).prod
          (0 : SourceState r →L[ℝ] ℝ)
    have hinc : HasFDerivAt
        (fun y : SourceState r ↦ ((q, y), t)) inc z := by
      exact ((hasFDerivAt_const (x := z) (c := q)).prodMk
        (hasFDerivAt_id z)).prodMk
          (hasFDerivAt_const (x := z) (c := t))
    have hfull :=
      (hbound ((q, z), t) (hslice z hz)).1.differentiableAt.hasFDerivAt
    have hcomp : HasFDerivAt (fun y : SourceState r ↦ f ((q, y), t))
        ((fderiv ℝ f ((q, z), t)).comp inc) z := by
      simpa only [Function.comp_def] using hfull.comp z hinc
    have hincNorm : ‖inc‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      simp [inc]
    rw [hcomp.fderiv]
    calc
      ‖(fderiv ℝ f ((q, z), t)).comp inc‖ ≤
          ‖fderiv ℝ f ((q, z), t)‖ * ‖inc‖ :=
        (fderiv ℝ f ((q, z), t)).opNorm_comp_le inc
      _ ≤ C * 1 :=
        mul_le_mul (hbound ((q, z), t) (hslice z hz)).2.2 hincNorm
          (norm_nonneg _) hC
      _ = C := mul_one C

namespace TwoRestartRealizedRegularHopfConfiguration

/-- A concrete analytic extension of the current remainder supplies
the parameter-uniform local compatibility required by the selected pipeline. No persistence or realization hypothesis is used here. -/
theorem HasConcreteCurrentRemainderExtension.hasUniformLocalCompatibility
    {r : ℕ}
    {configuration : TwoRestartRealizedRegularHopfConfiguration r}
    (hrem : configuration.HasConcreteCurrentRemainderExtension) :
    configuration.HasUniformLocalCompatibility := by
  let regular := configuration.regular
  let source := regular.source
  let z₀ : SourceState r :=
    source.germ.equilibrium source.restart_ge_two source.parameter
  let base : ScaledPoint r := ((source.parameter, z₀), 0)
  obtain ⟨rhoAnalytic, CAnalytic, hrhoAnalytic, hCAnalytic,
      hAnalyticBound, _hLipschitz⟩ :=
    AnalyticAt.exists_uniform_value_fderiv_closedBall
      hrem.extension_analyticAt
  obtain ⟨rhoWeight, CWeight, hrhoWeight, hCWeight,
      hWeightRegular, hVisible⟩ :=
    exists_twoRestartCurrentRegularWeight_closedBall regular
  have hLocal : ∀ᶠ x in nhds base,
      (∀ n : ℕ, 1 ≤ n → x.2 = (n : ℝ)⁻¹ →
        twoRestartCurrentExactLogRescaledRemainder
            source regular.phase_coprime x.1.1 n x.1.2 =
          hrem.extension x) ∧
      (x.2 ≠ 0 →
        x.1.1 ∈ source.parameterDomain ∧
        (∀ g : Fin 2, 0 < source.germ.amplitude x.1.1 g) ∧
        TwoRestartCurrentInputRegularData source
          regular.phase_coprime x.1.1
          (twoRestartCurrentRealPhysicalScaleState
            source x.1.1 x.2 x.1.2) ∧
        TwoRestartCurrentOutputRegularData source
          regular.phase_coprime x.1.1
          (twoRestartCurrentRealScaledReturnedWeight regular x)) := by
    exact hrem.eventually_eq_invNat.and
      (twoRestartCurrentRegularData_eventually_realScaled regular)
  obtain ⟨eps, heps, hLocalBall⟩ := Metric.mem_nhds_iff.mp hLocal
  let rho := min rhoAnalytic (min rhoWeight (eps / 2))
  have hrho : 0 < rho := by
    dsimp only [rho]
    exact lt_min hrhoAnalytic (lt_min hrhoWeight (by linarith))
  have hrhoAnalytic' : rho ≤ rhoAnalytic := by
    exact min_le_left _ _
  have hrhoWeight' : rho ≤ rhoWeight := by
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hrhoEps : rho < eps := by
    dsimp only [rho]
    apply lt_of_le_of_lt (min_le_right _ _)
    apply lt_of_le_of_lt (min_le_right _ _)
    linarith
  have hAmplitude : ∀ᶠ q in nhds source.parameter,
      ∀ g : Fin 2, 0 < source.germ.amplitude q g := by
    rw [eventually_all]
    intro g
    exact (source.amplitude_analyticAt g).continuousAt.eventually
      (Ioi_mem_nhds (source.amplitude_pos g))
  have hParameterGood :
      {q : ℝ | q ∈ source.parameterDomain ∧
        ∀ g : Fin 2, 0 < source.germ.amplitude q g} ∈
          nhds source.parameter := by
    filter_upwards [source.parameterDomain_mem_nhds, hAmplitude] with q hq hamp
    exact ⟨hq, hamp⟩
  let parameterTube : Set ℝ :=
    Metric.ball source.parameter (rho / 4) ∩
      {q : ℝ | q ∈ source.parameterDomain ∧
        ∀ g : Fin 2, 0 < source.germ.amplitude q g}
  let stateTube : Set (SourceState r) := Metric.ball z₀ (rho / 4)
  have hparameterTube : parameterTube ∈ nhds source.parameter := by
    exact inter_mem
      (Metric.ball_mem_nhds source.parameter (by linarith)) hParameterGood
  have hstateTube : stateTube ∈ nhds z₀ :=
    Metric.ball_mem_nhds z₀ (by linarith)
  have hinvTend : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hinvEvent : ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ ∈ Metric.ball (0 : ℝ) (rho / 4) :=
    hinvTend.eventually (Metric.ball_mem_nhds 0 (by linarith))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hinvEvent
  let N := max 1 N₀
  have hNpos : 1 ≤ N := le_max_left _ _
  have hNinv {n : ℕ} (hn : N ≤ n) :
      (n : ℝ)⁻¹ ∈ Metric.ball (0 : ℝ) (rho / 4) :=
    hN₀ n ((le_max_right 1 N₀).trans hn)
  change regular.HasUniformLocalCompatibility
  refine ⟨parameterTube, hparameterTube, stateTube, hstateTube, ?_⟩
  intro periodic hqTube horbit
  rcases hqTube with ⟨hqBall, hq, hamp⟩
  let chart := twoRestartCurrentLocalReconstruction source
    regular.phase_coprime hq hamp
  have hslice {n : ℕ} (hn : N ≤ n) {z : SourceState r}
      (hz : z ∈ stateTube) :
      ((periodic.orbitParameter, z), (n : ℝ)⁻¹) ∈
        Metric.closedBall base rho := by
    rw [← closedBall_prod_same]
    constructor
    · rw [← closedBall_prod_same]
      exact ⟨Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (by linarith) hqBall),
        Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (by linarith) hz)⟩
    · exact Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith) (hNinv hn))
  have hsliceAnalytic {n : ℕ} (hn : N ≤ n) {z : SourceState r}
      (hz : z ∈ stateTube) :
      ((periodic.orbitParameter, z), (n : ℝ)⁻¹) ∈
        Metric.closedBall base rhoAnalytic :=
    Metric.closedBall_subset_closedBall hrhoAnalytic' (hslice hn hz)
  have hsliceWeight {n : ℕ} (hn : N ≤ n) {z : SourceState r}
      (hz : z ∈ stateTube) :
      ((periodic.orbitParameter, z), (n : ℝ)⁻¹) ∈
        Metric.closedBall base rhoWeight :=
    Metric.closedBall_subset_closedBall hrhoWeight' (hslice hn hz)
  have hsliceLocal {n : ℕ} (hn : N ≤ n) {z : SourceState r}
      (hz : z ∈ stateTube) :=
    hLocalBall (Metric.closedBall_subset_ball hrhoEps (hslice hn hz))
  have hUniform : chart.HasUniformC1RemainderOn N stateTube := by
    refine ⟨CAnalytic, hCAnalytic, ?_⟩
    intro n hn
    have hnPos : 1 ≤ n := hNpos.trans hn
    have hinvNe : (n : ℝ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hnPos))
    have hExtSlice :=
      uniform_c1_on_fixed_parameter_scale_of_closedBall
        hCAnalytic hAnalyticBound
        (fun z hz ↦ hsliceAnalytic hn hz)
    have hEq (z : SourceState r) (hz : z ∈ stateTube) :
        chart.remainder n z =
          hrem.extension ((periodic.orbitParameter, z), (n : ℝ)⁻¹) := by
      rw [twoRestartCurrentLocalReconstruction_remainder]
      exact (hsliceLocal hn hz).1 n hnPos rfl
    refine ⟨?_, hExtSlice.1.congr hEq, ?_⟩
    · intro z hz
      have hdata := (hsliceLocal hn hz).2 hinvNe
      change 1 ≤ n ∧
        TwoRestartCurrentInputRegularData source
          regular.phase_coprime periodic.orbitParameter
          (twoRestartCurrentRescaledPhysicalState
            source periodic.orbitParameter n z) ∧
        TwoRestartCurrentOutputRegularData source
          regular.phase_coprime periodic.orbitParameter
          (twoRestartCurrentRescaledReturnedWeight
            source regular.phase_coprime periodic.orbitParameter n z)
      refine ⟨hnPos, ?_, ?_⟩
      · rw [twoRestartCurrentRescaledPhysicalState,
          twoRestartLogExternalToPhysical_logScaleState source hnPos,
          ← twoRestartCurrentRealPhysicalScaleState_invNat]
        exact hdata.2.2.1
      · rw [← twoRestartCurrentRealScaledReturnedWeight_invNat
          regular hnPos]
        exact hdata.2.2.2
    · intro z hz
      refine ⟨?_, ?_⟩
      · rw [hEq z hz]
        exact (hExtSlice.2 z hz).1
      · have hevent : chart.remainder n =ᶠ[nhds z]
            fun y : SourceState r ↦
              hrem.extension
                ((periodic.orbitParameter, y), (n : ℝ)⁻¹) := by
          filter_upwards [Metric.isOpen_ball.eventually_mem hz] with y hy
          exact hEq y hy
        rw [hevent.fderiv_eq]
        exact (hExtSlice.2 z hz).2
  have hRegular : chart.HasRegularWeightTubeOn N stateTube := by
    apply twoRestartCurrentLocalReconstruction_hasRegularWeightTubeOn_of_closedBall
      regular hq hamp hNpos hCWeight
    · intro x hx ht
      exact hWeightRegular x
        (Metric.closedBall_subset_closedBall hrhoWeight' hx) ht
    · intro x hx
      exact hVisible x
        (Metric.closedBall_subset_closedBall hrhoWeight' hx)
    · intro n hn z hz
      exact hslice hn hz
  obtain ⟨orbitRadius, horbitRadius, horbitTube⟩ :=
    periodic.exists_orbitTubeRadius Metric.isOpen_ball horbit
  exact ⟨{
    chart := chart
    initialIndex := N
    initialIndex_pos := hNpos
    neighborhood := stateTube
    neighborhood_isOpen := Metric.isOpen_ball
    neighborhood_convex := convex_ball z₀ (rho / 4)
    orbitTubeRadius := orbitRadius
    orbitTubeRadius_pos := horbitRadius
    orbit_tube_mem := horbitTube
    periodic_orbit_mem := by
      intro t
      rw [← periodic.physicalOrbitProfile_timeScale_mul t]
      exact horbit _
    uniform_remainder := hUniform
    regular_weight_tube := hRegular
  }⟩

end TwoRestartRealizedRegularHopfConfiguration

end

end ProofProject
