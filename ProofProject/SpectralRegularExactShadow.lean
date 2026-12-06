module

public import ProofProject.SpectralPeriodicEulerBounds
public import ProofProject.SpectralPeriodicLiteralLeadingDynamics
public import ProofProject.TwoRestartAffineCoordinateReconstruction
public import ProofProject.TwoRestartRegularConfiguration
public import ProofProject.SpectralCriticalEulerSplitting
public import ProofProject.CriticalEulerExactShadow
public import ProofProject.PeriodicODEEulerDefect

@[expose] public section


/-!
# Generic exact shadow on the regular carrier

This module combines the dimension-independent five-block Green estimate
with a localized exact reconstruction. The hypotheses are ordinary
tube estimates and local chart regularity. The conclusion contains an exact
coordinate orbit, exact covariance to the one fixed squared-weight return,
and membership in the regular physical-weight tube at every tail index.
-/

namespace ProofProject

noncomputable section

open Filter Set

local notation "SourceState" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))

/-- The complete generic output before applying the visible-coordinate
identity from the regular tube. -/
structure LogTimeExactCoordinateShadow
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {periodic : SpectralNonconstantCenteredPeriodicProfile source}
    (compat : TwoRestartLocalRescalingCompatibility periodic) where
  radius : ℝ
  radius_pos : 0 < radius
  initialIndex : ℕ
  initialIndex_ge : compat.initialIndex ≤ initialIndex
  initialIndex_pos : 1 ≤ initialIndex
  error : ℕ → SourceState r
  error_tendsto_zero : Tendsto error atTop (nhds 0)
  normalized_error_bound : ∀ n,
    ‖sqrtShiftWeight initialIndex n • error n‖ ≤ radius
  state_mem : ∀ n,
    periodicEulerShadowReference periodic.physicalOrbitProfile 0
        initialIndex n + error n ∈ compat.neighborhood
  exact_rescaled_step : ∀ n,
    compat.chart.rescaledReturn (initialIndex + n + 1)
        (periodicEulerShadowReference periodic.physicalOrbitProfile 0
          initialIndex n + error n) =
      periodicEulerShadowReference periodic.physicalOrbitProfile 0
          initialIndex (n + 1) + error (n + 1)
  weight_covariance : ∀ n,
    spectralExactSquaredWeightReturn source periodic.orbitParameter
        (compat.chart.reconstruct (initialIndex + n + 1)
          (periodicEulerShadowReference periodic.physicalOrbitProfile 0
            initialIndex n + error n)) =
      compat.chart.reconstruct (initialIndex + n + 2)
        (periodicEulerShadowReference periodic.physicalOrbitProfile 0
          initialIndex (n + 1) + error (n + 1))

set_option maxHeartbeats 1000000 in
/-- A regular local reconstruction and the source's canonical spectral
splitting produce an exact shadow on every sufficiently late harmonic tail. -/
theorem exists_logTimeExactCoordinateShadow
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (periodic : SpectralNonconstantCenteredPeriodicProfile source)
    (htime : 0 < periodic.orbitTimeScale)
    (compat : TwoRestartLocalRescalingCompatibility periodic)
    (leadingRadius orbitRadius radius epsilon leadingC : ℝ)
    (hradius : 0 < radius)
    (hradiusTube : radius ≤ compat.orbitTubeRadius)
    (hepsilon : 0 < epsilon)
    (hleadingC : 0 ≤ leadingC)
    (hradiusLeading : radius + orbitRadius ≤ leadingRadius)
    (hgreenEpsilon :
      (criticalEulerGreenBound source.criticalEulerSpectralSplitting : ℝ) *
        epsilon < 1)
    (horbit : ∀ t : ℝ,
      (periodic.orbitParameter, periodic.physicalOrbitProfile t) ∈
        Metric.closedBall
          (source.parameter,
            source.germ.equilibrium source.restart_ge_two source.parameter)
          orbitRadius)
    (hsmall : ∀ t : ℝ,
      ‖parametricStateFDeriv (spectralLeadingJoint source)
          periodic.orbitParameter (periodic.physicalOrbitProfile t) -
        spectralCriticalJacobianCLM source‖ ≤ epsilon)
    (hleadingAnalytic : ∀ p ∈ Metric.closedBall
        (source.parameter,
          source.germ.equilibrium source.restart_ge_two source.parameter)
        leadingRadius,
      AnalyticAt ℝ (spectralLeadingJoint source) p)
    (hleadingDeriv : ∀ p ∈ Metric.closedBall
        (source.parameter,
          source.germ.equilibrium source.restart_ge_two source.parameter)
        leadingRadius,
      ∀ q ∈ Metric.closedBall
        (source.parameter,
          source.germ.equilibrium source.restart_ge_two source.parameter)
        leadingRadius,
        ‖fderiv ℝ (spectralLeadingJoint source) q -
            fderiv ℝ (spectralLeadingJoint source) p‖ ≤
          leadingC * ‖q - p‖) :
    Nonempty (LogTimeExactCoordinateShadow compat) := by
  let base : ℝ × SourceState r :=
    (source.parameter,
      source.germ.equilibrium source.restart_ge_two source.parameter)
  let leadingSet : Set (ℝ × SourceState r) :=
    Metric.closedBall base leadingRadius
  let G : SourceState r → SourceState r :=
    spectralLeadingAt source periodic.orbitParameter
  let S := source.criticalEulerSpectralSplitting
  let green : ℝ := criticalEulerGreenBound S
  have hgreenEpsilon' : green * epsilon < 1 := by
    simpa only [green, S] using hgreenEpsilon
  rcases compat.uniform_remainder with ⟨remainderC, hremainderC, hrem⟩
  have horbitLeading (t : ℝ) :
      (periodic.orbitParameter, periodic.physicalOrbitProfile t) ∈
        leadingSet := by
    have horbitRadiusLe : orbitRadius ≤ leadingRadius := by linarith
    exact Metric.closedBall_subset_closedBall horbitRadiusLe
      (by simpa only [leadingSet, base] using horbit t)
  have horbitAnalytic (t : ℝ) :
      AnalyticAt ℝ (spectralLeadingJoint source)
        (periodic.orbitParameter, periodic.physicalOrbitProfile t) :=
    hleadingAnalytic _ (horbitLeading t)
  have hGAnalytic (t : ℝ) :
      AnalyticAt ℝ G (periodic.physicalOrbitProfile t) := by
    exact (horbitAnalytic t).comp (analyticAt_const.prod analyticAt_id)
  have hgammaDeriv (t : ℝ) :
      HasDerivAt periodic.physicalOrbitProfile
        (G (periodic.physicalOrbitProfile t)) t := by
    simpa only [G, spectralLeadingAt] using
      periodic.hasDerivAt_literalLeading htime horbitAnalytic t
  obtain ⟨eulerC, heulerC, hEuler⟩ :=
    exists_periodicODE_eulerDefect_bound_of_analyticAt_orbit
      G periodic.physicalOrbitProfile periodic.orbitTimeScale htime.ne'
      hgammaDeriv periodic.physicalOrbitProfile_periodic hGAnalytic
  have hselfLimit : green * (epsilon * radius) < radius := by
    calc
      green * (epsilon * radius) = (green * epsilon) * radius := by ring
      _ < 1 * radius := mul_lt_mul_of_pos_right hgreenEpsilon' hradius
      _ = radius := one_mul _
  obtain ⟨N, hNcompat, hN, hself, hcontract⟩ :=
    exists_tailIndex_ge_criticalJacobian_smallness compat.initialIndex
      green epsilon leadingC (eulerC + remainderC) remainderC radius
      hselfLimit hgreenEpsilon'
  have hsqrtInvLeOne (n : ℕ) : (sqrtShiftWeight N n)⁻¹ ≤ 1 := by
    have hsqrt : 1 ≤ sqrtShiftWeight N n := by
      rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
      apply Real.sqrt_le_sqrt
      exact_mod_cast hN.trans (Nat.le_add_right N n)
    exact (inv_le_one₀ (sqrtShiftWeight_pos N n hN)).2 hsqrt
  have hperturbNorm (n : ℕ) (x : SourceState r) (hx : ‖x‖ ≤ radius) :
      ‖(sqrtShiftWeight N n)⁻¹ • x‖ ≤ radius := by
    rw [norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr (sqrtShiftWeight_pos N n hN).le)]
    calc
      (sqrtShiftWeight N n)⁻¹ * ‖x‖ ≤ 1 * ‖x‖ :=
        mul_le_mul_of_nonneg_right (hsqrtInvLeOne n) (norm_nonneg x)
      _ ≤ radius := by simpa using hx
  have hstateLeading (n : ℕ) (x : SourceState r) (hx : ‖x‖ ≤ radius) :
      (periodic.orbitParameter,
        periodicEulerShadowReference periodic.physicalOrbitProfile 0 N n +
          (sqrtShiftWeight N n)⁻¹ • x) ∈ leadingSet := by
    rw [show leadingSet = Metric.closedBall base leadingRadius by rfl,
      Metric.mem_closedBall]
    calc
      dist
          (periodic.orbitParameter,
            periodicEulerShadowReference periodic.physicalOrbitProfile 0 N n +
              (sqrtShiftWeight N n)⁻¹ • x) base ≤
        dist
          (periodic.orbitParameter,
            periodicEulerShadowReference periodic.physicalOrbitProfile 0 N n +
              (sqrtShiftWeight N n)⁻¹ • x)
          (periodic.orbitParameter,
            periodicEulerShadowReference periodic.physicalOrbitProfile 0 N n) +
        dist
          (periodic.orbitParameter,
            periodicEulerShadowReference periodic.physicalOrbitProfile 0 N n)
          base := dist_triangle _ _ _
      _ ≤ radius + orbitRadius := by
        apply add_le_add
        · rw [Prod.dist_eq]
          simpa only [dist_self, dist_eq_norm, sub_self, norm_zero,
            add_sub_cancel_left, max_eq_right (norm_nonneg _)] using
              hperturbNorm n x hx
        · simpa only [periodicEulerShadowReference, add_zero, base,
            Metric.mem_closedBall] using
              horbit (harmonicMeshTime N n)
      _ ≤ leadingRadius := hradiusLeading
  have hstateChart (n : ℕ) (x : SourceState r) (hx : ‖x‖ ≤ radius) :
      periodicEulerShadowReference periodic.physicalOrbitProfile 0 N n +
          (sqrtShiftWeight N n)⁻¹ • x ∈ compat.neighborhood := by
    simpa only [periodicEulerShadowReference, add_zero] using
      compat.orbit_tube_mem (harmonicMeshTime N n)
        ((sqrtShiftWeight N n)⁻¹ • x)
        ((hperturbNorm n x hx).trans hradiusTube)
  have hlinear (n : ℕ) :
      ‖periodicEulerShadowLinearPerturbation G S.jacobian
        periodic.physicalOrbitProfile 0 N n‖ ≤ epsilon := by
    apply spectral_periodicEulerShadowLinearPerturbation_norm_le
      source periodic.orbitParameter periodic.physicalOrbitProfile 0 N n hN
      hepsilon.le
    · simpa only [periodicEulerShadowReference, add_zero] using
        horbitAnalytic (harmonicMeshTime N n)
    · simpa only [periodicEulerShadowReference, add_zero, G, S,
        CriticalEulerSpectralSplitting.jacobian] using
          hsmall (harmonicMeshTime N n)
  have hquadraticBound (n : ℕ) (x : SourceState r) (hx : ‖x‖ ≤ radius) :
      ‖periodicEulerShadowQuadratic G periodic.physicalOrbitProfile 0 N n x‖ ≤
        leadingC * ‖x‖ ^ 2 := by
    apply spectral_periodicEulerShadowQuadratic_norm_le
      source periodic.orbitParameter periodic.physicalOrbitProfile 0 N n hN
      leadingSet leadingC hleadingC
      (by simpa only [leadingSet, base] using convex_closedBall base leadingRadius)
      (by intro z hz; exact hleadingAnalytic z (by simpa only [leadingSet] using hz))
      (by
        intro u hu v hv
        apply hleadingDeriv u
        · simpa only [leadingSet, base] using hu
        · simpa only [leadingSet, base] using hv) x
    · simpa only [periodicEulerShadowReference, add_zero] using
        horbitLeading (harmonicMeshTime N n)
    · exact hstateLeading n x hx
  have hquadraticLip (n : ℕ) (x y : SourceState r)
      (hx : ‖x‖ ≤ radius) (hy : ‖y‖ ≤ radius) :
      dist
          (periodicEulerShadowQuadratic G periodic.physicalOrbitProfile 0 N n x)
          (periodicEulerShadowQuadratic G periodic.physicalOrbitProfile 0 N n y) ≤
        leadingC * (‖x‖ + ‖y‖) * dist x y := by
    apply spectral_periodicEulerShadowQuadratic_dist_le
      source periodic.orbitParameter periodic.physicalOrbitProfile 0 N n hN
      leadingSet leadingC hleadingC
      (by simpa only [leadingSet, base] using convex_closedBall base leadingRadius)
      (by intro z hz; exact hleadingAnalytic z (by simpa only [leadingSet] using hz))
      (by
        intro u hu v hv
        apply hleadingDeriv u
        · simpa only [leadingSet, base] using hu
        · simpa only [leadingSet, base] using hv) x y
    · simpa only [periodicEulerShadowReference, add_zero] using
        horbitLeading (harmonicMeshTime N n)
    · exact hstateLeading n x hx
    · exact hstateLeading n y hy
  have hremainderBound (n : ℕ) (x : SourceState r) (hx : ‖x‖ ≤ radius) :
      ‖periodicEulerShadowRemainder G compat.chart.remainder
        periodic.physicalOrbitProfile 0 N n x‖ ≤ eulerC + remainderC := by
    apply periodicEulerShadowRemainder_norm_le G compat.chart.remainder
      periodic.physicalOrbitProfile 0 N n x eulerC remainderC
      heulerC hremainderC hEuler
    exact ((hrem (N + n + 1) (by omega)).2.2 _ (hstateChart n x hx)).1
  have hremainderLip (n : ℕ) (x y : SourceState r)
      (hx : ‖x‖ ≤ radius) (hy : ‖y‖ ≤ radius) :
      dist
          (periodicEulerShadowRemainder G compat.chart.remainder
            periodic.physicalOrbitProfile 0 N n x)
          (periodicEulerShadowRemainder G compat.chart.remainder
            periodic.physicalOrbitProfile 0 N n y) ≤
        remainderC * dist x y := by
    apply periodicEulerShadowRemainder_dist_le G compat.chart.remainder
      periodic.physicalOrbitProfile 0 N n x y remainderC hremainderC
    let zx := periodicEulerShadowReference periodic.physicalOrbitProfile 0 N n +
      (sqrtShiftWeight N n)⁻¹ • x
    let zy := periodicEulerShadowReference periodic.physicalOrbitProfile 0 N n +
      (sqrtShiftWeight N n)⁻¹ • y
    have hzx : zx ∈ compat.neighborhood := hstateChart n x hx
    have hzy : zy ∈ compat.neighborhood := hstateChart n y hy
    have hall := hrem (N + n + 1) (by omega)
    have hdiff : ∀ z ∈ compat.neighborhood,
        DifferentiableAt ℝ (compat.chart.remainder (N + n + 1)) z := by
      intro z hz
      exact (hall.2.1.contDiffAt (compat.neighborhood_isOpen.mem_nhds hz)
        ).differentiableAt (by norm_num)
    have hmvt := compat.neighborhood_convex.norm_image_sub_le_of_norm_fderiv_le
      hdiff (fun z hz ↦ (hall.2.2 z hz).2) hzx hzy
    rw [dist_eq_norm]
    calc
      ‖compat.chart.remainder (N + n + 1) zx -
          compat.chart.remainder (N + n + 1) zy‖ =
        ‖compat.chart.remainder (N + n + 1) zy -
          compat.chart.remainder (N + n + 1) zx‖ := norm_sub_rev _ _
      _ ≤ remainderC * ‖zy - zx‖ := hmvt
      _ = remainderC * ((sqrtShiftWeight N n)⁻¹ * dist y x) := by
        simp only [zx, zy, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
          Real.norm_of_nonneg
            (inv_nonneg.mpr (sqrtShiftWeight_pos N n hN).le),
          dist_eq_norm]
      _ = remainderC * ((sqrtShiftWeight N n)⁻¹ * dist x y) := by
        rw [dist_comm y x]
      _ ≤ remainderC * (1 * dist x y) := by
        gcongr
        exact hsqrtInvLeOne n
      _ = remainderC * dist x y := by ring
  let exactMap : ℕ → SourceState r → SourceState r := fun m z ↦
    z + (m : ℝ)⁻¹ • G z + ((m : ℝ) ^ 2)⁻¹ • compat.chart.remainder m z
  obtain ⟨error, herror, herrorBound, hrec⟩ :=
    exists_periodicEulerExactShadow_of_bounds
      (criticalEulerDichotomy S N hN) N hN S.jacobian
      (fun _ ↦ rfl) (criticalEulerThreeHalvesRowBounds S N hN)
      G exactMap compat.chart.remainder (by intro m hm z; rfl)
      periodic.physicalOrbitProfile 0 epsilon leadingC
      (eulerC + remainderC) remainderC radius hepsilon.le hleadingC
      (add_nonneg heulerC hremainderC) hremainderC hradius.le hlinear
      hquadraticBound hquadraticLip hremainderBound hremainderLip hself hcontract
  have hstateMem (n : ℕ) :
      periodicEulerShadowReference periodic.physicalOrbitProfile 0 N n +
        error n ∈ compat.neighborhood := by
    have hs : sqrtShiftWeight N n ≠ 0 := sqrtShiftWeight_ne N hN n
    simpa only [smul_smul, inv_mul_cancel₀ hs, one_smul] using
      hstateChart n (sqrtShiftWeight N n • error n) (herrorBound n)
  have hrescaled (n : ℕ) :
      compat.chart.rescaledReturn (N + n + 1)
          (periodicEulerShadowReference periodic.physicalOrbitProfile 0 N n +
            error n) =
        periodicEulerShadowReference periodic.physicalOrbitProfile 0 N (n + 1) +
          error (n + 1) := by
    rw [compat.chart.rescaledReturn_eq_euler_add_remainder
      ((hrem (N + n + 1) (by omega)).1 _ (hstateMem n))]
    exact hrec n
  refine ⟨{
    radius := radius
    radius_pos := hradius
    initialIndex := N
    initialIndex_ge := hNcompat
    initialIndex_pos := hN
    error := error
    error_tendsto_zero := herror
    normalized_error_bound := herrorBound
    state_mem := hstateMem
    exact_rescaled_step := hrescaled
    weight_covariance := ?_ }⟩
  intro n
  have hcov := compat.exact_covariance_on_neighborhood
    (n := N + n + 1) (by omega) (hstateMem n)
  have hdomain := (hrem (N + n + 1) (by omega)).1 _ (hstateMem n)
  rw [← compat.chart.rescaledReturn_eq_euler_add_remainder hdomain] at hcov
  rw [hrescaled n] at hcov
  simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hcov

set_option maxHeartbeats 1000000 in
/-- Caller-ready composition. Once the concrete chart
constructor supplies compatibility for the regular periodic profile selected
by the periodic orbit, all analytic constants and both geometric radii are chosen here.

The orbit radius is fixed before selecting the profile. The smaller shadow
radius is chosen only after the chart exposes its certified tube radius; this
order avoids a circular radius choice. -/
theorem TwoRestartRegularHopfConfiguration.exists_exactCoordinateShadow_of_compatibleSelector
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    (compatibleSelector : ∀ (orbitRadius epsilon : ℝ),
      0 < orbitRadius → 0 < epsilon →
      ∃ periodic : SpectralNonconstantCenteredPeriodicProfile
          configuration.source,
        periodic.orbitParameter ∈ configuration.regularParameterSet ∧
        0 < periodic.orbitTimeScale ∧
        (∀ t : ℝ,
          (periodic.orbitParameter, periodic.physicalOrbitProfile t) ∈
              Metric.closedBall
                (configuration.source.parameter,
                  configuration.source.germ.equilibrium
                    configuration.source.restart_ge_two
                    configuration.source.parameter) orbitRadius ∧
          ‖parametricStateFDeriv
                (spectralLeadingJoint configuration.source)
                periodic.orbitParameter (periodic.physicalOrbitProfile t) -
              spectralCriticalJacobianCLM configuration.source‖ <
            epsilon) ∧
        Nonempty (TwoRestartLocalRescalingCompatibility periodic)) :
    ∃ periodic : SpectralNonconstantCenteredPeriodicProfile
        configuration.source,
      periodic.orbitParameter ∈ configuration.regularParameterSet ∧
      0 < periodic.orbitTimeScale ∧
      ∃ compat : TwoRestartLocalRescalingCompatibility periodic,
        Nonempty (LogTimeExactCoordinateShadow compat) := by
  let source := configuration.source
  obtain ⟨leadingRadius, leadingC, hleadingRadius, hleadingC,
      hleadingAnalytic, hleadingDeriv⟩ :=
    source.exists_leading_uniformTaylorTube
  let S := source.criticalEulerSpectralSplitting
  let green : ℝ := criticalEulerGreenBound S
  let epsilon : ℝ := (2 * (green + 1))⁻¹
  have hgreen : 0 ≤ green := by
    exact_mod_cast (criticalEulerGreenBound S).property
  have hdenominator : 0 < 2 * (green + 1) := by linarith
  have hepsilon : 0 < epsilon := by
    exact inv_pos.mpr hdenominator
  have hgreenEpsilon : green * epsilon < 1 := by
    rw [show epsilon = 1 / (2 * (green + 1)) by
      simp only [epsilon, one_div]]
    rw [mul_one_div]
    rw [div_lt_iff₀ hdenominator]
    nlinarith
  let orbitRadius := leadingRadius / 2
  have horbitRadius : 0 < orbitRadius := by
    dsimp only [orbitRadius]
    positivity
  obtain ⟨periodic, hregular, htime, horbitAndSmall, ⟨compat⟩⟩ :=
    compatibleSelector orbitRadius epsilon horbitRadius hepsilon
  let radius := min orbitRadius compat.orbitTubeRadius
  have hradius : 0 < radius := by
    exact lt_min horbitRadius compat.orbitTubeRadius_pos
  have hradiusTube : radius ≤ compat.orbitTubeRadius := min_le_right _ _
  have hradiusLeading : radius + orbitRadius ≤ leadingRadius := by
    have hradiusOrbit : radius ≤ orbitRadius := min_le_left _ _
    dsimp only [orbitRadius] at hradiusOrbit ⊢
    linarith
  have horbit (t : ℝ) :
      (periodic.orbitParameter, periodic.physicalOrbitProfile t) ∈
        Metric.closedBall
          (source.parameter,
            source.germ.equilibrium source.restart_ge_two source.parameter)
          orbitRadius := (horbitAndSmall t).1
  have hsmall (t : ℝ) :
      ‖parametricStateFDeriv (spectralLeadingJoint source)
          periodic.orbitParameter (periodic.physicalOrbitProfile t) -
        spectralCriticalJacobianCLM source‖ ≤ epsilon :=
    (horbitAndSmall t).2.le
  have hshadow :
      Nonempty (LogTimeExactCoordinateShadow compat) := by
    apply exists_logTimeExactCoordinateShadow periodic htime compat
      leadingRadius orbitRadius radius epsilon leadingC hradius hradiusTube
      hepsilon hleadingC hradiusLeading
    · simpa only [green, S, source] using hgreenEpsilon
    · simpa only [source] using horbit
    · simpa only [source] using hsmall
    · simpa only [source] using hleadingAnalytic
    · simpa only [source] using hleadingDeriv
  exact ⟨periodic, hregular, htime, compat, hshadow⟩

end

end ProofProject
