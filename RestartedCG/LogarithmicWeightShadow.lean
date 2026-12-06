module

public import RestartedCG.LogarithmicWeightShadowStatement
public import RestartedCG.LogarithmicPhase
public import RestartedCG.GeneralPeriodicShadowing
public import RestartedCG.PhysicalShadowCompatibility
public import ProofProject.TwoRestartRealizedCurrentRemainderExtension
public import ProofProject.SpectralRegularPeriodicLeadingDynamics

@[expose] public section


namespace RestartedCG

open Filter ProofProject ForsytheCG
open scoped Topology BigOperators

local notation "State" => (fun s : ℕ ↦ (Fin (s + 3) → ℝ))

private theorem chart_consistent {s : ℕ} {source : SpectralElevatableHopfConfiguration s}
    {p : SpectralNonconstantCenteredPeriodicProfile source}
    (compat : TwoRestartLocalRescalingCompatibility p)
    (U : Set (State s)) (hU : IsOpen U) (hsub : U ⊆ compat.neighborhood)
    (hG : ContDiffOn ℝ 3 (fun z ↦ spectralLeadingJoint source (p.orbitParameter, z)) U) :
    periodicEulerConsistency U (fun z ↦ spectralLeadingJoint source (p.orbitParameter, z))
      compat.chart.rescaledReturn := by
  let G : State s → State s := fun z ↦ spectralLeadingJoint source (p.orbitParameter, z)
  obtain ⟨C, hC, hrem⟩ := compat.uniform_remainder
  refine ⟨C, hC, compat.initialIndex, compat.initialIndex_pos, ?_⟩
  intro n hn
  let R := compat.chart.remainder n
  let h : ℝ := (n : ℝ)⁻¹
  let j : ℝ := ((n : ℝ) ^ 2)⁻¹
  have hR : ContDiffOn ℝ 1 R U := (hrem n hn).2.1.mono hsub
  have hG₁ : ContDiffOn ℝ 1 G U := hG.of_le (by norm_num)
  have hform : Set.EqOn (fun z ↦ z + h • G z + j • R z) (compat.chart.rescaledReturn n) U := by
    intro z hz
    exact (compat.chart.rescaledReturn_eq_euler_add_remainder ((hrem n hn).1 z (hsub hz))).symm
  have hj : 0 ≤ j := inv_nonneg.mpr (sq_nonneg _)
  refine ⟨((contDiffOn_id.add (hG₁.const_smul h)).add (hR.const_smul j)).congr (fun z hz ↦ (hform hz).symm), ?_⟩
  intro z hz
  have hGj := (hG₁.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num) |>.hasFDerivAt
  have hRj := (hR.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num) |>.hasFDerivAt
  have hD := ((hasFDerivAt_id z).add (hGj.const_smul h)).add (hRj.const_smul j)
  have hev : ∀ᶠ x in 𝓝 z, compat.chart.rescaledReturn n x = x + h • G x + j • R x :=
    Filter.mem_of_superset (hU.mem_nhds hz) (fun x hx ↦ (hform hx).symm)
  have hF := (hD.congr_of_eventuallyEq hev).fderiv
  have hvalue : ‖j • R z‖ ≤ C / (n : ℝ) ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hj, div_eq_mul_inv, mul_comm C]
    exact mul_le_mul_of_nonneg_left ((hrem n hn).2.2 z (hsub hz)).1 hj
  have hderiv : ‖j • fderiv ℝ R z‖ ≤ C / (n : ℝ) ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hj, div_eq_mul_inv, mul_comm C]
    exact mul_le_mul_of_nonneg_left ((hrem n hn).2.2 z (hsub hz)).2 hj
  have hvEq : compat.chart.rescaledReturn n z - (z + h • G z) = j • R z := by
    rw [← hform hz, add_sub_cancel_left]
  refine ⟨?_, ?_⟩
  · rw [hvEq]
    exact hvalue
  · rw [hF]
    change ‖(ContinuousLinearMap.id ℝ (State s) + h • fderiv ℝ G z + j • fderiv ℝ R z) -
      (ContinuousLinearMap.id ℝ (State s) + h • fderiv ℝ G z)‖ ≤ _
    rw [add_sub_cancel_left]
    exact hderiv

private theorem exact_log_orbit {s : ℕ} {source : SpectralElevatableHopfConfiguration s}
    (p : SpectralNonconstantCenteredPeriodicProfile source)
    (hT : 0 < p.orbitTimeScale) (compat : TwoRestartLocalRescalingCompatibility p)
    (U : Set (State s)) (hU : IsOpen U) (hsub : U ⊆ compat.neighborhood)
    (hG : ∀ z ∈ U, AnalyticAt ℝ (spectralLeadingJoint source) (p.orbitParameter, z))
    (hγ : ∀ t, p.physicalOrbitProfile t ∈ U) :
    ∃ orbit : LogarithmicWeightOrbit p, orbit.chart = compat.chart := by
  let G : State s → State s := fun z ↦ spectralLeadingJoint source (p.orbitParameter, z)
  have hG₃ : ContDiffOn ℝ 3 G U := fun z hz ↦
    (((hG z hz).comp (analyticAt_const.prod analyticAt_id)).contDiffAt).contDiffWithinAt
  have hode (t : ℝ) : p.physicalOrbitProfile t ∈ U ∧
      HasDerivAt p.physicalOrbitProfile (G (p.physicalOrbitProfile t)) t :=
    ⟨hγ t, p.hasDerivAt_literalLeading hT (fun t ↦ hG _ (hγ t)) t⟩
  obtain ⟨N₀, _, hshadow⟩ := uniformPeriodicShadowing (State s) U G p.physicalOrbitProfile
    p.orbitTimeScale compat.chart.rescaledReturn hU hG₃ hT p.physicalOrbitProfile_periodic
    hode (chart_consistent compat U hU hsub hG₃)
  let N := max N₀ compat.initialIndex
  have hN : compat.initialIndex ≤ N := le_max_right _ _
  have hN₁ : 1 ≤ N := compat.initialIndex_pos.trans hN
  obtain ⟨η, C, hη, hC, hh⟩ := hshadow N (le_max_left _ _)
  obtain ⟨z, hz⟩ := hh 0
  let state (k : ℕ) := z (N + k)
  let τ (k : ℕ) := Real.log (((N + k : ℕ) : ℝ) / N)
  let weight (k : ℕ) := compat.chart.reconstruct (N + k) (state k)
  have hindex (k : ℕ) : N ≤ N + k := Nat.le_add_right _ _
  have hreg (k : ℕ) : compat.initialIndex ≤ N + k := hN.trans (hindex k)
  have hmem (k : ℕ) : state k ∈ compat.neighborhood := hsub (hz _ (hindex k)).1
  have hstep (k : ℕ) : state (k + 1) = compat.chart.rescaledReturn (N + k) (state k) := by
    simpa only [state, ← Nat.add_assoc] using (hz _ (hindex k)).2.1
  have hshift : Tendsto (fun k : ℕ ↦ N + k) atTop atTop := by
    simpa only [Nat.add_comm N] using tendsto_add_atTop_nat N
  have hnat : Tendsto (fun k : ℕ ↦ ((N + k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hshift
  have htail : Tendsto (fun k : ℕ ↦ state k - p.physicalOrbitProfile (τ k)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun k ↦ norm_nonneg _))
      (Eventually.of_forall (fun k ↦ by simpa only [state, τ, add_zero] using (hz _ (hindex k)).2.2))
    simpa only [Function.comp_def, mul_zero] using ((tendsto_rpow_neg_atTop hη).comp hnat).const_mul C
  have hweight_step (k : ℕ) : weight (k + 1) =
      generalSquaredWeightMap s (source.spectrumAt p.orbitParameter)
        (generalSquaredWeightMap s (source.spectrumAt p.orbitParameter) (weight k)) := by
    obtain ⟨bound, hbound, hregchart⟩ := compat.uniform_remainder
    have hh := compat.chart.return_reconstruct_coordinates _ _ ((hregchart _ (hreg k)).1 _ (hmem k))
    simpa only [weight, ← Nat.add_assoc, hstep,
      TwoRestartLocalCoordinateReconstruction.rescaledReturn,
      spectralExactSquaredWeightReturn] using hh
  have hvis := compat.regular_weight_tube
  let i : Fin (s + 2) := 0
  let a (z : State s) := scalarHopfStateA z
  let ν (z : State s) := scalarHopfPhaseWeightP source.Q source.germ.coreRoot p.orbitParameter (a z) i
  obtain ⟨B, hB, hBbound⟩ := hvis.reconstructed_visible_weight_error
  have hdefect : Tendsto (fun k ↦ weight k (spectralCoreSpectrumIndex i) - ν (state k)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun k ↦ norm_nonneg _))
      (Eventually.of_forall (fun k ↦ by
        simpa only [weight, ν, a, i, Real.norm_eq_abs] using hBbound _ (hreg k) _ (hmem k)))
    simpa only [Function.comp_def, mul_zero] using (tendsto_inv_atTop_zero.comp hnat).const_mul B
  have hpEq (t : ℝ) : ν (p.physicalOrbitProfile t) = p.phasePPhysicalWeightProfile i t := rfl
  have hAerr : Tendsto (fun k ↦ a (state k) - a (p.physicalOrbitProfile (τ k))) atTop (𝓝 0) := by
    simpa only [a, scalarHopfStateA, Pi.sub_apply, Pi.zero_apply] using
      tendsto_pi_nhds.mp htail (0 : Fin (s + 3))
  have hphase : Tendsto (fun k ↦ ν (state k) - p.phasePPhysicalWeightProfile i (τ k)) atTop (𝓝 0) := by
    have hpδ (k : ℕ) : ν (state k) - p.phasePPhysicalWeightProfile i (τ k) =
        -( (a (state k) - a (p.physicalOrbitProfile (τ k))) *
          (source.Q p.orbitParameter).eval (source.germ.coreRoot p.orbitParameter i) /
          (scalarHopfDelta source.germ.coreRoot p.orbitParameter).derivative.eval
            (source.germ.coreRoot p.orbitParameter i)) := by
      rw [← hpEq]
      unfold ν scalarHopfPhaseWeightP
      ring
    simp_rw [hpδ]
    simpa only [zero_mul, zero_div, neg_zero] using
      ((hAerr.mul_const _).div_const _).neg
  have hvisible : Tendsto (fun k ↦ weight k (spectralCoreSpectrumIndex i) -
      p.phasePPhysicalWeightProfile i (τ k)) atTop (𝓝 0) := by
    simpa only [sub_add_sub_cancel, zero_add] using hdefect.add hphase
  refine ⟨{
    chart := compat.chart
    start := N
    start_pos := hN₁
    state := state
    exact_return := hstep
    log_shadow := htail
    weight := weight
    weight_eq := fun _ ↦ rfl
    weight_pos := fun k ↦ hvis.reconstructed_weight_pos _ (hreg k) _ (hmem k)
    weight_sum := fun k ↦ hvis.reconstructed_weight_sum _ (hreg k) _ (hmem k)
    even_monic_zero_ne := fun k ↦ hvis.reconstructed_monic_zero_ne _ (hreg k) _ (hmem k)
    even_factor_ne := fun k ↦ hvis.reconstructed_factor_ne _ (hreg k) _ (hmem k)
    odd_monic_zero_ne := fun k ↦ hvis.returned_monic_zero_ne _ (hreg k) _ (hmem k)
    odd_factor_ne := fun k ↦ hvis.returned_factor_ne _ (hreg k) _ (hmem k)
    weight_return := hweight_step
    visible_limits := ?_ }, rfl⟩
  exact logarithmicPhaseAccumulation N _ _ _ hN₁ hT (p.phasePPhysicalWeightProfile_continuous i)
    (p.phasePPhysicalWeightProfile_periodic i) hvisible

private theorem signed_realization {s : ℕ} {source : SpectralElevatableHopfConfiguration s}
    {p : SpectralNonconstantCenteredPeriodicProfile source}
    (hT : 0 < p.orbitTimeScale) (orbit : LogarithmicWeightOrbit p) :
    SignedCGShadowRealization orbit := by
  let nodes := source.spectrumAt p.orbitParameter
  let L : ℤ := ⌈displacedFiniteSpectrumPositiveShift nodes⌉
  let shiftedNodes := fun i ↦ nodes i + (L : ℝ)
  have hnodes : Function.Injective nodes := source.spectrumAt_injective p.orbit_parameter_mem
  have hshiftedNodes (i : Fin (s + 4)) : 0 < shiftedNodes i := by
    have hceil : displacedFiniteSpectrumPositiveShift nodes ≤ (L : ℝ) := Int.le_ceil _
    exact (add_displacedFiniteSpectrumPositiveShift_pos nodes i).trans_le
      (add_le_add_right hceil (nodes i))
  let centered := generalSquaredWeightMap s nodes
  let shifted := generalSquaredWeightMap s shiftedNodes
  let w := orbit.weight
  have hs : 0 < s := by have h := source.restart_ge_four; omega
  have hodd (k : ℕ) (i : Fin (s + 4)) : 0 < centered (w k) i :=
    generalSquaredWeightMap_pos (orbit.weight_pos k) (orbit.even_factor_ne k) i
  have hstep₀ (k : ℕ) : shifted (w k) = centered (w k) :=
    generalSquaredWeightMap_add_shift hs hnodes (orbit.weight_pos k) hshiftedNodes
      (orbit.even_monic_zero_ne k) (orbit.even_factor_ne k)
  have hstep₁ (k : ℕ) : shifted (centered (w k)) = centered (centered (w k)) :=
    generalSquaredWeightMap_add_shift hs hnodes (hodd k) hshiftedNodes
      (orbit.odd_monic_zero_ne k) (orbit.odd_factor_ne k)
  let i : Fin (s + 2) := 0
  obtain ⟨a, ha, haLim⟩ := orbit.visible_limits 0
  obtain ⟨b, hb, hbLim⟩ := orbit.visible_limits (p.orbitTimeScale / 2)
  have hncon : ¬ ∃ W : Fin (s + 4) → ℝ, Tendsto w atTop (𝓝 W) :=
    not_exists_tendsto_pi_of_two_coordinate_subsequence_limits ha hb haLim hbLim
      (p.phasePPhysicalWeightProfile_distinct hT i)
  let data : PositiveCanonicalSquaredWeightReturnOrbit s := {
    lam := shiftedNodes
    evenWeight := w
    spectrum_pos := hshiftedNodes
    spectrum_injective := fun _ _ h ↦ hnodes (add_right_cancel h)
    even_weight_pos := orbit.weight_pos
    even_weight_sum := orbit.weight_sum
    even_monic_zero_ne := fun k ↦ canonicalMonicPolynomial_shift_eval_zero_ne hs hnodes
      (orbit.weight_pos k) hshiftedNodes
    even_factor_ne := fun k i ↦ canonicalResidualPolynomial_eval_add_shift_ne_zero hs hnodes
      (orbit.weight_pos k) hshiftedNodes (orbit.even_monic_zero_ne k) (orbit.even_factor_ne k) i
    odd_monic_zero_ne := by
      intro k
      change (canonicalMonicPolynomial s shiftedNodes (shifted (w k))).eval 0 ≠ 0
      rw [hstep₀]
      exact canonicalMonicPolynomial_shift_eval_zero_ne hs hnodes (hodd k) hshiftedNodes
    odd_factor_ne := by
      intro k i
      change (canonicalResidualPolynomial s shiftedNodes (shifted (w k))).eval (shiftedNodes i) ≠ 0
      rw [hstep₀]
      exact canonicalResidualPolynomial_eval_add_shift_ne_zero hs hnodes (hodd k) hshiftedNodes
        (orbit.odd_monic_zero_ne k) (orbit.odd_factor_ne k) i
    return_step := by
      intro k
      change w (k + 1) = shifted (shifted (w k))
      rw [hstep₀, hstep₁]
      exact orbit.weight_return k
    even_weight_nonconvergent := hncon }
  let W := interleaveSequences w (fun k ↦ centered (w k))
  let full := data.toOrbit.toCounterexampleData
  have hW : full.weight = W := by
    funext n
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · change interleaveSequences w (fun k ↦ shifted (w k)) (2 * k) = W (2 * k)
      simp only [W, interleaveSequences_even]
    · change interleaveSequences w (fun k ↦ shifted (w k)) (2 * k + 1) = W (2 * k + 1)
      simp only [W, interleaveSequences_odd, hstep₀]
  have hW₀ : full.weight 0 = w 0 := by
    rw [hW]
    exact interleaveSequences_even w (fun k ↦ centered (w k)) 0
  let b : RealVector (s + 4) := fun i ↦ Real.sqrt (w 0 i)
  let r := polynomialResidualOrbit shiftedNodes (full.weight 0) full.polynomial
  have hr := polynomialResidualOrbit_normalizedSquaredWeight shiftedNodes full.weight full.polynomial
    full.weight_nonneg full.weight_sum full.energy_pos full.weight_step
  have hactive (k : ℕ) (i : Fin (s + 4)) : r k i ≠ 0 := by
    intro hri
    have h := congrFun (hr k).2 i
    change r k i ^ 2 / (∑ j, r k j ^ 2) = full.weight k i at h
    simp only [hri, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_div] at h
    exact (data.toOrbit.weight_pos k i).ne' h.symm
  have hGal (k : ℕ) (j : Fin s) :
      ∑ i, r (k + 1) i * r k i * shiftedNodes i ^ (j : ℕ) = 0 := by
    let D : ℝ := ∑ i, r k i ^ 2
    have hD : 0 < D := (hr k).1
    have hsq (i : Fin (s + 4)) : r k i ^ 2 = full.weight k i * D :=
      (div_eq_iff hD.ne').mp (congrFun (hr k).2 i)
    calc
      _ = D * ∑ i, full.weight k i * (full.polynomial k).eval (shiftedNodes i) * shiftedNodes i ^ (j : ℕ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [show r (k + 1) i = (full.polynomial k).eval (shiftedNodes i) * r k i from rfl]
        rw [mul_assoc _ (r k i) (r k i), ← sq, hsq]
        ring
      _ = 0 := by
        change D * (∑ i, full.weight k i * (full.polynomial k).eval (full.lam i) * full.lam i ^ (j : ℕ)) = 0
        rw [full.galerkin k j, mul_zero]
  obtain ⟨x, hx, hc, hnever⟩ := exists_neverTerminating_restartedCGTrajectory_diagonal_of_polynomial_sequence
    hshiftedNodes b r full.polynomial full.polynomial_zero full.polynomial_degree
    (fun _ _ ↦ rfl) hGal (fun k ↦ ⟨0, hactive k 0⟩)
  let A := Matrix.diagonal shiftedNodes
  have hr₀ : r 0 = b := by
    funext i
    simp only [r, polynomialResidualOrbit_zero, hW₀, b]
  have hx₀ : x 0 = 0 := by
    funext i
    have hi := congrFun (hx 0) i
    rw [hr₀] at hi
    change b i - A.mulVec (x 0) i = b i at hi
    simp only [A, Matrix.mulVec_diagonal] at hi
    exact (mul_eq_zero.mp (sub_eq_self.mp hi)).resolve_left (hshiftedNodes i).ne'
  have hbnorm : euclideanNorm b = 1 := by
    have hsum : ∑ i, b i ^ 2 = 1 := by
      calc
        _ = ∑ i, orbit.weight 0 i := by
          apply Finset.sum_congr rfl
          exact fun i _ ↦ Real.sq_sqrt (orbit.weight_pos 0 i).le
        _ = 1 := orbit.weight_sum 0
    simp only [euclideanNorm, dotProduct, ← pow_two, hsum, Real.sqrt_one]
  have hExact (k : ℕ) :
      spectralWeight (normalizedResidual A b (x k)) = W k := by
    rw [normalizedResidual, hx, spectralWeight_normalized_eq_normalizedSquaredWeight _ (hr k).1, (hr k).2, hW]
  have hnonconv : ¬ ∃ y : RealVector (s + 4),
      ConvergesInEuclideanNorm (fun k ↦ normalizedResidual A b (x (2 * k))) y := by
    rintro ⟨y, hy⟩
    apply hncon
    refine ⟨spectralWeight y, ?_⟩
    simpa only [hExact, W, interleaveSequences_even] using spectralWeight_tendsto_of_convergesInEuclideanNorm hy
  refine ⟨L, x, data.spectrum_injective, hshiftedNodes, posDef_diagonal_of_pos hshiftedNodes,
    hx₀, hbnorm, hx₀ ▸ hc, hnever, ?_, ?_, hExact, hnonconv⟩
  · intro k
    rw [hx]
    have hpol : full.polynomial = fun n ↦ canonicalResidualPolynomial s shiftedNodes (W n) := by
      funext n
      change canonicalResidualPolynomial s shiftedNodes (full.weight n) = _
      rw [hW]
    change polynomialResidualOrbit shiftedNodes (full.weight 0) full.polynomial k = _
    rw [hW₀, hpol]
  · intro k i
    rw [hx]
    exact hactive k i

theorem exactSignedCGShadow : exactSignedCGShadowStatement := by
  intro s configuration
  let source := configuration.regular.source
  let center := (source.parameter, source.germ.equilibrium source.restart_ge_two source.parameter)
  obtain ⟨ρ, C, hρ, hC, hAnalytic, hLip⟩ := source.exists_leading_uniformTaylorTube
  obtain ⟨parameterTube, hparameterTube, stateTube, hstateTube, hcompat⟩ :=
    configuration.exists_literalShadowCompatibility configuration.concreteCurrentRemainderExtension
  have hsmall : 0 < ρ / 2 := by linarith
  obtain ⟨periodic, hregular, hq, hT, horbit⟩ :=
    configuration.regular.exists_periodicProfile_with_smallDerivative_in_tubes
      hparameterTube hstateTube hsmall hC zero_lt_one (by
        intro x hx y hy
        exact hLip _ (Metric.closedBall_subset_closedBall (by linarith) hx)
          _ (Metric.closedBall_subset_closedBall (by linarith) hy))
  obtain ⟨hqDomain, hAmplitude, compat, hChart⟩ := hcompat periodic hq (fun t ↦ (horbit t).1)
  let J : State s → ℝ × State s := fun z ↦ (periodic.orbitParameter, z)
  let U := compat.neighborhood ∩ J ⁻¹' Metric.ball center ρ
  have hJ : Continuous J := continuous_const.prodMk continuous_id
  have hU : IsOpen U := compat.neighborhood_isOpen.inter (Metric.isOpen_ball.preimage hJ)
  have hsub : U ⊆ compat.neighborhood := Set.inter_subset_left
  have hG (z : State s) (hz : z ∈ U) : AnalyticAt ℝ (spectralLeadingJoint source) (J z) :=
    hAnalytic _ (Metric.ball_subset_closedBall hz.2)
  have hγ (t : ℝ) : periodic.physicalOrbitProfile t ∈ U := by
    refine ⟨?_, Metric.closedBall_subset_ball (by linarith) (horbit t).2.1⟩
    simpa only [add_zero] using compat.orbit_tube_mem t 0 (by simpa using compat.orbitTubeRadius_pos.le)
  obtain ⟨orbit, horbitChart⟩ := exact_log_orbit periodic hT compat U hU hsub hG hγ
  refine ⟨periodic, orbit, hregular, hT, signed_realization hT orbit, ?_⟩
  dsimp only
  intro k
  rw [orbit.exact_return k, horbitChart, hChart, twoRestartCurrentLocalReconstruction_rescaledReturn]
  unfold realizedPhysicalReturn
  dsimp only
  rw [twoRestartPhysicalExternalToLog_logExternalToPhysical configuration.regular.source hAmplitude]

theorem logarithmicWeightShadow : logarithmicWeightShadowStatement := by
  intro s configuration
  obtain ⟨p, orbit, hp, hT, hcg, hreturn⟩ := exactSignedCGShadow s configuration
  refine ⟨p, hp, hT, ?_, orbit, hreturn⟩
  rcases hcg with ⟨L, x, _, _, hPD, _, _, hx, hnever, _, _, _, hnonconv⟩
  exact ⟨_, _, 0, x, Matrix.isDiag_diagonal _, hPD, hx, hnever, hnonconv⟩

end RestartedCG

#print axioms RestartedCG.logarithmicWeightShadow
#print axioms RestartedCG.exactSignedCGShadow
