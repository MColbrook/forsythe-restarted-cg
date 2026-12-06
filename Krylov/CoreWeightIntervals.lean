module

public import Krylov.CoreWeightIntervalRange
public import RestartedCG.DiagonalCounterexamplesByShadowing
import all RestartedCG.LogarithmicWeightShadow
import all ProofProject.TwoRestartCurrentVisibleWeightDefect

@[expose] public section

namespace KrylovAnalysis.CoreWeightIntervals

open Filter Set ProofProject RestartedCG
open scoped Topology

local notation "State" => (fun s : ℕ ↦ Fin (s + 3) → ℝ)

/-- Analyticity of the intermediate weights at zero scale, using the Gram
determinant and positive restart energy from the fixed two-cycle. -/
private theorem oddWeightsAnalytic {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    AnalyticAt ℝ (fun x : (ℝ × State r) × ℝ ↦ generalSquaredWeightMap r
      (configuration.source.spectrumAt x.1.1) (twoRestartCurrentRealScaledInputWeight configuration x))
      ((configuration.source.parameter,configuration.source.germ.equilibrium
        configuration.source.restart_ge_two configuration.source.parameter),0) := by
  let source := configuration.source
  let wP := twoRestartEmbeddedPhasePWeight source
  let p : ((ℝ × State r) × ℝ) :=
    ((source.parameter,
      source.germ.equilibrium source.restart_ge_two source.parameter), 0)
  let lam : ((ℝ × State r) × ℝ) → (Fin (r+4) → ℝ) :=
    fun x ↦ source.spectrumAt x.1.1
  let win : ((ℝ × State r) × ℝ) → (Fin (r+4) → ℝ) :=
    twoRestartCurrentRealScaledInputWeight configuration
  let wmid : ((ℝ × State r) × ℝ) → (Fin (r+4) → ℝ) :=
    fun x ↦ generalSquaredWeightMap r (lam x) (win x)
  have hq : AnalyticAt ℝ (fun x : ((ℝ × State r) × ℝ) ↦ x.1.1) p :=
    analyticAt_fst.comp analyticAt_fst
  have hlam (i : Fin (r + 4)) : AnalyticAt ℝ
      (fun x : ((ℝ × State r) × ℝ) ↦ lam x i) p := by
    change AnalyticAt ℝ
      ((fun q ↦ source.spectrumAt q i) ∘
        fun x : ((ℝ × State r) × ℝ) ↦ x.1.1) p
    exact (source.spectrumAt_coord_analyticAt i).comp
      (f := fun x : ((ℝ × State r) × ℝ) ↦ x.1.1) hq
  have hwin : AnalyticAt ℝ win p := by
    simpa only [win, p, source] using
      twoRestartCurrentRealScaledInputWeight_analyticAt_base configuration
  have hwinCoord (i : Fin (r + 4)) : AnalyticAt ℝ
      (fun x : ((ℝ × State r) × ℝ) ↦ win x i) p := by
    let proj : (Fin (r+4) → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ win) p
    exact (proj.analyticAt _).comp hwin
  have hwinBase : win p = wP := by
    simpa only [win, p, wP, source] using
      twoRestartCurrentRealScaledInputWeight_base configuration
  have hlamBase : lam p = source.spectrum := by
    simp only [lam, p, source.spectrumAt_parameter]
  have hdetP : (finiteMomentGram r (lam p) (win p)).det ≠ 0 := by
    rw [hwinBase, hlamBase]
    exact twoRestartEmbeddedPhaseP_momentGram_det_ne_zero source
  have hzeroP :
      (canonicalMonicPolynomial r (lam p) (win p)).eval 0 ≠ 0 := by
    rw [hwinBase, hlamBase,
      twoRestartCanonicalMonicPolynomial_embeddedPhaseP]
    exact configuration.P_eval_zero_ne
  have henergyP : canonicalResidualEnergy r (lam p) (win p) ≠ 0 := by
    rw [hwinBase, hlamBase]
    exact twoRestartEmbeddedPhaseP_residualEnergy_ne_zero source
      configuration.P_eval_zero_ne
  have hmid : AnalyticAt ℝ wmid p := by
    exact analyticAt_generalSquaredWeightMap_comp r lam win hlam hwinCoord
      hdetP hzeroP henergyP
  exact hmid

/-- The zero-scale face of the reconstruction gives the whole vector of core weights.
The determinant and local chart argument are from the authors’ proof of
`twoRestartCurrentVisibleWeightDefect_face_eventually`. -/
private theorem coreFace {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    ∀ᶠ qz in 𝓝 (configuration.source.parameter,
      configuration.source.germ.equilibrium configuration.source.restart_ge_two configuration.source.parameter),
      ∀ i : Fin (r+2), twoRestartCurrentRealScaledInputWeight configuration (qz,0)
        (spectralCoreSpectrumIndex i) = scalarHopfPhaseWeightP configuration.source.Q
          configuration.source.germ.coreRoot qz.1 (scalarHopfStateA qz.2) i := by
  let source := configuration.source
  let z₀ := source.germ.equilibrium source.restart_ge_two source.parameter
  let p : (ℝ × State r) := (source.parameter, z₀)
  let phaseQ : (ℝ × State r) → Fin (r + 2) → ℝ :=
    fun qz ↦ scalarHopfPhaseWeightQ source.P source.germ.coreRoot qz.1
      (scalarHopfStateA qz.2)
  have hq : AnalyticAt ℝ
      (fun qz : (ℝ × State r) ↦ qz.1) p := analyticAt_fst
  have hlam (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qz : (ℝ × State r) ↦
        source.germ.coreRoot qz.1 i) p := by
    change AnalyticAt ℝ
      ((fun q ↦ source.germ.coreRoot q i) ∘
        fun qz : (ℝ × State r) ↦ qz.1) p
    exact (source.coreRoot_analyticAt i).comp
      (f := fun qz : (ℝ × State r) ↦ qz.1) hq
  have hphaseQ : AnalyticAt ℝ phaseQ p := by
    simpa only [phaseQ, p, z₀] using
      twoRestartPhaseQWeight_passive_analyticAt_base source
  have hphaseQCoord (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qz : (ℝ × State r) ↦ phaseQ qz i) p := by
    let proj : (Fin (r + 2) → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ phaseQ) p
    exact (proj.analyticAt _).comp hphaseQ
  have hdet : AnalyticAt ℝ
      (fun qz : (ℝ × State r) ↦
        (finiteMomentGram r (source.germ.coreRoot qz.1)
          (phaseQ qz)).det) p :=
    analyticAt_finiteMomentGram_comp_det r
      (fun qz : (ℝ × State r) ↦ source.germ.coreRoot qz.1)
      phaseQ hlam hphaseQCoord
  have eDet : ∀ᶠ qz in nhds p,
      (finiteMomentGram r (source.germ.coreRoot qz.1)
        (phaseQ qz)).det ≠ 0 := by
    apply hdet.continuousAt.eventually_ne
    simpa only [p, z₀, phaseQ, ScalarHopfLeadingGerm.equilibrium,
      scalarHopfStateA_stateJoin] using
      twoRestartPhasePartner_base_det_ne_zero source
  have hcoefficient :=
    twoRestartPhaseCoefficientBase_passive_analyticAt_base source
  have hpair : AnalyticAt ℝ
      (fun qz : (ℝ × State r) ↦
        (qz.1, twoRestartPhaseCoefficientBase source qz.1
          (scalarHopfStateA qz.2))) p := by
    exact hq.prod (by simpa only [p, z₀] using hcoefficient)
  have eSource : ∀ᶠ qz in nhds p,
      (qz.1, twoRestartPhaseCoefficientBase source qz.1
          (scalarHopfStateA qz.2)) ∈
        (twoRestartPhaseCoordinateJointHomeomorph source
          configuration.phase_coprime).source := by
    exact hpair.continuousAt.eventually
      ((twoRestartPhaseCoordinateJointHomeomorph source
        configuration.phase_coprime).open_source.mem_nhds (by
          simpa only [p, z₀, ScalarHopfLeadingGerm.equilibrium,
            scalarHopfStateA_stateJoin] using
            twoRestartPhaseCoordinateJointBase_mem_source source
              configuration.phase_coprime))
  have eDomain : ∀ᶠ qz in nhds p, qz.1 ∈ source.parameterDomain :=
    hq.continuousAt.eventually source.parameterDomain_mem_nhds
  change ∀ᶠ qz in nhds p, _
  filter_upwards [eDomain, eDet, eSource] with qz hdomain hdet' hsource
  intro i
  unfold twoRestartCurrentRealScaledInputWeight
  rw [twoRestartCurrentRealPhysicalScaleState_zero,
    twoRestartCurrentIntrinsicChartToWeight_fixedSheet source configuration.phase_coprime hdomain
      (by simpa only [phaseQ] using hdet') hsource]
  exact appendZeroWeight_left _ i

/-- The reconstructed weights and the continuous core-weight profiles agree in the
limit at every phase. This argument applies to every index of the same CG orbit. -/
private theorem weightsOnOrbit {s : ℕ} (cfg : TwoRestartRegularHopfConfiguration s)
    (p : SpectralNonconstantCenteredPeriodicProfile cfg.source)
    (orbit : LogarithmicWeightOrbit p) (hT : 0 < p.orbitTimeScale)
    (ha : ∀ t, ContinuousAt (twoRestartCurrentRealScaledInputWeight cfg)
       ((p.orbitParameter, p.physicalOrbitProfile t),0))
    (hface : ∀ t i, twoRestartCurrentRealScaledInputWeight cfg
       ((p.orbitParameter,p.physicalOrbitProfile t),0) (spectralCoreSpectrumIndex i) =
       p.phasePPhysicalWeightProfile i t)
    (hchart : ∀ k, orbit.weight k = twoRestartCurrentRealScaledInputWeight cfg
       ((p.orbitParameter,orbit.state k), ((orbit.start + k : ℕ) : ℝ)⁻¹)) :
    ∀ i : Fin (s+2), limitSet (fun k ↦ orbit.weight k (spectralCoreSpectrumIndex i)) =
      range (p.phasePPhysicalWeightProfile i) := by
  intro i
  apply sampledRange orbit.start_pos hT p.physicalOrbitProfile_continuous p.physicalOrbitProfile_periodic
  intro j t hj hc
  have hs : Tendsto (fun k ↦ orbit.state (j k)) atTop (𝓝 (p.physicalOrbitProfile t)) := by
    have h := (orbit.log_shadow.comp hj.tendsto_atTop).add hc
    simpa only [logClock, Function.comp_apply, sub_add_cancel, zero_add] using h
  have hh : Tendsto (fun k ↦ ((orbit.start + j k : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
      ((by simpa only [Nat.add_comm orbit.start] using tendsto_add_atTop_nat orbit.start :
        Tendsto (fun m : ℕ ↦ orbit.start + m) atTop atTop).comp hj.tendsto_atTop))
  have h := ((continuous_apply (spectralCoreSpectrumIndex i)).continuousAt.tendsto.comp
    ((ha t).tendsto.comp ((tendsto_const_nhds.prodMk_nhds hs).prodMk_nhds hh)))
  simpa only [Function.comp_def, hchart, hface] using h

private theorem exteriorLimit {s : ℕ} {source : SpectralElevatableHopfConfiguration s}
    {p : SpectralNonconstantCenteredPeriodicProfile source} (orbit : LogarithmicWeightOrbit p)
    (hT : 0 < p.orbitTimeScale) (F : (ℝ × State s) × ℝ → ℝ)
    (hF : ∀ t, ContinuousAt F ((p.orbitParameter,p.physicalOrbitProfile t),0))
    (hzero : ∀ t, F ((p.orbitParameter,p.physicalOrbitProfile t),0) = 0) :
    Tendsto (fun k ↦ F ((p.orbitParameter,orbit.state k), ((orbit.start+k : ℕ) : ℝ)⁻¹))
      atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro j hj
  obtain ⟨_,⟨t,rfl⟩,v,hv,hphase⟩ :=
    (p.physicalOrbitProfile_periodic.compact_of_continuous hT.ne' p.physicalOrbitProfile_continuous).tendsto_subseq
      (fun k ↦ mem_range_self (f := p.physicalOrbitProfile) (logClock orbit.start (j k)))
  let n := j ∘ v
  have hn : Tendsto n atTop atTop := hj.comp hv.tendsto_atTop
  have hs : Tendsto (fun k ↦ orbit.state (n k)) atTop (𝓝 (p.physicalOrbitProfile t)) := by
    simpa only [n, logClock, Function.comp_def, sub_add_cancel, zero_add] using
      (orbit.log_shadow.comp hn).add hphase
  have hh : Tendsto (fun k ↦ ((orbit.start + n k : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
      ((by simpa only [Nat.add_comm orbit.start] using tendsto_add_atTop_nat orbit.start :
        Tendsto (fun m : ℕ ↦ orbit.start + m) atTop atTop).comp hn))
  refine ⟨v, ?_⟩
  simpa only [Function.comp_def,hzero,n] using
    ((hF t).tendsto.comp ((tendsto_const_nhds.prodMk_nhds hs).prodMk_nhds hh))

/-- The exact limiting set at each node is the range of its affine weight on the
same selected periodic orbit. Each limiting set is a nondegenerate closed interval. -/
theorem coreWeightProfileIntervals (s : ℕ) (hs : 4 ≤ s) :
    ∃ (configuration : TwoRestartRealizedRegularHopfConfiguration s)
      (p : SpectralNonconstantCenteredPeriodicProfile configuration.regular.source)
      (orbit : LogarithmicWeightOrbit p), SignedCGShadowRealization orbit ∧
      0 < p.orbitTimeScale ∧
      (∀ g : Fin 2, Tendsto (fun k ↦ orbit.weight k (twoRestartCurrentExternalWeightIndex g)) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ generalSquaredWeightMap s (configuration.regular.source.spectrumAt p.orbitParameter)
          (orbit.weight k) (twoRestartCurrentExternalWeightIndex g)) atTop (𝓝 0)) ∧ ∀ i : Fin (s+2),
        limitSet (fun k ↦ orbit.weight k (spectralCoreSpectrumIndex i)) =
          range (p.phasePPhysicalWeightProfile i) ∧
        ∃ lo hi : ℝ, lo < hi ∧ range (p.phasePPhysicalWeightProfile i) = Icc lo hi := by
  obtain ⟨configuration⟩ := RestartedCG.hopfDegreeConfiguration s hs
  let cfg := configuration.regular
  let source := cfg.source
  let center := (source.parameter, source.germ.equilibrium source.restart_ge_two source.parameter)
  let w := twoRestartCurrentRealScaledInputWeight cfg
  have ha : ∀ᶠ v in 𝓝 center, ContinuousAt w (v,0) := by
    have h1 := (twoRestartCurrentRealScaledInputWeight_analyticAt_base cfg).eventually_analyticAt
    have h2 : ContinuousAt (fun v : ℝ × State s ↦ (v,(0:ℝ))) center :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [h2.eventually h1] with v hv using hv.continuousAt
  let wmid := fun x : (ℝ × State s) × ℝ ↦ generalSquaredWeightMap s (source.spectrumAt x.1.1) (w x)
  have hm : ∀ᶠ v in 𝓝 center, ContinuousAt wmid (v,0) := by
    have h2 : ContinuousAt (fun v : ℝ × State s ↦ (v,(0:ℝ))) center :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [h2.eventually (oddWeightsAnalytic cfg).eventually_analyticAt] with v hv using hv.continuousAt
  obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.mp (ha.and (hm.and (coreFace cfg)))
  obtain ⟨ρ, C, hρ, hC, hAnalytic, hLip⟩ := source.exists_leading_uniformTaylorTube
  obtain ⟨parameterTube, hparameterTube, stateTube, hstateTube, hcompat⟩ :=
    configuration.exists_literalShadowCompatibility configuration.concreteCurrentRemainderExtension
  let radius := min (ρ/2) (δ/2)
  have hr : 0 < radius := lt_min (by linarith) (by linarith)
  have hrρ : radius < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrδ : radius < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨p, _, hq, hT, hprof⟩ := cfg.exists_periodicProfile_with_smallDerivative_in_tubes
    hparameterTube hstateTube hr hC zero_lt_one (by
      intro x hx y hy
      exact hLip _ (Metric.closedBall_subset_closedBall hrρ.le hx)
        _ (Metric.closedBall_subset_closedBall hrρ.le hy))
  obtain ⟨hqDomain, hAmplitude, compat, hChart⟩ := hcompat p hq (fun t ↦ (hprof t).1)
  let J : State s → ℝ × State s := fun z ↦ (p.orbitParameter,z)
  let U := compat.neighborhood ∩ J ⁻¹' Metric.ball center ρ
  have hJ : Continuous J := continuous_const.prodMk continuous_id
  have hU : IsOpen U := compat.neighborhood_isOpen.inter (Metric.isOpen_ball.preimage hJ)
  have hG (z : State s) (hz : z ∈ U) : AnalyticAt ℝ (spectralLeadingJoint source) (J z) :=
    hAnalytic _ (Metric.ball_subset_closedBall hz.2)
  have hγ (t : ℝ) : p.physicalOrbitProfile t ∈ U := by
    refine ⟨?_, Metric.closedBall_subset_ball hrρ (hprof t).2.1⟩
    simpa only [add_zero] using compat.orbit_tube_mem t 0 (by simpa using compat.orbitTubeRadius_pos.le)
  obtain ⟨orbit, horbitChart⟩ := RestartedCG.exact_log_orbit p hT compat U hU
    Set.inter_subset_left hG hγ
  have hweight (k : ℕ) : orbit.weight k = w ((p.orbitParameter,orbit.state k),
      ((orbit.start + k : ℕ) : ℝ)⁻¹) := by
    rw [orbit.weight_eq, horbitChart, hChart]
    exact (twoRestartCurrentRealScaledInputWeight_invNat cfg
      (orbit.start_pos.trans (Nat.le_add_right _ _)) p.orbitParameter (orbit.state k)).symm
  have hface (t : ℝ) := hδball (Metric.closedBall_subset_ball hrδ (hprof t).2.1)
  have limits := weightsOnOrbit cfg p orbit hT (fun t ↦ (hface t).1) (fun t ↦ (hface t).2.2) hweight
  refine ⟨configuration, p, orbit, RestartedCG.signed_realization hT orbit, hT, ?_, ?_⟩
  · intro g
    let i := twoRestartCurrentExternalWeightIndex (r := s) g
    have hz (t : ℝ) : w ((p.orbitParameter,p.physicalOrbitProfile t),0) i = 0 := by
      simp [w,i,twoRestartCurrentRealScaledInputWeight_external]
    have he := exteriorLimit orbit hT (fun x ↦ w x i)
      (fun t ↦ (continuous_apply i).continuousAt.comp (hface t).1) hz
    have ho := exteriorLimit orbit hT (fun x ↦ wmid x i)
      (fun t ↦ (continuous_apply i).continuousAt.comp (hface t).2.1)
      (fun t ↦ by simp only [wmid,generalSquaredWeightMap,hz,zero_mul,zero_div])
    exact ⟨by simpa only [hweight,i] using he, by simpa only [hweight,i,wmid] using ho⟩
  intro i
  exact ⟨limits i, periodicRange hT (p.phasePPhysicalWeightProfile_continuous i)
    (p.phasePPhysicalWeightProfile_periodic i) ⟨_,_,p.phasePPhysicalWeightProfile_distinct hT i⟩⟩

/-- The all-degree Hopf construction provides one exact, nonterminating signed CG
trajectory with nondegenerate intervals of limiting weights at all its core nodes. -/
theorem coreWeightIntervals (s : ℕ) (hs : 4 ≤ s) :
    ∃ (pNodes : Fin (s+4) → ℝ) (b : RealVector (s+4)) (x : ℕ → RealVector (s+4)),
      Function.Injective pNodes ∧ (∀ j, 0 < pNodes j) ∧
      IsRestartedCGTrajectory s (Matrix.diagonal pNodes) b 0 x ∧
      NeverTerminates (Matrix.diagonal pNodes) b x ∧
      (∀ g : Fin 2,
        Tendsto (fun k ↦ spectralWeight (normalizedResidual (Matrix.diagonal pNodes) b (x (2*k)))
          (twoRestartCurrentExternalWeightIndex g)) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ spectralWeight (normalizedResidual (Matrix.diagonal pNodes) b (x (2*k+1)))
          (twoRestartCurrentExternalWeightIndex g)) atTop (𝓝 0)) ∧
      ∀ i : Fin (s+2), ∃ lo hi : ℝ, lo < hi ∧
        limitSet (fun k ↦ spectralWeight (normalizedResidual (Matrix.diagonal pNodes) b (x (2*k)))
          (spectralCoreSpectrumIndex i)) = Icc lo hi := by
  obtain ⟨_, p, orbit, hCGorbit, _, hExt, limits⟩ := coreWeightProfileIntervals s hs
  obtain ⟨L, x, hInj, hPos, _, _, _, hCG, hNon, _, _, hWeights, _⟩ := hCGorbit
  refine ⟨_, _, x, hInj, hPos, hCG, hNon, ?_, ?_⟩
  · intro g
    simpa only [hWeights, interleaveSequences_even, interleaveSequences_odd] using hExt g
  intro i
  obtain ⟨hprofile, lo, hi, hlt, hI⟩ := limits i
  refine ⟨lo,hi,hlt,?_⟩
  simpa only [hWeights, interleaveSequences_even] using hprofile.trans hI

end KrylovAnalysis.CoreWeightIntervals

#print axioms KrylovAnalysis.CoreWeightIntervals.coreWeightProfileIntervals
#print axioms KrylovAnalysis.CoreWeightIntervals.coreWeightIntervals

