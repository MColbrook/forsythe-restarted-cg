module

public import ProofProject.TwoRestartCurrentPuncturedRegularTube
public import ProofProject.TwoRestartCurrentVisibleWeightDefect

@[expose] public section


/-!
# Regular physical-weight tubes for the current chart

This module gives the mass and canonical nonvanishing facts needed by the
physical-weight side of the localized reconstruction. All statements
refer to the current nonlinear encoder and its first squared-weight
block.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

local notation "SourceState" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))
local notation "SourceWeight" => (fun r : ℕ ↦ (Fin (r + 4) → ℝ))
local notation "ScaledPoint" => (fun r : ℕ ↦ ((ℝ × SourceState r) × ℝ))

/-! ## Exact mass of the nonlinear current encoder -/

/-- On its input regular locus, the nonlinear current encoder has
total mass one. -/
theorem twoRestartCurrentIntrinsicChartToWeight_sum_eq_one
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    (q : ℝ) (z : SourceState r)
    (hinput : TwoRestartCurrentInputRegularData
      source hcoprime q z) :
    ∑ i, twoRestartCurrentIntrinsicChartToWeight
      source hcoprime q z i = 1 := by
  let y := twoRestartCurrentScalarToRawPhase source q z
  let c := twoRestartCurrentPhaseCoordinateInverse
    source hcoprime q y
  let core := twoRestartCurrentIntrinsicCoreChartToWeight
    source hcoprime q y
  have hcore : ∑ i : Fin (r + 2), core i = 1 := by
    change ∑ i : Fin (r + 2),
        twoRestartPhaseCoefficientWeight source q c.1
          (generalMonicPolynomial r c.2) i = 1
    exact twoRestartPhaseCoefficientWeight_sum_eq_one
      hinput.raw_sum_ne
  rw [show (∑ i, twoRestartCurrentIntrinsicChartToWeight
      source hcoprime q z i) =
        ∑ i, twoRestartCurrentIntrinsicChartToUncastWeight
          source hcoprime q z i by
    exact (twoRestartWeightIndexEquiv r).sum_comp _]
  rw [Fin.sum_univ_add]
  simp only [twoRestartCurrentIntrinsicChartToUncastWeight,
    Fin.append_left, Fin.append_right]
  change (∑ i : Fin (r + 2),
      twoRestartPhysicalRemainingMass z * core i) +
        ∑ g : Fin 2, scalarHopfStatePhi z g = 1
  rw [← Finset.mul_sum, hcore]
  simp [twoRestartPhysicalRemainingMass]

/-! ## Canonical regularity of the input and intermediate weights -/

/-- The four canonical nonvanishing conditions used by the exact
squared-weight shadow, at one point of the real scale. -/
structure TwoRestartCurrentCanonicalRegularData
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    (x : ScaledPoint r) : Prop where
  input_monic_zero_ne :
    (canonicalMonicPolynomial r (configuration.source.spectrumAt x.1.1)
      (twoRestartCurrentRealScaledInputWeight configuration x)).eval 0 ≠ 0
  input_factor_ne : ∀ i : Fin (r + 4),
    (canonicalResidualPolynomial r (configuration.source.spectrumAt x.1.1)
      (twoRestartCurrentRealScaledInputWeight configuration x)).eval
        (configuration.source.spectrumAt x.1.1 i) ≠ 0
  intermediate_monic_zero_ne :
    (canonicalMonicPolynomial r (configuration.source.spectrumAt x.1.1)
      (generalSquaredWeightMap r (configuration.source.spectrumAt x.1.1)
        (twoRestartCurrentRealScaledInputWeight configuration x))).eval 0 ≠ 0
  intermediate_factor_ne : ∀ i : Fin (r + 4),
    (canonicalResidualPolynomial r (configuration.source.spectrumAt x.1.1)
      (generalSquaredWeightMap r (configuration.source.spectrumAt x.1.1)
        (twoRestartCurrentRealScaledInputWeight configuration x))).eval
          (configuration.source.spectrumAt x.1.1 i) ≠ 0

private theorem twoRestart_regularWeightTube_P_eval_spectrum_ne_zero
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (i : Fin (r + 4)) :
    (source.P source.parameter).eval (source.spectrum i) ≠ 0 := by
  let k := twoRestartWeightIndexEquiv r i
  change (source.P source.parameter).eval
    (Fin.append (source.germ.coreRoot source.parameter)
      (source.germ.externalRoot source.parameter) k) ≠ 0
  refine Fin.addCases (motive := fun k ↦
    (source.P source.parameter).eval
      (Fin.append (source.germ.coreRoot source.parameter)
        (source.germ.externalRoot source.parameter) k) ≠ 0) ?_ ?_ k
  · intro j
    simpa only [Fin.append_left] using
      source.core_P_eval_ne_zero source.parameter_mem j
  · intro g
    have hproduct := source.external_sheet_on source.parameter
      source.parameter_mem g
    have hproductNe :
        (source.P source.parameter).eval
            (source.germ.externalRoot source.parameter g) *
          (source.Q source.parameter).eval
            (source.germ.externalRoot source.parameter g) ≠ 0 := by
      rw [hproduct]
      exact neg_ne_zero.mpr source.C0_pos.ne'
    simpa only [Fin.append_right] using
      (mul_ne_zero_iff.mp hproductNe).1

private theorem twoRestart_regularWeightTube_Q_eval_spectrum_ne_zero
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (i : Fin (r + 4)) :
    (source.Q source.parameter).eval (source.spectrum i) ≠ 0 := by
  let k := twoRestartWeightIndexEquiv r i
  change (source.Q source.parameter).eval
    (Fin.append (source.germ.coreRoot source.parameter)
      (source.germ.externalRoot source.parameter) k) ≠ 0
  refine Fin.addCases (motive := fun k ↦
    (source.Q source.parameter).eval
      (Fin.append (source.germ.coreRoot source.parameter)
        (source.germ.externalRoot source.parameter) k) ≠ 0) ?_ ?_ k
  · intro j
    simpa only [Fin.append_left] using
      source.core_Q_eval_ne_zero source.parameter_mem j
  · intro g
    have hproduct := source.external_sheet_on source.parameter
      source.parameter_mem g
    have hproductNe :
        (source.P source.parameter).eval
            (source.germ.externalRoot source.parameter g) *
          (source.Q source.parameter).eval
            (source.germ.externalRoot source.parameter g) ≠ 0 := by
      rw [hproduct]
      exact neg_ne_zero.mpr source.C0_pos.ne'
    simpa only [Fin.append_right] using
      (mul_ne_zero_iff.mp hproductNe).2

private theorem twoRestart_regularWeightTube_phaseP_residual_ne
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    (i : Fin (r + 4)) :
    (canonicalResidualPolynomial r configuration.source.spectrum
      (twoRestartEmbeddedPhasePWeight configuration.source)).eval
        (configuration.source.spectrum i) ≠ 0 := by
  rw [canonicalResidualPolynomial,
    twoRestartCanonicalMonicPolynomial_embeddedPhaseP]
  simp only [eval_mul, eval_C]
  exact mul_ne_zero (inv_ne_zero configuration.P_eval_zero_ne)
    (twoRestart_regularWeightTube_P_eval_spectrum_ne_zero
      configuration.source i)

private theorem twoRestart_regularWeightTube_phaseQ_residual_ne
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    (i : Fin (r + 4)) :
    (canonicalResidualPolynomial r configuration.source.spectrum
      (twoRestartEmbeddedPhaseQWeight configuration.source)).eval
        (configuration.source.spectrum i) ≠ 0 := by
  rw [canonicalResidualPolynomial,
    twoRestartCanonicalMonicPolynomial_embeddedPhaseQ]
  simp only [eval_mul, eval_C]
  exact mul_ne_zero (inv_ne_zero configuration.Q_eval_zero_ne)
    (twoRestart_regularWeightTube_Q_eval_spectrum_ne_zero
      configuration.source i)

set_option maxHeartbeats 2400000 in
/-- The input and its first squared-weight image retain all four canonical
nonvanishing conditions on one joint parameter-state-scale neighborhood. -/
theorem twoRestartCurrentCanonicalRegularData_eventually
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    ∀ᶠ x in nhds
        ((configuration.source.parameter,
          configuration.source.germ.equilibrium
            configuration.source.restart_ge_two
            configuration.source.parameter), 0),
      TwoRestartCurrentCanonicalRegularData configuration x := by
  let source := configuration.source
  let wP := twoRestartEmbeddedPhasePWeight source
  let wQ := twoRestartEmbeddedPhaseQWeight source
  let p : ScaledPoint r :=
    ((source.parameter,
      source.germ.equilibrium source.restart_ge_two source.parameter), 0)
  let lam : ScaledPoint r → SourceWeight r :=
    fun x ↦ source.spectrumAt x.1.1
  let win : ScaledPoint r → SourceWeight r :=
    twoRestartCurrentRealScaledInputWeight configuration
  let wmid : ScaledPoint r → SourceWeight r :=
    fun x ↦ generalSquaredWeightMap r (lam x) (win x)
  have hq : AnalyticAt ℝ (fun x : ScaledPoint r ↦ x.1.1) p :=
    analyticAt_fst.comp analyticAt_fst
  have hlam (i : Fin (r + 4)) : AnalyticAt ℝ
      (fun x : ScaledPoint r ↦ lam x i) p := by
    change AnalyticAt ℝ
      ((fun q ↦ source.spectrumAt q i) ∘
        fun x : ScaledPoint r ↦ x.1.1) p
    exact (source.spectrumAt_coord_analyticAt i).comp
      (f := fun x : ScaledPoint r ↦ x.1.1) hq
  have hwin : AnalyticAt ℝ win p := by
    simpa only [win, p, source] using
      twoRestartCurrentRealScaledInputWeight_analyticAt_base configuration
  have hwinCoord (i : Fin (r + 4)) : AnalyticAt ℝ
      (fun x : ScaledPoint r ↦ win x i) p := by
    let proj : SourceWeight r →L[ℝ] ℝ :=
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
  have hmidCoord (i : Fin (r + 4)) : AnalyticAt ℝ
      (fun x : ScaledPoint r ↦ wmid x i) p := by
    let proj : SourceWeight r →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ wmid) p
    exact (proj.analyticAt _).comp hmid
  have hmidBase : wmid p = wQ := by
    dsimp only [wmid]
    rw [hwinBase, hlamBase]
    exact twoRestartSquaredWeightMap_embeddedPhaseP source
      configuration.P_eval_zero_ne
  have hdetQ : (finiteMomentGram r (lam p) (wmid p)).det ≠ 0 := by
    rw [hmidBase, hlamBase]
    exact twoRestartEmbeddedPhaseQ_momentGram_det_ne_zero source
  have hzeroQ :
      (canonicalMonicPolynomial r (lam p) (wmid p)).eval 0 ≠ 0 := by
    rw [hmidBase, hlamBase,
      twoRestartCanonicalMonicPolynomial_embeddedPhaseQ]
    exact configuration.Q_eval_zero_ne
  have ezeroP : ∀ᶠ x in nhds p,
      (canonicalMonicPolynomial r (lam x) (win x)).eval 0 ≠ 0 := by
    have ha := analyticAt_canonicalMonicPolynomial_comp_eval r lam win
      (fun _ : ScaledPoint r ↦ (0 : ℝ)) hlam hwinCoord
      analyticAt_const hdetP
    exact ha.continuousAt.eventually_ne hzeroP
  have ezeroQ : ∀ᶠ x in nhds p,
      (canonicalMonicPolynomial r (lam x) (wmid x)).eval 0 ≠ 0 := by
    have ha := analyticAt_canonicalMonicPolynomial_comp_eval r lam wmid
      (fun _ : ScaledPoint r ↦ (0 : ℝ)) hlam hmidCoord
      analyticAt_const hdetQ
    exact ha.continuousAt.eventually_ne hzeroQ
  have eresP : ∀ᶠ x in nhds p, ∀ i : Fin (r + 4),
      (canonicalResidualPolynomial r (lam x) (win x)).eval (lam x i) ≠ 0 := by
    rw [eventually_all]
    intro i
    have ha := analyticAt_canonicalResidualPolynomial_comp_eval r lam win
      (fun x ↦ lam x i) hlam hwinCoord (hlam i) hdetP hzeroP
    apply ha.continuousAt.eventually_ne
    rw [hwinBase, hlamBase]
    exact twoRestart_regularWeightTube_phaseP_residual_ne
      configuration i
  have eresQ : ∀ᶠ x in nhds p, ∀ i : Fin (r + 4),
      (canonicalResidualPolynomial r (lam x) (wmid x)).eval (lam x i) ≠ 0 := by
    rw [eventually_all]
    intro i
    have ha := analyticAt_canonicalResidualPolynomial_comp_eval r lam wmid
      (fun x ↦ lam x i) hlam hmidCoord (hlam i) hdetQ hzeroQ
    apply ha.continuousAt.eventually_ne
    rw [hmidBase, hlamBase]
    exact twoRestart_regularWeightTube_phaseQ_residual_ne
      configuration i
  filter_upwards [ezeroP, eresP, ezeroQ, eresQ] with x hxP hxresP hxQ hxresQ
  exact
    { input_monic_zero_ne := hxP
      input_factor_ne := hxresP
      intermediate_monic_zero_ne := hxQ
      intermediate_factor_ne := hxresQ }

/-- All physical-weight facts needed by `HasRegularWeightTubeOn`, before
the visible-coordinate estimate is added. -/
structure TwoRestartCurrentRegularWeightData
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    (x : ScaledPoint r) : Prop
    extends TwoRestartCurrentCanonicalRegularData configuration x where
  input_weight_pos : ∀ i : Fin (r + 4),
    0 < twoRestartCurrentRealScaledInputWeight configuration x i
  input_weight_sum :
    ∑ i, twoRestartCurrentRealScaledInputWeight configuration x i = 1

/-- On the punctured real-scale collar, the input weight is a positive
probability weight and both its canonical phases are regular. -/
theorem twoRestartCurrentRegularWeightData_eventually_realScaled
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    ∀ᶠ x in nhds
        ((configuration.source.parameter,
          configuration.source.germ.equilibrium
            configuration.source.restart_ge_two
            configuration.source.parameter), 0),
      x.2 ≠ 0 → TwoRestartCurrentRegularWeightData configuration x := by
  let source := configuration.source
  let p : ScaledPoint r :=
    ((source.parameter,
      source.germ.equilibrium source.restart_ge_two source.parameter), 0)
  have hcanonical :=
    twoRestartCurrentCanonicalRegularData_eventually configuration
  have hpos :=
    twoRestartCurrentRealScaledInputWeight_pos_eventually configuration
  have hregular :=
    twoRestartCurrentRegularData_eventually_realScaled configuration
  change ∀ᶠ x in nhds p, _
  filter_upwards [hcanonical, hpos, hregular] with x hxCanonical hxPos hxRegular
  intro ht
  have hx := hxRegular ht
  have hsum : ∑ i,
      twoRestartCurrentRealScaledInputWeight configuration x i = 1 := by
    exact twoRestartCurrentIntrinsicChartToWeight_sum_eq_one
      source configuration.phase_coprime x.1.1
        (twoRestartCurrentRealPhysicalScaleState
          source x.1.1 x.2 x.1.2) hx.2.2.1
  exact
    { hxCanonical with
      input_weight_pos := hxPos ht
      input_weight_sum := hsum }

/-- One closed joint ball simultaneously controls physical-weight
regularity and the visible pivot error by a constant times the real scale. -/
theorem exists_twoRestartCurrentRegularWeight_closedBall
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    ∃ rho C : ℝ, 0 < rho ∧ 0 ≤ C ∧
      (∀ x ∈ Metric.closedBall
          ((configuration.source.parameter,
            configuration.source.germ.equilibrium
              configuration.source.restart_ge_two
              configuration.source.parameter), 0) rho,
        x.2 ≠ 0 →
          TwoRestartCurrentRegularWeightData configuration x) ∧
      ∀ x ∈ Metric.closedBall
          ((configuration.source.parameter,
            configuration.source.germ.equilibrium
              configuration.source.restart_ge_two
              configuration.source.parameter), 0) rho,
        |twoRestartCurrentVisibleWeightDefect configuration x| ≤
          C * |x.2| := by
  let source := configuration.source
  let p : ScaledPoint r :=
    ((source.parameter,
      source.germ.equilibrium source.restart_ge_two source.parameter), 0)
  have hregular :=
    twoRestartCurrentRegularWeightData_eventually_realScaled configuration
  obtain ⟨eps, heps, hepsBall⟩ := Metric.mem_nhds_iff.mp hregular
  obtain ⟨rhoVisible, C, hrhoVisible, hC, hvisible⟩ :=
    twoRestartCurrentVisibleWeightDefect_closedBall_bound configuration
  let rho := min rhoVisible (eps / 2)
  have hrho : 0 < rho := lt_min hrhoVisible (by linarith)
  have hrhoEps : rho < eps :=
    (min_le_right rhoVisible (eps / 2)).trans_lt (by linarith)
  have hrhoVisible' : rho ≤ rhoVisible := min_le_left _ _
  refine ⟨rho, C, hrho, hC, ?_, ?_⟩
  · intro x hx ht
    exact hepsBall (Metric.closedBall_subset_ball hrhoEps hx) ht
  · intro x hx
    exact hvisible x
      (Metric.closedBall_subset_closedBall hrhoVisible' hx)

/-! ## Direct construction of the abstract regular-weight tube -/

/-- A joint closed-ball collar yields `HasRegularWeightTubeOn` for every
fixed parameter and state set whose sufficiently large inverse-natural
slices lie in that collar. -/
theorem twoRestartCurrentLocalReconstruction_hasRegularWeightTubeOn_of_closedBall
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    {q : ℝ} (hq : q ∈ configuration.source.parameterDomain)
    (hamp : ∀ g : Fin 2, 0 < configuration.source.germ.amplitude q g)
    {N : ℕ} (hN : 1 ≤ N) {V : Set (SourceState r)} {rho C : ℝ}
    (hC : 0 ≤ C)
    (hregular : ∀ x ∈ Metric.closedBall
        ((configuration.source.parameter,
          configuration.source.germ.equilibrium
            configuration.source.restart_ge_two
            configuration.source.parameter), 0) rho,
      x.2 ≠ 0 → TwoRestartCurrentRegularWeightData configuration x)
    (hvisible : ∀ x ∈ Metric.closedBall
        ((configuration.source.parameter,
          configuration.source.germ.equilibrium
            configuration.source.restart_ge_two
            configuration.source.parameter), 0) rho,
      |twoRestartCurrentVisibleWeightDefect configuration x| ≤
        C * |x.2|)
    (hslice : ∀ n : ℕ, N ≤ n → ∀ z ∈ V,
      ((q, z), (n : ℝ)⁻¹) ∈ Metric.closedBall
        ((configuration.source.parameter,
          configuration.source.germ.equilibrium
            configuration.source.restart_ge_two
            configuration.source.parameter), 0) rho) :
    (twoRestartCurrentLocalReconstruction configuration.source
      configuration.phase_coprime hq hamp).HasRegularWeightTubeOn N V := by
  let source := configuration.source
  let chart := twoRestartCurrentLocalReconstruction source
    configuration.phase_coprime hq hamp
  have hnPos {n : ℕ} (hn : N ≤ n) : 1 ≤ n := hN.trans hn
  have hinvNe {n : ℕ} (hn : N ≤ n) : (n : ℝ)⁻¹ ≠ 0 := by
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hnPos hn)))
  have hdata {n : ℕ} (hn : N ≤ n) {z : SourceState r} (hz : z ∈ V) :
      TwoRestartCurrentRegularWeightData configuration
        ((q, z), (n : ℝ)⁻¹) :=
    hregular _ (hslice n hn z hz) (hinvNe hn)
  change chart.HasRegularWeightTubeOn N V
  refine
    { reconstructed_weight_pos := ?_
      reconstructed_weight_sum := ?_
      reconstructed_monic_zero_ne := ?_
      reconstructed_factor_ne := ?_
      returned_monic_zero_ne := ?_
      returned_factor_ne := ?_
      reconstructed_visible_weight_error := ?_ }
  · intro n hn z hz i
    have hd := (hdata hn hz).input_weight_pos i
    change 0 < twoRestartCurrentIntrinsicLogChartToWeight source
      configuration.phase_coprime q
        (twoRestartLogScaleState source q n z) i
    rw [← twoRestartCurrentRealScaledInputWeight_invNat
      configuration (hnPos hn) q z]
    exact hd
  · intro n hn z hz
    have hd := (hdata hn hz).input_weight_sum
    change ∑ i, twoRestartCurrentIntrinsicLogChartToWeight source
      configuration.phase_coprime q
        (twoRestartLogScaleState source q n z) i = 1
    rw [← twoRestartCurrentRealScaledInputWeight_invNat
      configuration (hnPos hn) q z]
    exact hd
  · intro n hn z hz
    have hd := (hdata hn hz).input_monic_zero_ne
    change (canonicalMonicPolynomial r (source.spectrumAt q)
      (twoRestartCurrentIntrinsicLogChartToWeight source
        configuration.phase_coprime q
          (twoRestartLogScaleState source q n z))).eval 0 ≠ 0
    rw [← twoRestartCurrentRealScaledInputWeight_invNat
      configuration (hnPos hn) q z]
    exact hd
  · intro n hn z hz i
    have hd := (hdata hn hz).input_factor_ne i
    change (canonicalResidualPolynomial r (source.spectrumAt q)
      (twoRestartCurrentIntrinsicLogChartToWeight source
        configuration.phase_coprime q
          (twoRestartLogScaleState source q n z))).eval
            (source.spectrumAt q i) ≠ 0
    rw [← twoRestartCurrentRealScaledInputWeight_invNat
      configuration (hnPos hn) q z]
    exact hd
  · intro n hn z hz
    have hd := (hdata hn hz).intermediate_monic_zero_ne
    change (canonicalMonicPolynomial r (source.spectrumAt q)
      (generalSquaredWeightMap r (source.spectrumAt q)
        (twoRestartCurrentIntrinsicLogChartToWeight source
          configuration.phase_coprime q
            (twoRestartLogScaleState source q n z)))).eval 0 ≠ 0
    rw [← twoRestartCurrentRealScaledInputWeight_invNat
      configuration (hnPos hn) q z]
    exact hd
  · intro n hn z hz i
    have hd := (hdata hn hz).intermediate_factor_ne i
    change (canonicalResidualPolynomial r (source.spectrumAt q)
      (generalSquaredWeightMap r (source.spectrumAt q)
        (twoRestartCurrentIntrinsicLogChartToWeight source
          configuration.phase_coprime q
            (twoRestartLogScaleState source q n z)))).eval
              (source.spectrumAt q i) ≠ 0
    rw [← twoRestartCurrentRealScaledInputWeight_invNat
      configuration (hnPos hn) q z]
    exact hd
  · refine ⟨C, hC, ?_⟩
    intro n hn z hz
    have hd := hvisible _ (hslice n hn z hz)
    change |twoRestartCurrentIntrinsicLogChartToWeight source
          configuration.phase_coprime q
            (twoRestartLogScaleState source q n z)
              (spectralCoreSpectrumIndex (0 : Fin (r + 2))) -
        scalarHopfPhaseWeightP source.Q source.germ.coreRoot q
          (scalarHopfStateA z) 0| ≤ C * (n : ℝ)⁻¹
    rw [← twoRestartCurrentRealScaledInputWeight_invNat
      configuration (hnPos hn) q z]
    have hnRealPos : 0 < (n : ℝ) := by
      exact_mod_cast (Nat.zero_lt_of_lt (hnPos hn))
    have hinvPos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hnRealPos
    simpa only [twoRestartCurrentVisibleWeightDefect,
      twoRestartPhasePWeight, abs_of_pos hinvPos] using hd

end

end ProofProject
