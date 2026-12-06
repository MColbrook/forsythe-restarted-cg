module

public import ProofProject.TwoRestartCurrentRegularTube

@[expose] public section


/-!
# Punctured regular collar for the current real scale

The analytic real-scale extension meets the fixed sheet at scale zero. All
open chart hypotheses persist there, while the two physical external masses
become strictly positive at every nearby nonzero scale.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

local notation "SourceState" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))
local notation "SourceWeight" => (fun r : ℕ ↦ (Fin (r + 4) → ℝ))
local notation "ScaledPoint" => (fun r : ℕ ↦ ((ℝ × SourceState r) × ℝ))

/-- The specified full-weight index of external mode `g`. -/
def twoRestartCurrentExternalWeightIndex {r : ℕ} (g : Fin 2) :
    Fin (r + 4) :=
  (twoRestartWeightIndexEquiv r).symm (Fin.natAdd (r + 2) g)

private theorem twoRestart_P_eval_spectrum_ne_zero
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

private theorem twoRestart_Q_eval_spectrum_ne_zero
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

private theorem twoRestart_phaseP_residual_eval_spectrum_ne_zero
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    (i : Fin (r + 4)) :
    (canonicalResidualPolynomial r configuration.source.spectrum
      (twoRestartEmbeddedPhasePWeight configuration.source)).eval
        (configuration.source.spectrum i) ≠ 0 := by
  rw [canonicalResidualPolynomial,
    twoRestartCanonicalMonicPolynomial_embeddedPhaseP]
  simp only [eval_mul, eval_C]
  exact mul_ne_zero (inv_ne_zero configuration.P_eval_zero_ne)
    (twoRestart_P_eval_spectrum_ne_zero configuration.source i)

private theorem twoRestart_phaseQ_residual_eval_spectrum_ne_zero
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    (i : Fin (r + 4)) :
    (canonicalResidualPolynomial r configuration.source.spectrum
      (twoRestartEmbeddedPhaseQWeight configuration.source)).eval
        (configuration.source.spectrum i) ≠ 0 := by
  rw [canonicalResidualPolynomial,
    twoRestartCanonicalMonicPolynomial_embeddedPhaseQ]
  simp only [eval_mul, eval_C]
  exact mul_ne_zero (inv_ne_zero configuration.Q_eval_zero_ne)
    (twoRestart_Q_eval_spectrum_ne_zero configuration.source i)

/-- The analytic real-scale input has its displayed `t²` external mass. -/
theorem twoRestartCurrentRealScaledInputWeight_external
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    (x : ScaledPoint r) (g : Fin 2) :
    twoRestartCurrentRealScaledInputWeight configuration x
        (twoRestartCurrentExternalWeightIndex g) =
      x.2 ^ 2 * configuration.source.germ.amplitude x.1.1 g *
        Real.exp (scalarHopfStatePhi x.1.2 g) := by
  unfold twoRestartCurrentRealScaledInputWeight
    twoRestartCurrentIntrinsicChartToWeight
    twoRestartCurrentIntrinsicChartToUncastWeight
    twoRestartCurrentExternalWeightIndex
  simp [twoRestartCurrentRealPhysicalScaleState,
    scalarHopfStatePhi]

/-- The current decoder copies the two specified external weights exactly into
the physical scalar coordinates. -/
theorem twoRestartCurrentIntrinsicWeightToChart_external
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (w : SourceWeight r) (g : Fin 2) :
    scalarHopfStatePhi
        (twoRestartCurrentIntrinsicWeightToChart source q w) g =
      w (twoRestartCurrentExternalWeightIndex g) := by
  unfold twoRestartCurrentIntrinsicWeightToChart
    twoRestartCurrentIntrinsicUncastWeightToChart
  rw [twoRestartCurrentRawPhaseToScalar_external]
  simp [twoRestartUncastExternalWeight,
    twoRestartCurrentExternalWeightIndex]

/-- All retained core weights of the real-scale input remain positive near
the zero-scale base point. -/
theorem twoRestartCurrentRealScaledInputWeight_core_pos_eventually
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    ∀ᶠ x in nhds
        ((configuration.source.parameter,
          configuration.source.germ.equilibrium
            configuration.source.restart_ge_two
            configuration.source.parameter), 0),
      ∀ i : Fin (r + 2),
        0 < twoRestartCurrentRealScaledInputWeight configuration x
          ((twoRestartWeightIndexEquiv r).symm (Fin.castAdd 2 i)) := by
  let p : ScaledPoint r :=
    ((configuration.source.parameter,
      configuration.source.germ.equilibrium
        configuration.source.restart_ge_two
        configuration.source.parameter), 0)
  have hweight :=
    twoRestartCurrentRealScaledInputWeight_analyticAt_base configuration
  rw [eventually_all]
  intro i
  let proj : SourceWeight r →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ)
      ((twoRestartWeightIndexEquiv r).symm (Fin.castAdd 2 i))
  have hcoord : AnalyticAt ℝ
      (fun x : ScaledPoint r ↦
        twoRestartCurrentRealScaledInputWeight configuration x
          ((twoRestartWeightIndexEquiv r).symm (Fin.castAdd 2 i))) p := by
    change AnalyticAt ℝ
      (proj ∘ twoRestartCurrentRealScaledInputWeight configuration) p
    exact (proj.analyticAt _).comp hweight
  apply hcoord.continuousAt.eventually
  apply Ioi_mem_nhds
  change 0 < twoRestartCurrentRealScaledInputWeight configuration p
    ((twoRestartWeightIndexEquiv r).symm (Fin.castAdd 2 i))
  rw [twoRestartCurrentRealScaledInputWeight_base]
  simpa [twoRestartEmbeddedPhasePWeight,
    SpectralElevatableHopfConfiguration.coreFaceWeight,
    appendZeroWeight, twoRestartPhasePWeight] using
      configuration.source.phaseP_pos i

/-- At every nearby nonzero real scale, all specified input weights are
strictly positive. -/
theorem twoRestartCurrentRealScaledInputWeight_pos_eventually
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    ∀ᶠ x in nhds
        ((configuration.source.parameter,
          configuration.source.germ.equilibrium
            configuration.source.restart_ge_two
            configuration.source.parameter), 0),
      x.2 ≠ 0 → ∀ i : Fin (r + 4),
        0 < twoRestartCurrentRealScaledInputWeight configuration x i := by
  let source := configuration.source
  let p : ScaledPoint r :=
    ((source.parameter,
      source.germ.equilibrium source.restart_ge_two source.parameter), 0)
  have hamp : ∀ᶠ x in nhds p, ∀ g : Fin 2,
      0 < source.germ.amplitude x.1.1 g := by
    rw [eventually_all]
    intro g
    have hq : AnalyticAt ℝ (fun x : ScaledPoint r ↦ x.1.1) p :=
      analyticAt_fst.comp analyticAt_fst
    have ha : AnalyticAt ℝ
        (fun x : ScaledPoint r ↦ source.germ.amplitude x.1.1 g) p := by
      exact (source.amplitude_analyticAt g).comp
        (f := fun x : ScaledPoint r ↦ x.1.1) hq
    exact ha.continuousAt.eventually
      (Ioi_mem_nhds (source.amplitude_pos g))
  have hcore :=
    twoRestartCurrentRealScaledInputWeight_core_pos_eventually configuration
  change ∀ᶠ x in nhds p, _
  filter_upwards [hamp, hcore] with x hxamp hxcore
  intro ht i
  let k := twoRestartWeightIndexEquiv r i
  refine Fin.addCases (motive := fun k ↦
    0 < twoRestartCurrentRealScaledInputWeight configuration x
      ((twoRestartWeightIndexEquiv r).symm k)) ?_ ?_ k
  · intro j
    exact hxcore j
  · intro g
    change 0 < twoRestartCurrentRealScaledInputWeight configuration x
      (twoRestartCurrentExternalWeightIndex g)
    rw [twoRestartCurrentRealScaledInputWeight_external]
    exact mul_pos (mul_pos (sq_pos_of_ne_zero ht)
      (hxamp g)) (Real.exp_pos _)

set_option maxHeartbeats 2400000 in
/-- On the punctured real-scale collar, both canonical blocks have positive
weights and the exact two-block return has total mass one. -/
theorem twoRestartCurrentRealScaledReturnedWeight_pos_sum_eventually
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    ∀ᶠ x in nhds
        ((configuration.source.parameter,
          configuration.source.germ.equilibrium
            configuration.source.restart_ge_two
            configuration.source.parameter), 0),
      x.2 ≠ 0 →
        (∀ i : Fin (r + 4),
          0 < twoRestartCurrentRealScaledReturnedWeight configuration x i) ∧
        ∑ i, twoRestartCurrentRealScaledReturnedWeight configuration x i = 1 := by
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
  have hresP : ∀ᶠ x in nhds p, ∀ i : Fin (r + 4),
      (canonicalResidualPolynomial r (lam x) (win x)).eval (lam x i) ≠ 0 := by
    rw [eventually_all]
    intro i
    have ha := analyticAt_canonicalResidualPolynomial_comp_eval r lam win
      (fun x ↦ lam x i) hlam hwinCoord (hlam i) hdetP hzeroP
    apply ha.continuousAt.eventually_ne
    rw [hwinBase, hlamBase]
    exact twoRestart_phaseP_residual_eval_spectrum_ne_zero
      configuration i
  have hresQ : ∀ᶠ x in nhds p, ∀ i : Fin (r + 4),
      (canonicalResidualPolynomial r (lam x) (wmid x)).eval (lam x i) ≠ 0 := by
    rw [eventually_all]
    intro i
    have ha := analyticAt_canonicalResidualPolynomial_comp_eval r lam wmid
      (fun x ↦ lam x i) hlam hmidCoord (hlam i) hdetQ hzeroQ
    apply ha.continuousAt.eventually_ne
    rw [hmidBase, hlamBase]
    exact twoRestart_phaseQ_residual_eval_spectrum_ne_zero
      configuration i
  have hinputPos :=
    twoRestartCurrentRealScaledInputWeight_pos_eventually configuration
  change ∀ᶠ x in nhds p, _
  filter_upwards [hinputPos, hresP, hresQ] with x hxpos hxresP hxresQ
  intro ht
  have hmidPos : ∀ i, 0 < wmid x i := fun i ↦
    generalSquaredWeightMap_pos (hxpos ht) hxresP i
  have hreturnedPos : ∀ i,
      0 < generalSquaredWeightMap r (lam x) (wmid x) i := fun i ↦
    generalSquaredWeightMap_pos hmidPos hxresQ i
  constructor
  · simpa only [twoRestartCurrentRealScaledReturnedWeight,
      spectralExactSquaredWeightReturn, lam, win, wmid, source] using
      hreturnedPos
  · simpa only [twoRestartCurrentRealScaledReturnedWeight,
      spectralExactSquaredWeightReturn, lam, win, wmid, source] using
      generalSquaredWeightMap_sum
        (canonicalResidualEnergy_pos hmidPos hxresQ).ne'

set_option maxHeartbeats 2400000 in
/-- The input-side inverse hypotheses persist on a physical neighborhood of
the retained scalar equilibrium. -/
theorem twoRestartCurrentInputRegularData_eventually
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    ∀ᶠ qz in nhds
        (configuration.source.parameter,
          configuration.source.germ.equilibrium
            configuration.source.restart_ge_two
            configuration.source.parameter),
      TwoRestartCurrentInputRegularData configuration.source
        configuration.phase_coprime qz.1 qz.2 := by
  let source := configuration.source
  let q₀ := source.parameter
  let z₀ := source.germ.equilibrium source.restart_ge_two q₀
  let c₀ := twoRestartPhaseCoefficientBase source q₀
    (source.germ.recovery q₀)
  let p : ℝ × SourceState r := (q₀, z₀)
  let raw : (ℝ × SourceState r) →
      (ℝ × TwoRestartPhaseFactorState r) :=
    fun qz ↦ (qz.1,
      twoRestartCurrentScalarToRawPhase source qz.1 qz.2)
  let coefficient : (ℝ × SourceState r) →
      TwoRestartPhaseCoefficientState r :=
    fun qz ↦ twoRestartCurrentPhaseCoordinateInverse source
      configuration.phase_coprime qz.1 (raw qz).2
  have hbase := twoRestartCurrentInputRegularData_base configuration
  have hbaseLocal : TwoRestartCurrentInputRegularData source
      configuration.phase_coprime q₀ z₀ := by
    simpa only [source, q₀, z₀] using hbase
  have hrawAnalytic : AnalyticAt ℝ raw p := by
    exact analyticAt_fst.prod
      (twoRestartCurrentScalarToRawPhase_joint_analyticAt_base source)
  have hrawBase : raw p = twoRestartPhaseCoordinateJointMap source
      (q₀, c₀) := by
    apply Prod.ext
    · rfl
    · dsimp only [raw, p, q₀, z₀, c₀]
      rw [twoRestartCurrentScalarToRawPhase_equilibrium]
      exact (twoRestartPhaseCoordinateMap_base source
        source.parameter_mem (source.germ.recovery source.parameter)
          (twoRestartPhasePartner_base_det_ne_zero source)).symm
  have hcoefficientAnalytic : AnalyticAt ℝ coefficient p := by
    change AnalyticAt ℝ
      ((fun qy : ℝ × TwoRestartPhaseFactorState r ↦
        twoRestartCurrentPhaseCoordinateInverse source
          configuration.phase_coprime qy.1 qy.2) ∘ raw) p
    exact
      (twoRestartCurrentPhaseCoordinateInverse_joint_analyticAt_base
        source configuration.phase_coprime).comp_of_eq hrawAnalytic hrawBase
  have hcoefficientBase : coefficient p = c₀ := by
    dsimp only [coefficient]
    rw [hrawBase]
    exact twoRestartCurrentPhaseCoordinateInverse_apply_map_base
      source configuration.phase_coprime
  have hinverseBase :
      twoRestartCurrentPhaseCoordinateInverse source
          configuration.phase_coprime q₀
          (twoRestartCurrentScalarToRawPhase source q₀ z₀) = c₀ := by
    simpa only [coefficient, raw, p] using hcoefficientBase
  have htarget : ∀ᶠ qz in nhds p,
      raw qz ∈ (twoRestartPhaseCoordinateJointHomeomorph
        source configuration.phase_coprime).target := by
    exact hrawAnalytic.continuousAt.eventually
      ((twoRestartPhaseCoordinateJointHomeomorph
        source configuration.phase_coprime).open_target.mem_nhds
          hbaseLocal.phase_target)
  have hq : AnalyticAt ℝ (fun qz : ℝ × SourceState r ↦ qz.1) p :=
    analyticAt_fst
  have hzcoord (i : Fin (r + 3)) : AnalyticAt ℝ
      (fun qz : ℝ × SourceState r ↦ qz.2 i) p := by
    let proj : SourceState r →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ Prod.snd) p
    exact (proj.analyticAt _).comp analyticAt_snd
  have hremaining : AnalyticAt ℝ
      (fun qz : ℝ × SourceState r ↦
        twoRestartPhysicalRemainingMass qz.2) p := by
    unfold twoRestartPhysicalRemainingMass
    apply analyticAt_const.sub
    apply Finset.univ.analyticAt_fun_sum
    intro g _
    simpa only [scalarHopfStatePhi] using
      hzcoord ⟨r + 1 + (g : ℕ), by omega⟩
  have eremaining : ∀ᶠ qz in nhds p,
      twoRestartPhysicalRemainingMass qz.2 ≠ 0 :=
    hremaining.continuousAt.eventually_ne hbaseLocal.remaining_ne
  have hroot (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qz : ℝ × SourceState r ↦ source.germ.coreRoot qz.1 i) p := by
    change AnalyticAt ℝ
      ((fun q ↦ source.germ.coreRoot q i) ∘
        fun qz : ℝ × SourceState r ↦ qz.1) p
    exact (source.coreRoot_analyticAt i).comp
      (f := fun qz : ℝ × SourceState r ↦ qz.1) hq
  have ha : AnalyticAt ℝ
      (fun qz : ℝ × SourceState r ↦ (coefficient qz).1) p :=
    analyticAt_fst.comp hcoefficientAnalytic
  have hc (j : Fin r) : AnalyticAt ℝ
      (fun qz : ℝ × SourceState r ↦ (coefficient qz).2 j) p := by
    let proj : (Fin r → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    change AnalyticAt ℝ (proj ∘ Prod.snd ∘ coefficient) p
    exact (proj.analyticAt _).comp (analyticAt_snd.comp hcoefficientAnalytic)
  have hpolyEval (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qz : ℝ × SourceState r ↦
        (generalMonicPolynomial r (coefficient qz).2).eval
          (source.germ.coreRoot qz.1 i)) p := by
    simp only [generalMonicPolynomial_eval, generalMonicEval,
      lowerPolynomialEval]
    apply (hroot i).pow r |>.add
    apply Finset.univ.analyticAt_fun_sum
    intro j _
    exact (hc j).mul ((hroot i).pow (j : ℕ))
  have hdelta (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qz : ℝ × SourceState r ↦
        (scalarHopfDelta source.germ.coreRoot qz.1).derivative.eval
          (source.germ.coreRoot qz.1 i)) p := by
    rw [show (fun qz : ℝ × SourceState r ↦
        (scalarHopfDelta source.germ.coreRoot qz.1).derivative.eval
          (source.germ.coreRoot qz.1 i)) =
      fun qz ↦ ∏ j ∈ (Finset.univ.erase i),
        (source.germ.coreRoot qz.1 i - source.germ.coreRoot qz.1 j) by
      funext qz
      simpa only [scalarHopfDelta, Lagrange.nodal, eval_prod, eval_sub,
        eval_X, eval_C] using
        (Lagrange.eval_nodal_derivative_eval_node_eq
          (R := ℝ) (s := (Finset.univ : Finset (Fin (r + 2))))
          (v := source.germ.coreRoot qz.1) (Finset.mem_univ i))]
    apply Finset.analyticAt_fun_prod
    intro j _
    exact (hroot i).sub (hroot j)
  have hrawWeight (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qz : ℝ × SourceState r ↦
        twoRestartPhaseCoefficientRawWeight source qz.1
          (coefficient qz).1
          (generalMonicPolynomial r (coefficient qz).2) i) p := by
    unfold twoRestartPhaseCoefficientRawWeight
    apply ((hroot i).sub ha).div ((hpolyEval i).mul (hdelta i))
    change (generalMonicPolynomial r (coefficient p).2).eval
          (source.germ.coreRoot p.1 i) *
        (scalarHopfDelta source.germ.coreRoot p.1).derivative.eval
          (source.germ.coreRoot p.1 i) ≠ 0
    rw [hcoefficientBase]
    have heval := hbaseLocal.incoming_eval_ne i
    rw [hinverseBase] at heval
    exact mul_ne_zero heval
      (source.core_delta_derivative_ne_zero source.parameter_mem i)
  have hrawSum : AnalyticAt ℝ
      (fun qz : ℝ × SourceState r ↦
        ∑ i : Fin (r + 2),
          twoRestartPhaseCoefficientRawWeight source qz.1
            (coefficient qz).1
            (generalMonicPolynomial r (coefficient qz).2) i) p :=
    Finset.univ.analyticAt_fun_sum fun i _ ↦ hrawWeight i
  have erawSum : ∀ᶠ qz in nhds p,
      (∑ i : Fin (r + 2),
        twoRestartPhaseCoefficientRawWeight source qz.1
          (coefficient qz).1
          (generalMonicPolynomial r (coefficient qz).2) i) ≠ 0 := by
    apply hrawSum.continuousAt.eventually_ne
    rw [hcoefficientBase]
    have h := hbaseLocal.raw_sum_ne
    dsimp only at h
    rw [hinverseBase] at h
    simpa only [p, q₀] using h
  have hweight : AnalyticAt ℝ
      (fun qz : ℝ × SourceState r ↦
        twoRestartPhaseCoefficientChartToWeight source qz.1
          (coefficient qz)) p := by
    change AnalyticAt ℝ
      ((fun qc : TwoRestartParameterCoefficientState r ↦
        twoRestartPhaseCoefficientChartToWeight source qc.1 qc.2) ∘
          fun qz : ℝ × SourceState r ↦
            (qz.1, coefficient qz)) p
    exact (twoRestartPhaseCoefficientChartToWeight_joint_analyticAt_base
      source).comp_of_eq (hq.prod hcoefficientAnalytic) (by
        apply Prod.ext
        · rfl
        · exact hcoefficientBase)
  have hweightCoord (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qz : ℝ × SourceState r ↦
        twoRestartPhaseCoefficientChartToWeight source qz.1
          (coefficient qz) i) p := by
    let proj : (Fin (r + 2) → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    exact (proj.analyticAt _).comp hweight
  have hdet : AnalyticAt ℝ
      (fun qz : ℝ × SourceState r ↦
        (finiteMomentGram r (source.germ.coreRoot qz.1)
          (twoRestartPhaseCoefficientChartToWeight source qz.1
            (coefficient qz))).det) p :=
    analyticAt_finiteMomentGram_comp_det r
      (fun qz : ℝ × SourceState r ↦ source.germ.coreRoot qz.1)
      (fun qz ↦ twoRestartPhaseCoefficientChartToWeight source qz.1
        (coefficient qz)) hroot hweightCoord
  have edet : ∀ᶠ qz in nhds p,
      (finiteMomentGram r (source.germ.coreRoot qz.1)
        (twoRestartPhaseCoefficientChartToWeight source qz.1
          (coefficient qz))).det ≠ 0 := by
    apply hdet.continuousAt.eventually_ne
    rw [hcoefficientBase]
    have h := hbaseLocal.gram_det_ne
    dsimp only at h
    rw [hinverseBase] at h
    simpa only [p, q₀] using h
  have eeval : ∀ᶠ qz in nhds p, ∀ i : Fin (r + 2),
      (generalMonicPolynomial r (coefficient qz).2).eval
        (source.germ.coreRoot qz.1 i) ≠ 0 := by
    rw [eventually_all]
    intro i
    apply (hpolyEval i).continuousAt.eventually_ne
    rw [hcoefficientBase]
    have h := hbaseLocal.incoming_eval_ne i
    rw [hinverseBase] at h
    simpa only [p, q₀] using h
  change ∀ᶠ qz in nhds p, _
  filter_upwards [htarget, eremaining, eeval, erawSum, edet] with
      qz htarget hremaining heval hraw hdet
  exact
    { phase_target := htarget
      remaining_ne := hremaining
      incoming_eval_ne := heval
      raw_sum_ne := hraw
      gram_det_ne := hdet }

set_option maxHeartbeats 2400000 in
/-- The complete current encoder/decoder regularity package holds on a
punctured real-scale neighborhood of the retained equilibrium. -/
theorem twoRestartCurrentRegularData_eventually_realScaled
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    ∀ᶠ x in nhds
        ((configuration.source.parameter,
          configuration.source.germ.equilibrium
            configuration.source.restart_ge_two
            configuration.source.parameter), 0),
      x.2 ≠ 0 →
        x.1.1 ∈ configuration.source.parameterDomain ∧
        (∀ g : Fin 2, 0 < configuration.source.germ.amplitude x.1.1 g) ∧
        TwoRestartCurrentInputRegularData configuration.source
          configuration.phase_coprime x.1.1
          (twoRestartCurrentRealPhysicalScaleState
            configuration.source x.1.1 x.2 x.1.2) ∧
        TwoRestartCurrentOutputRegularData configuration.source
          configuration.phase_coprime x.1.1
          (twoRestartCurrentRealScaledReturnedWeight configuration x) := by
  let source := configuration.source
  let z₀ := source.germ.equilibrium source.restart_ge_two source.parameter
  let p : ScaledPoint r := ((source.parameter, z₀), 0)
  have hqAnalytic : AnalyticAt ℝ (fun x : ScaledPoint r ↦ x.1.1) p :=
    analyticAt_fst.comp analyticAt_fst
  have eqDomain : ∀ᶠ x in nhds p, x.1.1 ∈ source.parameterDomain :=
    hqAnalytic.continuousAt.eventually source.parameterDomain_mem_nhds
  have eAmplitude : ∀ᶠ x in nhds p, ∀ g : Fin 2,
      0 < source.germ.amplitude x.1.1 g := by
    rw [eventually_all]
    intro g
    have ha : AnalyticAt ℝ
        (fun x : ScaledPoint r ↦ source.germ.amplitude x.1.1 g) p := by
      change AnalyticAt ℝ
        ((fun q ↦ source.germ.amplitude q g) ∘
          fun x : ScaledPoint r ↦ x.1.1) p
      exact (source.amplitude_analyticAt g).comp
        (f := fun x : ScaledPoint r ↦ x.1.1) hqAnalytic
    exact ha.continuousAt.eventually
      (Ioi_mem_nhds (source.amplitude_pos g))
  have eInput : ∀ᶠ x in nhds p,
      TwoRestartCurrentInputRegularData source
        configuration.phase_coprime x.1.1
        (twoRestartCurrentRealPhysicalScaleState
          source x.1.1 x.2 x.1.2) := by
    have hscale :=
      twoRestartCurrentRealPhysicalScaleJoint_analyticAt_base source
    have hregular :=
      twoRestartCurrentInputRegularData_eventually configuration
    change ∀ᶠ x in nhds p,
      TwoRestartCurrentInputRegularData source
        configuration.phase_coprime
        (twoRestartCurrentRealPhysicalScaleJoint source x).1
        (twoRestartCurrentRealPhysicalScaleJoint source x).2
    have hscale' : ContinuousAt
        (twoRestartCurrentRealPhysicalScaleJoint source) p := by
      simpa only [p, z₀, source] using hscale.continuousAt
    have hregular' : ∀ᶠ qz in nhds
        (twoRestartCurrentRealPhysicalScaleJoint source p),
        TwoRestartCurrentInputRegularData source
          configuration.phase_coprime qz.1 qz.2 := by
      rw [show twoRestartCurrentRealPhysicalScaleJoint source p =
          (source.parameter, z₀) by
        simpa only [p, z₀] using
          twoRestartCurrentRealPhysicalScaleJoint_base source]
      simpa only [source, z₀] using hregular
    exact hscale'.eventually hregular'
  have hreturned :=
    twoRestartCurrentRealScaledReturnedWeight_analyticAt_base configuration
  have hpair : AnalyticAt ℝ
      (fun x : ScaledPoint r ↦
        (x.1.1,
          twoRestartCurrentRealScaledReturnedWeight configuration x)) p :=
    hqAnalytic.prod (by simpa only [p, z₀, source] using hreturned)
  have epairBase :
      (p.1.1,
        twoRestartCurrentRealScaledReturnedWeight configuration p) =
        (source.parameter, twoRestartEmbeddedPhasePWeight source) := by
    apply Prod.ext
    · rfl
    · simpa only [p, z₀, source] using
        twoRestartCurrentRealScaledReturnedWeight_base configuration
  have eOutputCore : ∀ᶠ x in nhds p,
      TwoRestartCurrentOutputCoreRegularData source
        configuration.phase_coprime x.1.1
        (twoRestartCurrentRealScaledReturnedWeight configuration x) := by
    have hregular :=
      twoRestartCurrentOutputCoreRegularData_eventually configuration
    exact hpair.continuousAt.eventually (epairBase ▸ hregular)
  have ePosSum :=
    twoRestartCurrentRealScaledReturnedWeight_pos_sum_eventually
      configuration
  change ∀ᶠ x in nhds p, _
  filter_upwards [eqDomain, eAmplitude, eInput, eOutputCore, ePosSum] with
      x hxq hxamp hxinput hxcore hxreturned
  intro ht
  refine ⟨hxq, hxamp, hxinput, ?_⟩
  have hpos := (hxreturned ht).1
  have hsum := (hxreturned ht).2
  exact
    { hxcore with
      weight_sum := hsum
      decoded_external_pos := fun g ↦ by
        rw [twoRestartCurrentIntrinsicWeightToChart_external]
        exact hpos (twoRestartCurrentExternalWeightIndex g) }

end

end ProofProject
