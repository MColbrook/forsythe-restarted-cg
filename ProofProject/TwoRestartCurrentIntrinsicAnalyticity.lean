module

public import ProofProject.TwoRestartConcretePhysicalReturn
public import ProofProject.SpectralEmbeddedFixedFace
public import ProofProject.GeneralSquaredWeightJointAnalyticity

@[expose] public section


/-!
# Analyticity of the current intrinsic return

This module supplies the analytic fixed-sheet bridge for the concrete physical return. All maps below are the nonlinear factor chart and
normalized two-block squared-weight dynamics.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

/-! ## Finite spectral reindexing -/

theorem finiteMomentGram_comp_equiv
    {r : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (lam w : κ → ℝ) :
    finiteMomentGram r (lam ∘ e) (w ∘ e) = finiteMomentGram r lam w := by
  apply Matrix.ext
  intro j k
  unfold finiteMomentGram
  exact e.sum_comp
    (fun i ↦ w i * lam i ^ ((j : ℕ) + (k : ℕ)))

theorem generalMonicMomentTail_comp_equiv
    {r : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (lam w : κ → ℝ) :
    generalMonicMomentTail r (lam ∘ e) (w ∘ e) =
      generalMonicMomentTail r lam w := by
  funext j
  unfold generalMonicMomentTail
  exact e.sum_comp (fun i ↦ w i * lam i ^ (r + (j : ℕ)))

theorem canonicalMonicPolynomial_comp_equiv
    {r : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (lam w : κ → ℝ) :
    canonicalMonicPolynomial r (lam ∘ e) (w ∘ e) =
      canonicalMonicPolynomial r lam w := by
  unfold canonicalMonicPolynomial generalMonicCoefficients
  rw [finiteMomentGram_comp_equiv e, generalMonicMomentTail_comp_equiv e]

theorem canonicalResidualPolynomial_comp_equiv
    {r : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (lam w : κ → ℝ) :
    canonicalResidualPolynomial r (lam ∘ e) (w ∘ e) =
      canonicalResidualPolynomial r lam w := by
  unfold canonicalResidualPolynomial
  rw [canonicalMonicPolynomial_comp_equiv e]

theorem canonicalResidualEnergy_comp_equiv
    {r : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (lam w : κ → ℝ) :
    canonicalResidualEnergy r (lam ∘ e) (w ∘ e) =
      canonicalResidualEnergy r lam w := by
  unfold canonicalResidualEnergy
  rw [canonicalResidualPolynomial_comp_equiv e]
  exact e.sum_comp (fun i ↦
    w i * (canonicalResidualPolynomial r lam w).eval (lam i) ^ 2)

theorem generalSquaredWeightMap_comp_equiv
    {r : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (lam w : κ → ℝ) :
    generalSquaredWeightMap r (lam ∘ e) (w ∘ e) =
      generalSquaredWeightMap r lam w ∘ e := by
  funext i
  unfold generalSquaredWeightMap
  rw [canonicalResidualPolynomial_comp_equiv e,
    canonicalResidualEnergy_comp_equiv e]
  rfl

/-- The retained `P` phase embedded in the specified full-weight indexing. -/
def twoRestartEmbeddedPhasePWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    Fin (r + 4) → ℝ :=
  source.coreFaceWeight
      (twoRestartPhasePWeight source source.parameter
        (source.germ.recovery source.parameter)) ∘
    twoRestartWeightIndexEquiv r

/-- The retained `Q` phase embedded in the specified full-weight indexing. -/
def twoRestartEmbeddedPhaseQWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    Fin (r + 4) → ℝ :=
  source.coreFaceWeight
      (scalarHopfPhaseWeightQ source.P source.germ.coreRoot source.parameter
        (source.germ.recovery source.parameter)) ∘
    twoRestartWeightIndexEquiv r

@[simp] theorem twoRestartEmbeddedPhasePWeight_uncast
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    twoRestartEmbeddedPhasePWeight source ∘
        (twoRestartWeightIndexEquiv r).symm =
      source.coreFaceWeight
        (twoRestartPhasePWeight source source.parameter
          (source.germ.recovery source.parameter)) := by
  funext i
  simp [twoRestartEmbeddedPhasePWeight]

@[simp] theorem twoRestartEmbeddedPhaseQWeight_uncast
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    twoRestartEmbeddedPhaseQWeight source ∘
        (twoRestartWeightIndexEquiv r).symm =
      source.coreFaceWeight
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot source.parameter
          (source.germ.recovery source.parameter)) := by
  funext i
  simp [twoRestartEmbeddedPhaseQWeight]

theorem twoRestartCanonicalMonicPolynomial_embeddedPhaseP
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    canonicalMonicPolynomial r source.spectrum
        (twoRestartEmbeddedPhasePWeight source) =
      source.P source.parameter := by
  rw [show source.spectrum = source.uncastSpectrum ∘
      twoRestartWeightIndexEquiv r by rfl,
    twoRestartEmbeddedPhasePWeight,
    canonicalMonicPolynomial_comp_equiv]
  simp only [SpectralElevatableHopfConfiguration.uncastSpectrum,
    SpectralElevatableHopfConfiguration.coreFaceWeight]
  rw [canonicalMonicPolynomial_appendZeroWeight]
  let phase := source.positiveScalarPhaseAtParameter
  have hroot : phase.factor.coreRoot phase.degree_ge_two =
      source.germ.coreRoot source.parameter := by
    funext i
    exact source.scalarFactor_coreRoot i
  have hweight :
      phase.factor.phaseWeightP phase.degree_ge_two phase.recovery =
        twoRestartPhasePWeight source source.parameter
          (source.germ.recovery source.parameter) := by
    funext i
    exact source.scalarFactor_phaseWeightP i
  have hcanonical := phase.P_eq_canonicalMonicPolynomial
  change source.P source.parameter = canonicalMonicPolynomial r
      (phase.factor.coreRoot phase.degree_ge_two)
      (phase.factor.phaseWeightP phase.degree_ge_two phase.recovery) at hcanonical
  rw [hroot, hweight] at hcanonical
  exact hcanonical.symm

theorem twoRestartCanonicalMonicPolynomial_embeddedPhaseQ
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    canonicalMonicPolynomial r source.spectrum
        (twoRestartEmbeddedPhaseQWeight source) =
      source.Q source.parameter := by
  rw [show source.spectrum = source.uncastSpectrum ∘
      twoRestartWeightIndexEquiv r by rfl,
    twoRestartEmbeddedPhaseQWeight,
    canonicalMonicPolynomial_comp_equiv]
  simp only [SpectralElevatableHopfConfiguration.uncastSpectrum,
    SpectralElevatableHopfConfiguration.coreFaceWeight]
  rw [canonicalMonicPolynomial_appendZeroWeight]
  let phase := source.positiveScalarPhaseAtParameter
  have hroot : phase.factor.coreRoot phase.degree_ge_two =
      source.germ.coreRoot source.parameter := by
    funext i
    exact source.scalarFactor_coreRoot i
  have hweight :
      phase.factor.phaseWeightQ phase.degree_ge_two phase.recovery =
        scalarHopfPhaseWeightQ source.P source.germ.coreRoot source.parameter
          (source.germ.recovery source.parameter) := by
    funext i
    exact source.scalarFactor_phaseWeightQ i
  have hcanonical := phase.Q_eq_canonicalMonicPolynomial
  change source.Q source.parameter = canonicalMonicPolynomial r
      (phase.factor.coreRoot phase.degree_ge_two)
      (phase.factor.phaseWeightQ phase.degree_ge_two phase.recovery) at hcanonical
  rw [hroot, hweight] at hcanonical
  exact hcanonical.symm

theorem twoRestartEmbeddedPhaseP_momentGram_det_ne_zero
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    (finiteMomentGram r source.spectrum
      (twoRestartEmbeddedPhasePWeight source)).det ≠ 0 := by
  rw [show source.spectrum = source.uncastSpectrum ∘
      twoRestartWeightIndexEquiv r by rfl,
    twoRestartEmbeddedPhasePWeight,
    finiteMomentGram_comp_equiv]
  simp only [SpectralElevatableHopfConfiguration.uncastSpectrum,
    SpectralElevatableHopfConfiguration.coreFaceWeight]
  rw [finiteMomentGram_appendZeroWeight]
  apply finiteMomentGram_det_ne_zero_of_positive_subsystem
    (source.germ.coreRoot source.parameter)
    (twoRestartPhasePWeight source source.parameter
      (source.germ.recovery source.parameter))
    (Fin.castAdd 2)
  · exact (source.coreRoot_injective_on source.parameter
      source.parameter_mem).comp (Fin.castAdd_injective r 2)
  · exact fun i ↦ (source.phaseP_pos i).le
  · exact fun i ↦ source.phaseP_pos _

theorem twoRestartEmbeddedPhaseQ_momentGram_det_ne_zero
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    (finiteMomentGram r source.spectrum
      (twoRestartEmbeddedPhaseQWeight source)).det ≠ 0 := by
  rw [show source.spectrum = source.uncastSpectrum ∘
      twoRestartWeightIndexEquiv r by rfl,
    twoRestartEmbeddedPhaseQWeight,
    finiteMomentGram_comp_equiv]
  simp only [SpectralElevatableHopfConfiguration.uncastSpectrum,
    SpectralElevatableHopfConfiguration.coreFaceWeight]
  rw [finiteMomentGram_appendZeroWeight]
  apply finiteMomentGram_det_ne_zero_of_positive_subsystem
    (source.germ.coreRoot source.parameter)
    (scalarHopfPhaseWeightQ source.P source.germ.coreRoot source.parameter
      (source.germ.recovery source.parameter))
    (Fin.castAdd 2)
  · exact (source.coreRoot_injective_on source.parameter
      source.parameter_mem).comp (Fin.castAdd_injective r 2)
  · exact fun i ↦ (source.phaseQ_pos i).le
  · exact fun i ↦ source.phaseQ_pos _

theorem twoRestartSquaredWeightMap_embeddedPhaseP
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hPzero : (source.P source.parameter).eval 0 ≠ 0) :
    generalSquaredWeightMap r source.spectrum
        (twoRestartEmbeddedPhasePWeight source) =
      twoRestartEmbeddedPhaseQWeight source := by
  rw [show source.spectrum = source.uncastSpectrum ∘
      twoRestartWeightIndexEquiv r by rfl,
    twoRestartEmbeddedPhasePWeight,
    generalSquaredWeightMap_comp_equiv,
    source.generalSquaredWeightMap_coreFace]
  let phase := source.positiveScalarPhaseAtParameter
  have hroot : phase.factor.coreRoot phase.degree_ge_two =
      source.germ.coreRoot source.parameter := by
    funext i
    exact source.scalarFactor_coreRoot i
  have hP : phase.factor.phaseWeightP phase.degree_ge_two phase.recovery =
      twoRestartPhasePWeight source source.parameter
        (source.germ.recovery source.parameter) := by
    funext i
    exact source.scalarFactor_phaseWeightP i
  have hQ : phase.factor.phaseWeightQ phase.degree_ge_two phase.recovery =
      scalarHopfPhaseWeightQ source.P source.germ.coreRoot source.parameter
        (source.germ.recovery source.parameter) := by
    funext i
    exact source.scalarFactor_phaseWeightQ i
  have hzero : phase.factor.P.eval 0 ≠ 0 := by
    simpa [phase,
      SpectralElevatableHopfConfiguration.positiveScalarPhaseAtParameter,
      SpectralElevatableHopfConfiguration.scalarFactorAtParameter]
      using hPzero
  have hmap := phase.squaredWeightMap_phaseP hzero
  rw [hroot, hP, hQ] at hmap
  rw [hmap]
  rfl

theorem twoRestartSquaredWeightMap_embeddedPhaseQ
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hQzero : (source.Q source.parameter).eval 0 ≠ 0) :
    generalSquaredWeightMap r source.spectrum
        (twoRestartEmbeddedPhaseQWeight source) =
      twoRestartEmbeddedPhasePWeight source := by
  rw [show source.spectrum = source.uncastSpectrum ∘
      twoRestartWeightIndexEquiv r by rfl,
    twoRestartEmbeddedPhaseQWeight,
    generalSquaredWeightMap_comp_equiv,
    source.generalSquaredWeightMap_coreFace]
  let phase := source.positiveScalarPhaseAtParameter
  have hroot : phase.factor.coreRoot phase.degree_ge_two =
      source.germ.coreRoot source.parameter := by
    funext i
    exact source.scalarFactor_coreRoot i
  have hP : phase.factor.phaseWeightP phase.degree_ge_two phase.recovery =
      twoRestartPhasePWeight source source.parameter
        (source.germ.recovery source.parameter) := by
    funext i
    exact source.scalarFactor_phaseWeightP i
  have hQ : phase.factor.phaseWeightQ phase.degree_ge_two phase.recovery =
      scalarHopfPhaseWeightQ source.P source.germ.coreRoot source.parameter
        (source.germ.recovery source.parameter) := by
    funext i
    exact source.scalarFactor_phaseWeightQ i
  have hzero : phase.factor.Q.eval 0 ≠ 0 := by
    simpa [phase,
      SpectralElevatableHopfConfiguration.positiveScalarPhaseAtParameter,
      SpectralElevatableHopfConfiguration.scalarFactorAtParameter]
      using hQzero
  have hmap := phase.squaredWeightMap_phaseQ hzero
  rw [hroot, hP, hQ] at hmap
  rw [hmap]
  rfl

theorem twoRestartEmbeddedPhaseP_residualEnergy_ne_zero
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hPzero : (source.P source.parameter).eval 0 ≠ 0) :
    canonicalResidualEnergy r source.spectrum
      (twoRestartEmbeddedPhasePWeight source) ≠ 0 := by
  intro henergy
  have hmap := twoRestartSquaredWeightMap_embeddedPhaseP source hPzero
  have hzeroMap : generalSquaredWeightMap r source.spectrum
      (twoRestartEmbeddedPhasePWeight source) = 0 := by
    funext i
    simp [generalSquaredWeightMap, henergy]
  rw [hzeroMap] at hmap
  have hcoord := congrFun hmap
    (spectralCoreSpectrumIndex (0 : Fin (r + 2)))
  have hpos := source.phaseQ_pos (0 : Fin (r + 2))
  simp [twoRestartEmbeddedPhaseQWeight,
    spectralCoreSpectrumIndex, twoRestartWeightIndexEquiv,
    SpectralElevatableHopfConfiguration.coreFaceWeight,
    appendZeroWeight] at hcoord
  linarith

theorem twoRestartEmbeddedPhaseQ_residualEnergy_ne_zero
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hQzero : (source.Q source.parameter).eval 0 ≠ 0) :
    canonicalResidualEnergy r source.spectrum
      (twoRestartEmbeddedPhaseQWeight source) ≠ 0 := by
  intro henergy
  have hmap := twoRestartSquaredWeightMap_embeddedPhaseQ source hQzero
  have hzeroMap : generalSquaredWeightMap r source.spectrum
      (twoRestartEmbeddedPhaseQWeight source) = 0 := by
    funext i
    simp [generalSquaredWeightMap, henergy]
  rw [hzeroMap] at hmap
  have hcoord := congrFun hmap
    (spectralCoreSpectrumIndex (0 : Fin (r + 2)))
  have hpos := source.phaseP_pos (0 : Fin (r + 2))
  simp [twoRestartEmbeddedPhasePWeight,
    spectralCoreSpectrumIndex, twoRestartWeightIndexEquiv,
    SpectralElevatableHopfConfiguration.coreFaceWeight,
    appendZeroWeight, twoRestartPhasePWeight] at hcoord
  linarith

theorem SpectralElevatableHopfConfiguration.spectrumAt_coord_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (i : Fin (r + 4)) :
    AnalyticAt ℝ (fun q ↦ source.spectrumAt q i) source.parameter := by
  let k : Fin ((r + 2) + 2) := Fin.cast (by omega) i
  change AnalyticAt ℝ
    (fun q ↦ Fin.append (source.germ.coreRoot q)
      (source.germ.externalRoot q) k) source.parameter
  refine Fin.addCases (motive := fun k ↦ AnalyticAt ℝ
    (fun q ↦ Fin.append (source.germ.coreRoot q)
      (source.germ.externalRoot q) k) source.parameter) ?_ ?_ k
  · intro j
    simpa using source.coreRoot_analyticAt j
  · intro g
    simpa using source.externalRoot_analyticAt g

/-- The two-block squared-weight map is jointly analytic at the
retained full-spectrum `P` phase. -/
theorem twoRestartExactSquaredWeightReturn_joint_analyticAt_phaseP
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    AnalyticAt ℝ
      (fun qw : ℝ × (Fin (r + 4) → ℝ) ↦
        spectralExactSquaredWeightReturn
          configuration.source qw.1 qw.2)
      (configuration.source.parameter,
        twoRestartEmbeddedPhasePWeight configuration.source) := by
  let source := configuration.source
  let wP := twoRestartEmbeddedPhasePWeight source
  let wQ := twoRestartEmbeddedPhaseQWeight source
  let p : ℝ × (Fin (r + 4) → ℝ) := (source.parameter, wP)
  have hq : AnalyticAt ℝ
      (fun qw : ℝ × (Fin (r + 4) → ℝ) ↦ qw.1) p := analyticAt_fst
  have hlam (i : Fin (r + 4)) : AnalyticAt ℝ
      (fun qw : ℝ × (Fin (r + 4) → ℝ) ↦
        source.spectrumAt qw.1 i) p := by
    change AnalyticAt ℝ
      ((fun q ↦ source.spectrumAt q i) ∘
        fun qw : ℝ × (Fin (r + 4) → ℝ) ↦ qw.1) p
    exact (source.spectrumAt_coord_analyticAt i).comp
      (f := fun qw : ℝ × (Fin (r + 4) → ℝ) ↦ qw.1) hq
  have hw (i : Fin (r + 4)) : AnalyticAt ℝ
      (fun qw : ℝ × (Fin (r + 4) → ℝ) ↦ qw.2 i) p := by
    let proj : (Fin (r + 4) → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ Prod.snd) p
    exact (proj.analyticAt _).comp analyticAt_snd
  have hdet : (finiteMomentGram r (source.spectrumAt p.1) p.2).det ≠ 0 := by
    simpa only [p, wP, source.spectrumAt_parameter] using
      twoRestartEmbeddedPhaseP_momentGram_det_ne_zero source
  have hzero :
      (canonicalMonicPolynomial r (source.spectrumAt p.1) p.2).eval 0 ≠ 0 := by
    rw [show source.spectrumAt p.1 = source.spectrum by rfl,
      show p.2 = wP by rfl,
      twoRestartCanonicalMonicPolynomial_embeddedPhaseP]
    exact configuration.P_eval_zero_ne
  have henergy : canonicalResidualEnergy r
      (source.spectrumAt p.1) p.2 ≠ 0 := by
    simpa only [p, wP, source.spectrumAt_parameter] using
      twoRestartEmbeddedPhaseP_residualEnergy_ne_zero source
        configuration.P_eval_zero_ne
  have hmap : generalSquaredWeightMap r (source.spectrumAt p.1) p.2 = wQ := by
    simpa only [p, wP, source.spectrumAt_parameter] using
      twoRestartSquaredWeightMap_embeddedPhaseP source
        configuration.P_eval_zero_ne
  have hdetNext : (finiteMomentGram r (source.spectrumAt p.1)
      (generalSquaredWeightMap r (source.spectrumAt p.1) p.2)).det ≠ 0 := by
    rw [hmap, show source.spectrumAt p.1 = source.spectrum by rfl]
    exact twoRestartEmbeddedPhaseQ_momentGram_det_ne_zero source
  have hzeroNext :
      (canonicalMonicPolynomial r (source.spectrumAt p.1)
        (generalSquaredWeightMap r (source.spectrumAt p.1) p.2)).eval 0 ≠ 0 := by
    rw [hmap, show source.spectrumAt p.1 = source.spectrum by rfl,
      twoRestartCanonicalMonicPolynomial_embeddedPhaseQ]
    exact configuration.Q_eval_zero_ne
  have henergyNext : canonicalResidualEnergy r (source.spectrumAt p.1)
      (generalSquaredWeightMap r (source.spectrumAt p.1) p.2) ≠ 0 := by
    rw [hmap, show source.spectrumAt p.1 = source.spectrum by rfl]
    exact twoRestartEmbeddedPhaseQ_residualEnergy_ne_zero source
      configuration.Q_eval_zero_ne
  change AnalyticAt ℝ
    (fun qw : ℝ × (Fin (r + 4) → ℝ) ↦
      generalSquaredWeightMap r (source.spectrumAt qw.1)
        (generalSquaredWeightMap r (source.spectrumAt qw.1) qw.2)) p
  exact analyticAt_generalSquaredWeightReturn_comp r
    (fun qw : ℝ × (Fin (r + 4) → ℝ) ↦ source.spectrumAt qw.1)
    (fun qw ↦ qw.2) hlam hw hdet hzero henergy hdetNext hzeroNext henergyNext

/-- The retained embedded `P` phase is an exact fixed point of the two-block full-spectrum return. -/
theorem twoRestartExactSquaredWeightReturn_phaseP
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    spectralExactSquaredWeightReturn configuration.source
        configuration.source.parameter
        (twoRestartEmbeddedPhasePWeight configuration.source) =
      twoRestartEmbeddedPhasePWeight configuration.source := by
  unfold spectralExactSquaredWeightReturn
  rw [configuration.source.spectrumAt_parameter,
    twoRestartSquaredWeightMap_embeddedPhaseP
      configuration.source configuration.P_eval_zero_ne,
    twoRestartSquaredWeightMap_embeddedPhaseQ
      configuration.source configuration.Q_eval_zero_ne]

/-- The current nonlinear scalar encoder sends the retained equilibrium to
the embedded positive `P` phase. -/
theorem twoRestartCurrentIntrinsicChartToWeight_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter)) :
    twoRestartCurrentIntrinsicChartToWeight source hcoprime
        source.parameter
        (source.germ.equilibrium source.restart_ge_two source.parameter) =
      twoRestartEmbeddedPhasePWeight source := by
  let q₀ := source.parameter
  let a₀ := source.germ.recovery q₀
  let z₀ := source.germ.equilibrium source.restart_ge_two q₀
  let c₀ := twoRestartPhaseCoefficientBase source q₀ a₀
  let y₀ := twoRestartPhaseIntrinsicBase source q₀ a₀
  have hdetQ := twoRestartPhasePartner_base_det_ne_zero source
  have hmap : twoRestartPhaseCoordinateMap source q₀ c₀ = y₀ := by
    simpa only [q₀, a₀, c₀, y₀] using
      twoRestartPhaseCoordinateMap_base source source.parameter_mem a₀
        hdetQ
  have hinverse :
      twoRestartCurrentPhaseCoordinateInverse source hcoprime q₀ y₀ =
        c₀ := by
    rw [← hmap]
    simpa only [q₀, a₀, c₀] using
      twoRestartCurrentPhaseCoordinateInverse_apply_map_base
        source hcoprime
  have hcore :
      twoRestartCurrentIntrinsicCoreChartToWeight source hcoprime q₀ y₀ =
        twoRestartPhasePWeight source q₀ a₀ := by
    change twoRestartPhaseCoefficientChartToWeight source q₀
        (twoRestartCurrentPhaseCoordinateInverse
          source hcoprime q₀ y₀) = _
    rw [hinverse]
    exact twoRestartPhaseCoefficientChartToWeight_base
      source source.parameter_mem a₀
  have hy : twoRestartCurrentScalarToRawPhase source q₀ z₀ = y₀ := by
    simpa only [q₀, a₀, z₀, y₀] using
      twoRestartCurrentScalarToRawPhase_equilibrium source q₀
  funext i
  change twoRestartCurrentIntrinsicChartToUncastWeight
      source hcoprime q₀ z₀ (twoRestartWeightIndexEquiv r i) =
    source.coreFaceWeight
      (twoRestartPhasePWeight source q₀ a₀)
      (twoRestartWeightIndexEquiv r i)
  rw [twoRestartCurrentIntrinsicChartToUncastWeight, hy, hcore]
  simp [twoRestartPhysicalRemainingMass, z₀,
    ScalarHopfLeadingGerm.equilibrium,
    SpectralElevatableHopfConfiguration.coreFaceWeight, appendZeroWeight]
  rfl

end

end ProofProject
