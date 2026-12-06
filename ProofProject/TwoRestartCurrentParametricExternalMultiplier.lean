module

public import ProofProject.TwoRestartCurrentPuncturedRegularTube

@[expose] public section


/-!
# The arbitrary-restart current external multiplier

The two-block squared-weight return is divisible coordinatewise by
the incoming weight. Writing the quotient with normalized residual
polynomials, rather than dividing by the incoming coordinate, extends the
external cocycle analytically across the zero-external fixed sheet.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

local notation "SourceState" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))
local notation "SourceWeight" => (fun r : ℕ ↦ (Fin (r + 4) → ℝ))

/-! ## A degree-uniform two-block coordinate quotient -/

/-- The coordinate multiplier in two successive normalized residual blocks.
This expression remains meaningful when the incoming coordinate itself is
zero. -/
def twoRestartNormalizedTwoStepMultiplier
    {ι : Type*} [Fintype ι] (r : ℕ) (lam w : ι → ℝ) (i : ι) : ℝ :=
  let first := generalSquaredWeightMap r lam w
  (canonicalResidualPolynomial r lam w).eval (lam i) ^ 2 /
      canonicalResidualEnergy r lam w *
    ((canonicalResidualPolynomial r lam first).eval (lam i) ^ 2 /
      canonicalResidualEnergy r lam first)

/-- Exact coordinate divisibility of the normalized two-block map.
No regularity assumption is needed for this algebraic identity. -/
theorem generalSquaredWeightMap_twice_coordinate_factor_uniform
    {ι : Type*} [Fintype ι] (r : ℕ) (lam w : ι → ℝ) (i : ι) :
    generalSquaredWeightMap r lam
        (generalSquaredWeightMap r lam w) i =
      w i * twoRestartNormalizedTwoStepMultiplier r lam w i := by
  rw [show generalSquaredWeightMap r lam
      (generalSquaredWeightMap r lam w) i =
        generalSquaredWeightMap r lam w i *
            (canonicalResidualPolynomial r lam
              (generalSquaredWeightMap r lam w)).eval (lam i) ^ 2 /
          canonicalResidualEnergy r lam
            (generalSquaredWeightMap r lam w) by rfl]
  rw [show generalSquaredWeightMap r lam w i =
      w i * (canonicalResidualPolynomial r lam w).eval (lam i) ^ 2 /
        canonicalResidualEnergy r lam w by rfl]
  unfold twoRestartNormalizedTwoStepMultiplier
  ring

/-- A fixed two-block weight and equality of the signed residual products at
two nodes force the analytically extended multiplier at those nodes to be
one.  This is the abstract normalization argument used on the moving fixed
sheet. -/
theorem twoRestartNormalizedTwoStepMultiplier_eq_one_of_fixed
    {ι : Type*} [Fintype ι] (r : ℕ) (lam w : ι → ℝ) (i j : ι)
    (hfixed : generalSquaredWeightMap r lam
      (generalSquaredWeightMap r lam w) = w)
    (hwj : w j ≠ 0)
    (hproduct :
      (canonicalResidualPolynomial r lam w).eval (lam i) *
          (canonicalResidualPolynomial r lam
            (generalSquaredWeightMap r lam w)).eval (lam i) =
        -((canonicalResidualPolynomial r lam w).eval (lam j) *
          (canonicalResidualPolynomial r lam
            (generalSquaredWeightMap r lam w)).eval (lam j))) :
    twoRestartNormalizedTwoStepMultiplier r lam w i = 1 := by
  have hfactor := generalSquaredWeightMap_twice_coordinate_factor_uniform
    r lam w j
  have hmultJ : twoRestartNormalizedTwoStepMultiplier r lam w j = 1 := by
    have hcancel : w j *
        twoRestartNormalizedTwoStepMultiplier r lam w j = w j * 1 := by
      rw [← hfactor, hfixed]
      simp
    exact mul_left_cancel₀ hwj hcancel
  have hsquare :
      (canonicalResidualPolynomial r lam w).eval (lam i) ^ 2 *
          (canonicalResidualPolynomial r lam
            (generalSquaredWeightMap r lam w)).eval (lam i) ^ 2 =
        (canonicalResidualPolynomial r lam w).eval (lam j) ^ 2 *
          (canonicalResidualPolynomial r lam
            (generalSquaredWeightMap r lam w)).eval (lam j) ^ 2 := by
    calc
      _ = ((canonicalResidualPolynomial r lam w).eval (lam i) *
          (canonicalResidualPolynomial r lam
            (generalSquaredWeightMap r lam w)).eval (lam i)) ^ 2 := by ring
      _ = (-((canonicalResidualPolynomial r lam w).eval (lam j) *
          (canonicalResidualPolynomial r lam
            (generalSquaredWeightMap r lam w)).eval (lam j))) ^ 2 := by
        rw [hproduct]
      _ = _ := by ring
  have heq : twoRestartNormalizedTwoStepMultiplier r lam w i =
      twoRestartNormalizedTwoStepMultiplier r lam w j := by
    simp only [twoRestartNormalizedTwoStepMultiplier]
    calc
      _ = ((canonicalResidualPolynomial r lam w).eval (lam i) ^ 2 *
            (canonicalResidualPolynomial r lam
              (generalSquaredWeightMap r lam w)).eval (lam i) ^ 2) /
          (canonicalResidualEnergy r lam w *
            canonicalResidualEnergy r lam
              (generalSquaredWeightMap r lam w)) := by ring
      _ = ((canonicalResidualPolynomial r lam w).eval (lam j) ^ 2 *
            (canonicalResidualPolynomial r lam
              (generalSquaredWeightMap r lam w)).eval (lam j) ^ 2) /
          (canonicalResidualEnergy r lam w *
            canonicalResidualEnergy r lam
              (generalSquaredWeightMap r lam w)) := by rw [hsquare]
      _ = _ := by ring
  rw [heq, hmultJ]

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joint analyticity of the degree-uniform two-block coordinate multiplier
under analytic node and weight parameterizations. -/
theorem twoRestartNormalizedTwoStepMultiplier_analyticAt_comp
    (r : ℕ) (lam w : E → ι → ℝ) (i : ι) {x : E}
    (hlam : ∀ j, AnalyticAt ℝ (fun y ↦ lam y j) x)
    (hw : ∀ j, AnalyticAt ℝ (fun y ↦ w y j) x)
    (hdet : (finiteMomentGram r (lam x) (w x)).det ≠ 0)
    (hzero : (canonicalMonicPolynomial r (lam x) (w x)).eval 0 ≠ 0)
    (henergy : canonicalResidualEnergy r (lam x) (w x) ≠ 0)
    (hdetFirst : (finiteMomentGram r (lam x)
      (generalSquaredWeightMap r (lam x) (w x))).det ≠ 0)
    (hzeroFirst : (canonicalMonicPolynomial r (lam x)
      (generalSquaredWeightMap r (lam x) (w x))).eval 0 ≠ 0)
    (henergyFirst : canonicalResidualEnergy r (lam x)
      (generalSquaredWeightMap r (lam x) (w x)) ≠ 0) :
    AnalyticAt ℝ
      (fun y ↦ twoRestartNormalizedTwoStepMultiplier
        r (lam y) (w y) i) x := by
  let first : E → ι → ℝ := fun y ↦
    generalSquaredWeightMap r (lam y) (w y)
  have hfirst : AnalyticAt ℝ first x :=
    analyticAt_generalSquaredWeightMap_comp r lam w hlam hw
      hdet hzero henergy
  have hfirstCoord (j : ι) : AnalyticAt ℝ (fun y ↦ first y j) x := by
    let proj : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) j
    change AnalyticAt ℝ (proj ∘ first) x
    exact (proj.analyticAt _).comp hfirst
  have hP : AnalyticAt ℝ
      (fun y ↦ (canonicalResidualPolynomial r (lam y) (w y)).eval
        (lam y i)) x :=
    analyticAt_canonicalResidualPolynomial_comp_eval r lam w
      (fun y ↦ lam y i) hlam hw (hlam i) hdet hzero
  have hEP : AnalyticAt ℝ
      (fun y ↦ canonicalResidualEnergy r (lam y) (w y)) x :=
    analyticAt_canonicalResidualEnergy_comp r lam w hlam hw hdet hzero
  have hQ : AnalyticAt ℝ
      (fun y ↦ (canonicalResidualPolynomial r (lam y) (first y)).eval
        (lam y i)) x :=
    analyticAt_canonicalResidualPolynomial_comp_eval r lam first
      (fun y ↦ lam y i) hlam hfirstCoord (hlam i) hdetFirst hzeroFirst
  have hEQ : AnalyticAt ℝ
      (fun y ↦ canonicalResidualEnergy r (lam y) (first y)) x :=
    analyticAt_canonicalResidualEnergy_comp r lam first hlam hfirstCoord
      hdetFirst hzeroFirst
  change AnalyticAt ℝ
    (fun y ↦
      (canonicalResidualPolynomial r (lam y) (w y)).eval (lam y i) ^ 2 /
          canonicalResidualEnergy r (lam y) (w y) *
        ((canonicalResidualPolynomial r (lam y) (first y)).eval
            (lam y i) ^ 2 /
          canonicalResidualEnergy r (lam y) (first y))) x
  exact ((hP.pow 2).div hEP henergy).mul
    ((hQ.pow 2).div hEQ henergyFirst)

/-! ## The current-chart external quotient -/

/-- The analytic external coordinate multiplier of the concrete current
physical return. -/
def twoRestartCurrentPhysicalExternalMultiplier
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    (q : ℝ) (z : SourceState r) (g : Fin 2) : ℝ :=
  twoRestartNormalizedTwoStepMultiplier r (source.spectrumAt q)
    (twoRestartCurrentIntrinsicChartToWeight source hcoprime q z)
    (twoRestartCurrentExternalWeightIndex g)

/-- The physical external coordinate of the current return is the
incoming physical mass times the analytic multiplier. -/
theorem twoRestartCurrentIntrinsicPhysicalReturn_external_factor
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    (q : ℝ) (z : SourceState r) (g : Fin 2) :
    scalarHopfStatePhi
        (twoRestartCurrentIntrinsicPhysicalReturn
          source hcoprime q z) g =
      scalarHopfStatePhi z g *
        twoRestartCurrentPhysicalExternalMultiplier
          source hcoprime q z g := by
  rw [twoRestartCurrentIntrinsicPhysicalReturn,
    twoRestartCurrentIntrinsicWeightToChart_external,
    spectralExactSquaredWeightReturn,
    generalSquaredWeightMap_twice_coordinate_factor_uniform]
  congr 1
  unfold twoRestartCurrentIntrinsicChartToWeight
    twoRestartCurrentIntrinsicChartToUncastWeight
    twoRestartCurrentExternalWeightIndex
  simp [twoRestartPhysicalRemainingMass]

set_option maxHeartbeats 2400000 in
/-- The concrete external multiplier is jointly analytic at the retained
parameter and physical fixed sheet. -/
theorem twoRestartCurrentPhysicalExternalMultiplier_joint_analyticAt
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    (g : Fin 2) :
    AnalyticAt ℝ
      (fun qz : ℝ × SourceState r ↦
        twoRestartCurrentPhysicalExternalMultiplier
          configuration.source configuration.phase_coprime qz.1 qz.2 g)
      (configuration.source.parameter,
        configuration.source.germ.equilibrium
          configuration.source.restart_ge_two
          configuration.source.parameter) := by
  let source := configuration.source
  let z₀ := source.germ.equilibrium source.restart_ge_two source.parameter
  let wP := twoRestartEmbeddedPhasePWeight source
  let wQ := twoRestartEmbeddedPhaseQWeight source
  let p : ℝ × SourceState r := (source.parameter, z₀)
  let lam : (ℝ × SourceState r) → SourceWeight r := fun qz ↦
    source.spectrumAt qz.1
  let weight : (ℝ × SourceState r) → SourceWeight r := fun qz ↦
    twoRestartCurrentIntrinsicChartToWeight source
      configuration.phase_coprime qz.1 qz.2
  have hlam (i : Fin (r + 4)) : AnalyticAt ℝ (fun qz ↦ lam qz i) p := by
    change AnalyticAt ℝ
      ((fun q ↦ source.spectrumAt q i) ∘ Prod.fst) p
    have hs := source.spectrumAt_coord_analyticAt i
    exact hs.comp (f := fun qz : ℝ × SourceState r ↦ qz.1) analyticAt_fst
  have hweight : AnalyticAt ℝ weight p := by
    simpa only [weight, p, source, z₀] using
      twoRestartCurrentIntrinsicChartToWeight_joint_analyticAt_base
        source configuration.phase_coprime
  have hw (i : Fin (r + 4)) : AnalyticAt ℝ (fun qz ↦ weight qz i) p := by
    let proj : SourceWeight r →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ weight) p
    exact (proj.analyticAt _).comp hweight
  have hweightBase : weight p = wP := by
    simpa only [weight, p, source, z₀, wP] using
      twoRestartCurrentIntrinsicChartToWeight_base
        source configuration.phase_coprime
  have hlamBase : lam p = source.spectrum := by
    simp [lam, p]
  have hdet : (finiteMomentGram r (lam p) (weight p)).det ≠ 0 := by
    rw [hlamBase, hweightBase]
    exact twoRestartEmbeddedPhaseP_momentGram_det_ne_zero source
  have hzero : (canonicalMonicPolynomial r (lam p) (weight p)).eval 0 ≠ 0 := by
    rw [hlamBase, hweightBase,
      twoRestartCanonicalMonicPolynomial_embeddedPhaseP]
    exact configuration.P_eval_zero_ne
  have henergy : canonicalResidualEnergy r (lam p) (weight p) ≠ 0 := by
    rw [hlamBase, hweightBase]
    exact twoRestartEmbeddedPhaseP_residualEnergy_ne_zero source
      configuration.P_eval_zero_ne
  have hfirst : generalSquaredWeightMap r (lam p) (weight p) = wQ := by
    rw [hlamBase, hweightBase]
    exact twoRestartSquaredWeightMap_embeddedPhaseP source
      configuration.P_eval_zero_ne
  have hdetFirst : (finiteMomentGram r (lam p)
      (generalSquaredWeightMap r (lam p) (weight p))).det ≠ 0 := by
    rw [hfirst, hlamBase]
    exact twoRestartEmbeddedPhaseQ_momentGram_det_ne_zero source
  have hzeroFirst : (canonicalMonicPolynomial r (lam p)
      (generalSquaredWeightMap r (lam p) (weight p))).eval 0 ≠ 0 := by
    rw [hfirst, hlamBase,
      twoRestartCanonicalMonicPolynomial_embeddedPhaseQ]
    exact configuration.Q_eval_zero_ne
  have henergyFirst : canonicalResidualEnergy r (lam p)
      (generalSquaredWeightMap r (lam p) (weight p)) ≠ 0 := by
    rw [hfirst, hlamBase]
    exact twoRestartEmbeddedPhaseQ_residualEnergy_ne_zero source
      configuration.Q_eval_zero_ne
  exact twoRestartNormalizedTwoStepMultiplier_analyticAt_comp
    r lam weight (twoRestartCurrentExternalWeightIndex g)
      hlam hw hdet hzero henergy hdetFirst hzeroFirst henergyFirst

set_option maxHeartbeats 1200000 in
/-- At the retained zero-external fixed sheet, each analytically extended
external multiplier is exactly one. -/
theorem twoRestartCurrentPhysicalExternalMultiplier_base
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    (g : Fin 2) :
    twoRestartCurrentPhysicalExternalMultiplier
        configuration.source configuration.phase_coprime
        configuration.source.parameter
        (configuration.source.germ.equilibrium
          configuration.source.restart_ge_two
          configuration.source.parameter) g = 1 := by
  let source := configuration.source
  let z₀ := source.germ.equilibrium source.restart_ge_two source.parameter
  let wP := twoRestartEmbeddedPhasePWeight source
  let wQ := twoRestartEmbeddedPhaseQWeight source
  let ie : Fin (r + 4) := twoRestartCurrentExternalWeightIndex g
  let ic : Fin (r + 4) :=
    spectralCoreSpectrumIndex (0 : Fin (r + 2))
  have hencoder : twoRestartCurrentIntrinsicChartToWeight source
      configuration.phase_coprime source.parameter z₀ = wP := by
    simpa only [source, z₀, wP] using
      twoRestartCurrentIntrinsicChartToWeight_base
        source configuration.phase_coprime
  change twoRestartNormalizedTwoStepMultiplier r
      (source.spectrumAt source.parameter)
      (twoRestartCurrentIntrinsicChartToWeight source
        configuration.phase_coprime source.parameter z₀) ie = 1
  rw [hencoder, source.spectrumAt_parameter]
  have hfirst : generalSquaredWeightMap r source.spectrum wP = wQ :=
    twoRestartSquaredWeightMap_embeddedPhaseP source
      configuration.P_eval_zero_ne
  have hfixed : spectralExactSquaredWeightReturn source source.parameter
      wP = wP := by
    simpa only [source.spectrumAt_parameter] using
      twoRestartExactSquaredWeightReturn_phaseP configuration
  have hfactorCore :=
    generalSquaredWeightMap_twice_coordinate_factor_uniform
      r source.spectrum wP ic
  have hreturnEq : generalSquaredWeightMap r source.spectrum
      (generalSquaredWeightMap r source.spectrum wP) = wP := by
    simpa only [spectralExactSquaredWeightReturn,
      source.spectrumAt_parameter] using hfixed
  have hfactorCore' : wP ic = wP ic *
      twoRestartNormalizedTwoStepMultiplier
        r source.spectrum wP ic := by
    calc
      wP ic = generalSquaredWeightMap r source.spectrum
          (generalSquaredWeightMap r source.spectrum wP) ic :=
        (congrFun hreturnEq ic).symm
      _ = _ := hfactorCore
  have hwPcore : 0 < wP ic := by
    simpa [wP, ic, twoRestartEmbeddedPhasePWeight,
      spectralCoreSpectrumIndex, twoRestartWeightIndexEquiv,
      SpectralElevatableHopfConfiguration.coreFaceWeight,
      twoRestartPhasePWeight] using
        source.phaseP_pos (0 : Fin (r + 2))
  have hmultCore : twoRestartNormalizedTwoStepMultiplier
      r source.spectrum wP ic = 1 := by
    have hcancel : wP ic *
        twoRestartNormalizedTwoStepMultiplier
          r source.spectrum wP ic = wP ic * 1 := by
      simpa only [mul_one] using hfactorCore'.symm
    exact mul_left_cancel₀ hwPcore.ne' hcancel
  have hspectrumExternal : source.spectrum ie =
      source.germ.externalRoot source.parameter g := by
    simp [source, ie, twoRestartCurrentExternalWeightIndex,
      SpectralElevatableHopfConfiguration.spectrum,
      SpectralElevatableHopfConfiguration.uncastSpectrum,
      twoRestartWeightIndexEquiv]
  have hspectrumCore : source.spectrum ic =
      source.germ.coreRoot source.parameter 0 := by
    simp [source, ic, spectralCoreSpectrumIndex,
      SpectralElevatableHopfConfiguration.spectrum,
      SpectralElevatableHopfConfiguration.uncastSpectrum]
  have hextProduct :
      (source.P source.parameter).eval (source.spectrum ie) *
          (source.Q source.parameter).eval (source.spectrum ie) =
        -source.C0 := by
    rw [hspectrumExternal]
    exact source.external_sheet_on source.parameter source.parameter_mem g
  have hcoreProduct :
      (source.P source.parameter).eval (source.spectrum ic) *
          (source.Q source.parameter).eval (source.spectrum ic) =
        source.C0 := by
    have h := source.scalarFactorAtParameter.coreRoot_product_eq_C0
      source.restart_ge_two (0 : Fin (r + 2))
    rw [source.scalarFactor_coreRoot] at h
    rw [hspectrumCore]
    simpa [SpectralElevatableHopfConfiguration.scalarFactorAtParameter]
      using h
  have hresidualProduct :
      (canonicalResidualPolynomial r source.spectrum wP).eval
          (source.spectrum ie) *
          (canonicalResidualPolynomial r source.spectrum wQ).eval
            (source.spectrum ie) =
        -((canonicalResidualPolynomial r source.spectrum wP).eval
            (source.spectrum ic) *
          (canonicalResidualPolynomial r source.spectrum wQ).eval
            (source.spectrum ic)) := by
    rw [canonicalResidualPolynomial, canonicalResidualPolynomial,
      twoRestartCanonicalMonicPolynomial_embeddedPhaseP,
      twoRestartCanonicalMonicPolynomial_embeddedPhaseQ]
    simp only [eval_mul, eval_C]
    calc
      _ = ((source.P source.parameter).eval 0)⁻¹ *
          ((source.Q source.parameter).eval 0)⁻¹ *
          ((source.P source.parameter).eval (source.spectrum ie) *
            (source.Q source.parameter).eval (source.spectrum ie)) := by ring
      _ = -(((source.P source.parameter).eval 0)⁻¹ *
          ((source.Q source.parameter).eval 0)⁻¹ *
          ((source.P source.parameter).eval (source.spectrum ic) *
            (source.Q source.parameter).eval (source.spectrum ic))) := by
        rw [hextProduct, hcoreProduct]
        ring
      _ = _ := by ring
  have hsquareProduct :
      (canonicalResidualPolynomial r source.spectrum wP).eval
            (source.spectrum ie) ^ 2 *
          (canonicalResidualPolynomial r source.spectrum wQ).eval
            (source.spectrum ie) ^ 2 =
        (canonicalResidualPolynomial r source.spectrum wP).eval
            (source.spectrum ic) ^ 2 *
          (canonicalResidualPolynomial r source.spectrum wQ).eval
            (source.spectrum ic) ^ 2 := by
    calc
      _ = ((canonicalResidualPolynomial r source.spectrum wP).eval
              (source.spectrum ie) *
            (canonicalResidualPolynomial r source.spectrum wQ).eval
              (source.spectrum ie)) ^ 2 := by ring
      _ = (-((canonicalResidualPolynomial r source.spectrum wP).eval
              (source.spectrum ic) *
            (canonicalResidualPolynomial r source.spectrum wQ).eval
              (source.spectrum ic))) ^ 2 := by rw [hresidualProduct]
      _ = _ := by ring
  have hmultEq : twoRestartNormalizedTwoStepMultiplier
      r source.spectrum wP ie =
        twoRestartNormalizedTwoStepMultiplier
          r source.spectrum wP ic := by
    simp only [twoRestartNormalizedTwoStepMultiplier]
    rw [hfirst]
    calc
      _ = ((canonicalResidualPolynomial r source.spectrum wP).eval
              (source.spectrum ie) ^ 2 *
            (canonicalResidualPolynomial r source.spectrum wQ).eval
              (source.spectrum ie) ^ 2) /
          (canonicalResidualEnergy r source.spectrum wP *
            canonicalResidualEnergy r source.spectrum wQ) := by ring
      _ = ((canonicalResidualPolynomial r source.spectrum wP).eval
              (source.spectrum ic) ^ 2 *
            (canonicalResidualPolynomial r source.spectrum wQ).eval
              (source.spectrum ic) ^ 2) /
          (canonicalResidualEnergy r source.spectrum wP *
            canonicalResidualEnergy r source.spectrum wQ) := by
        rw [hsquareProduct]
      _ = _ := by ring
  rw [hmultEq, hmultCore]

set_option maxHeartbeats 5000000 in
/-- At every regular moving `P(q)` fixed sheet contained in the nonlinear
chart, the analytically extended external multiplier is exactly one. -/
theorem twoRestartCurrentPhysicalExternalMultiplier_fixedSheet
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    {q a : ℝ} (hq : q ∈ source.parameterDomain)
    (hPpos : ∀ i : Fin (r + 2),
      0 < twoRestartPhasePWeight source q a i)
    (hQpos : ∀ i : Fin (r + 2),
      0 < scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a i)
    (hPzero : (source.P q).eval 0 ≠ 0)
    (hQzero : (source.Q q).eval 0 ≠ 0)
    (hdetQ :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0)
    (hchart : (q, twoRestartPhaseCoefficientBase source q a) ∈
      (twoRestartPhaseCoordinateJointHomeomorph
        source hcoprime).source)
    (g : Fin 2) :
    twoRestartCurrentPhysicalExternalMultiplier source hcoprime q
        (twoRestartCurrentFixedSheetState source q a) g = 1 := by
  let factor := twoRestartScalarFactorAt source q hq
  let data : PositiveScalarPhaseConfiguration r :=
    { factor := factor
      degree_ge_two := source.restart_ge_two
      recovery := a
      phaseP_pos := by
        intro i
        rw [← twoRestartPhasePWeight_eq_factorWeight source hq a i]
        exact hPpos i
      phaseQ_pos := by
        intro i
        rw [← twoRestartPhaseQWeight_eq_factorWeight source hq a i]
        exact hQpos i }
  let coreP := twoRestartPhasePWeight source q a
  let coreQ := scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a
  let e := twoRestartWeightIndexEquiv r
  let wP : SourceWeight r := source.coreFaceWeight coreP ∘ e
  let wQ : SourceWeight r := source.coreFaceWeight coreQ ∘ e
  let ie : Fin (r + 4) := twoRestartCurrentExternalWeightIndex g
  let ic : Fin (r + 4) :=
    spectralCoreSpectrumIndex (0 : Fin (r + 2))
  have hroot : data.factor.coreRoot data.degree_ge_two =
      source.germ.coreRoot q := by
    funext i
    exact twoRestartScalarFactorAt_coreRoot source hq i
  have hphaseP : data.factor.phaseWeightP data.degree_ge_two data.recovery =
      coreP := by
    funext i
    exact (twoRestartPhasePWeight_eq_factorWeight source hq a i).symm
  have hphaseQ : data.factor.phaseWeightQ data.degree_ge_two data.recovery =
      coreQ := by
    funext i
    exact (twoRestartPhaseQWeight_eq_factorWeight source hq a i).symm
  have hPzeroData : data.factor.P.eval 0 ≠ 0 := by
    simpa [data, factor, twoRestartScalarFactorAt] using hPzero
  have hQzeroData : data.factor.Q.eval 0 ≠ 0 := by
    simpa [data, factor, twoRestartScalarFactorAt] using hQzero
  have hcoreFirst : generalSquaredWeightMap r (source.germ.coreRoot q) coreP =
      coreQ := by
    have h := data.squaredWeightMap_phaseP hPzeroData
    rw [hroot, hphaseP, hphaseQ] at h
    exact h
  have hcoreReturn : generalSquaredWeightMap r (source.germ.coreRoot q)
      (generalSquaredWeightMap r (source.germ.coreRoot q) coreP) = coreP := by
    have h := data.squaredWeightReturn_phaseP hPzeroData hQzeroData
    rw [hroot, hphaseP] at h
    exact h
  have huncastFirst : generalSquaredWeightMap r (source.uncastSpectrumAt q)
      (source.coreFaceWeight coreP) = source.coreFaceWeight coreQ := by
    unfold SpectralElevatableHopfConfiguration.uncastSpectrumAt
      SpectralElevatableHopfConfiguration.coreFaceWeight
    rw [generalSquaredWeightMap_appendZeroWeight, hcoreFirst]
  have hfirst : generalSquaredWeightMap r (source.spectrumAt q) wP = wQ := by
    change generalSquaredWeightMap r (source.uncastSpectrumAt q ∘ e)
      (source.coreFaceWeight coreP ∘ e) = source.coreFaceWeight coreQ ∘ e
    rw [generalSquaredWeightMap_comp_equiv e, huncastFirst]
  have hfixed : generalSquaredWeightMap r (source.spectrumAt q)
      (generalSquaredWeightMap r (source.spectrumAt q) wP) = wP := by
    change generalSquaredWeightMap r (source.uncastSpectrumAt q ∘ e)
      (generalSquaredWeightMap r (source.uncastSpectrumAt q ∘ e)
        (source.coreFaceWeight coreP ∘ e)) =
      source.coreFaceWeight coreP ∘ e
    rw [generalSquaredWeightMap_comp_equiv e,
      generalSquaredWeightMap_comp_equiv e]
    unfold SpectralElevatableHopfConfiguration.uncastSpectrumAt
      SpectralElevatableHopfConfiguration.coreFaceWeight
    rw [generalSquaredWeightMap_appendZeroWeight,
      generalSquaredWeightMap_appendZeroWeight, hcoreReturn]
  have hPcanonical : canonicalMonicPolynomial r
      (source.germ.coreRoot q) coreP = source.P q := by
    have h := data.P_eq_canonicalMonicPolynomial
    change data.factor.P = canonicalMonicPolynomial r
      (data.factor.coreRoot data.degree_ge_two)
      (data.factor.phaseWeightP data.degree_ge_two data.recovery) at h
    rw [hroot, hphaseP] at h
    simpa [data, factor, twoRestartScalarFactorAt] using h.symm
  have hQcanonical : canonicalMonicPolynomial r
      (source.germ.coreRoot q) coreQ = source.Q q := by
    have h := data.Q_eq_canonicalMonicPolynomial
    change data.factor.Q = canonicalMonicPolynomial r
      (data.factor.coreRoot data.degree_ge_two)
      (data.factor.phaseWeightQ data.degree_ge_two data.recovery) at h
    rw [hroot, hphaseQ] at h
    simpa [data, factor, twoRestartScalarFactorAt] using h.symm
  have hPpoly : canonicalMonicPolynomial r (source.spectrumAt q) wP =
      source.P q := by
    change canonicalMonicPolynomial r (source.uncastSpectrumAt q ∘ e)
      (source.coreFaceWeight coreP ∘ e) = source.P q
    rw [canonicalMonicPolynomial_comp_equiv e]
    unfold SpectralElevatableHopfConfiguration.uncastSpectrumAt
      SpectralElevatableHopfConfiguration.coreFaceWeight
    rw [canonicalMonicPolynomial_appendZeroWeight, hPcanonical]
  have hQpoly : canonicalMonicPolynomial r (source.spectrumAt q) wQ =
      source.Q q := by
    change canonicalMonicPolynomial r (source.uncastSpectrumAt q ∘ e)
      (source.coreFaceWeight coreQ ∘ e) = source.Q q
    rw [canonicalMonicPolynomial_comp_equiv e]
    unfold SpectralElevatableHopfConfiguration.uncastSpectrumAt
      SpectralElevatableHopfConfiguration.coreFaceWeight
    rw [canonicalMonicPolynomial_appendZeroWeight, hQcanonical]
  have hencoder : twoRestartCurrentIntrinsicChartToWeight source
      hcoprime q (twoRestartCurrentFixedSheetState source q a) = wP := by
    simpa only [wP, coreP, e] using
      twoRestartCurrentIntrinsicChartToWeight_fixedSheet
        source hcoprime hq hdetQ hchart
  have hwPcore : wP ic ≠ 0 := by
    have hp := hPpos (0 : Fin (r + 2))
    have : 0 < wP ic := by
      simpa [wP, coreP, e, ic, spectralCoreSpectrumIndex,
        twoRestartWeightIndexEquiv,
        SpectralElevatableHopfConfiguration.coreFaceWeight] using hp
    exact this.ne'
  have hspectrumExternal : source.spectrumAt q ie =
      source.germ.externalRoot q g := by
    simp [ie, twoRestartCurrentExternalWeightIndex,
      SpectralElevatableHopfConfiguration.spectrumAt,
      SpectralElevatableHopfConfiguration.uncastSpectrumAt,
      twoRestartWeightIndexEquiv]
  have hspectrumCore : source.spectrumAt q ic =
      source.germ.coreRoot q 0 := by
    simp [ic, spectralCoreSpectrumIndex,
      SpectralElevatableHopfConfiguration.spectrumAt,
      SpectralElevatableHopfConfiguration.uncastSpectrumAt]
  have hextProduct :
      (source.P q).eval (source.spectrumAt q ie) *
          (source.Q q).eval (source.spectrumAt q ie) = -source.C0 := by
    rw [hspectrumExternal]
    exact source.external_sheet_on q hq g
  have hcoreProduct :
      (source.P q).eval (source.spectrumAt q ic) *
          (source.Q q).eval (source.spectrumAt q ic) = source.C0 := by
    have h := factor.coreRoot_product_eq_C0
      source.restart_ge_two (0 : Fin (r + 2))
    have hrootZero : factor.coreRoot source.restart_ge_two
        (0 : Fin (r + 2)) = source.germ.coreRoot q 0 := by
      exact twoRestartScalarFactorAt_coreRoot source hq 0
    rw [hrootZero] at h
    rw [hspectrumCore]
    simpa [factor, twoRestartScalarFactorAt] using h
  have hresidualProduct :
      (canonicalResidualPolynomial r (source.spectrumAt q) wP).eval
          (source.spectrumAt q ie) *
          (canonicalResidualPolynomial r (source.spectrumAt q) wQ).eval
            (source.spectrumAt q ie) =
        -((canonicalResidualPolynomial r (source.spectrumAt q) wP).eval
            (source.spectrumAt q ic) *
          (canonicalResidualPolynomial r (source.spectrumAt q) wQ).eval
            (source.spectrumAt q ic)) := by
    rw [canonicalResidualPolynomial, canonicalResidualPolynomial,
      hPpoly, hQpoly]
    simp only [eval_mul, eval_C]
    calc
      _ = ((source.P q).eval 0)⁻¹ * ((source.Q q).eval 0)⁻¹ *
          ((source.P q).eval (source.spectrumAt q ie) *
            (source.Q q).eval (source.spectrumAt q ie)) := by ring
      _ = -(((source.P q).eval 0)⁻¹ * ((source.Q q).eval 0)⁻¹ *
          ((source.P q).eval (source.spectrumAt q ic) *
            (source.Q q).eval (source.spectrumAt q ic))) := by
        rw [hextProduct, hcoreProduct]
        ring
      _ = _ := by ring
  have hresidualProductActual :
      (canonicalResidualPolynomial r (source.spectrumAt q) wP).eval
          (source.spectrumAt q ie) *
          (canonicalResidualPolynomial r (source.spectrumAt q)
            (generalSquaredWeightMap r (source.spectrumAt q) wP)).eval
            (source.spectrumAt q ie) =
        -((canonicalResidualPolynomial r (source.spectrumAt q) wP).eval
            (source.spectrumAt q ic) *
          (canonicalResidualPolynomial r (source.spectrumAt q)
            (generalSquaredWeightMap r (source.spectrumAt q) wP)).eval
            (source.spectrumAt q ic)) := by
    rw [hfirst]
    exact hresidualProduct
  unfold twoRestartCurrentPhysicalExternalMultiplier
  rw [hencoder]
  exact twoRestartNormalizedTwoStepMultiplier_eq_one_of_fixed
    r (source.spectrumAt q) wP ie ic hfixed hwPcore hresidualProductActual

end

end ProofProject
