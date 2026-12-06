module

public import ProofProject.TwoRestartPhysicalRemainderExtensionAssembly
public import ProofProject.TwoRestartRealizedCompatibilityPackaging

@[expose] public section


/-!
# Exact inverse-natural identification of the physical remainder

The weighted divisions are carried out in physical coordinates. This file
specializes them at `t = 1/n` and identifies the assembled analytic state
with the logarithmic rescaled remainder.
-/

namespace ProofProject

noncomputable section

open Filter

local notation "State" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))
local notation "CoreDisplacement" => (fun r : ℕ ↦ (Fin r → ℝ))
local notation "ScaledPoint" => (fun r : ℕ ↦ ((ℝ × State r) × ℝ))

/-- At an inverse-natural scale, the logarithmic return is the
logarithmic unscaling of the physical current return. -/
theorem twoRestartCurrentExactLogRescaledReturn_eq_physical
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    (q : ℝ) {n : ℕ} (hn : 1 ≤ n) (z : State r) :
    twoRestartCurrentExactLogRescaledReturn configuration.source
        configuration.phase_coprime q n z =
      twoRestartLogUnscaleState configuration.source q (n + 1)
        (twoRestartPhysicalExternalToLog configuration.source q
          (twoRestartCurrentIntrinsicPhysicalReturn
            configuration.source configuration.phase_coprime q
              (twoRestartPhysicalScaleState
                configuration.source q n z))) := by
  unfold twoRestartCurrentExactLogRescaledReturn
    twoRestartCurrentIntrinsicLogWeightToChart
    twoRestartCurrentIntrinsicPhysicalReturn
  rw [twoRestartCurrentIntrinsicLogChartToWeight_logScaleState
    configuration.source configuration.phase_coprime hn]

/-- The recovery component of the rescaled remainder is exactly the
quadratically rescaled physical recovery defect. -/
theorem twoRestartCurrentExactLogRescaledRemainder_A_eq_physical
    {r : ℕ}
    (configuration : TwoRestartRealizedRegularHopfConfiguration r)
    (q : ℝ) {n : ℕ} (hn : 1 ≤ n) (z : State r) :
    scalarHopfStateA
        (twoRestartCurrentExactLogRescaledRemainder
          configuration.source configuration.regular.phase_coprime q n z) =
      (n : ℝ) ^ 2 *
        twoRestartCurrentPhysicalScaledRemainderA configuration
          ((q, z), (n : ℝ)⁻¹) := by
  let source := configuration.source
  let regular := configuration.regular
  let returned := twoRestartCurrentIntrinsicPhysicalReturn
    source regular.phase_coprime q
      (twoRestartPhysicalScaleState source q n z)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  simp only [TwoRestartRealizedRegularHopfConfiguration.source]
  change (n : ℝ) ^ 2 *
      (scalarHopfStateA
          (twoRestartCurrentExactLogRescaledReturn regular.source
            regular.phase_coprime q n z) -
        scalarHopfStateA z - (n : ℝ)⁻¹ *
          scalarHopfStateA
            (scalarHopfLeadingField regular.source.restart_ge_two
              regular.source.P regular.source.Q regular.source.C0
              regular.source.germ (q, z))) =
    (n : ℝ) ^ 2 *
      twoRestartCurrentPhysicalScaledRemainderA configuration
        ((q, z), (n : ℝ)⁻¹)
  rw [twoRestartCurrentExactLogRescaledReturn_eq_physical
    regular q hn z]
  unfold twoRestartCurrentPhysicalScaledRemainderA
    twoRestartCurrentPhysicalRemainderA
    twoRestartCurrentParametricPhysicalReturn
  simp only [TwoRestartRealizedRegularHopfConfiguration.source]
  rw [twoRestartCurrentPhysicalWeightedScaleInput_state]
  rw [twoRestartCurrentRealPhysicalScaleState_invNat]
  simp only [twoRestartCurrentPhysicalWeightedScaleInput,
    Pi.smul_apply, smul_eq_mul]
  simp [twoRestartLogUnscaleState,
    twoRestartPhysicalExternalToLog,
    scalarHopfLeadingField,
    twoRestartCurrentRescaledPhysicalDirection,
    twoRestartNormalVectorCLM_apply]
  have hidx :
      (⟨0, by have hr := regular.source.restart_ge_four; omega⟩ : Fin r) =
        twoRestartNormalUIndex regular.source.restart_ge_two := by
    apply Fin.ext
    rfl
  rw [hidx, twoRestartNormalVector_zero]
  field_simp [hn0]
  left
  ring

/-- The core part retained from the leading Euler field is exactly the sum
of the stored pure-normal quadratic term and the two physical external
columns. -/
theorem twoRestartCurrentRescaledRetainedCore_eq_physical
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (z : State r) :
    twoRestartCurrentRescaledRetainedCore source (q, z) =
      scalarHopfStateU z ^ 2 •
          twoRestartCurrentStoredCoreQuadraticVector source
            (q, scalarHopfStateA z) +
        twoRestartCurrentExternalCoreResponse source
          (q, scalarHopfStateA z)
          (twoRestartCurrentRescaledPhysicalDirection source q z).2 := by
  funext i
  let k : Fin (1 + (r - 1)) := Fin.cast
    (by have hr := source.restart_ge_four; omega) i
  have hi : i = Fin.cast
      (by have hr := source.restart_ge_four; omega) k := by
    apply Fin.ext
    rfl
  rw [hi]
  refine Fin.addCases ?_ ?_ k
  · intro i0
    fin_cases i0
    change twoRestartCurrentRescaledRetainedCore source (q, z)
        (twoRestartNormalUIndex source.restart_ge_two) =
      (scalarHopfStateU z ^ 2 •
          twoRestartCurrentStoredCoreQuadraticVector source
            (q, scalarHopfStateA z) +
        twoRestartCurrentExternalCoreResponse source
          (q, scalarHopfStateA z)
          (twoRestartCurrentRescaledPhysicalDirection source q z).2)
        (twoRestartNormalUIndex source.restart_ge_two)
    rw [twoRestartCurrentRescaledRetainedCore,
      twoRestartNormalVectorCLM_apply,
      twoRestartNormalVector_zero]
    change scalarHopfStateU
        (scalarHopfLeadingField source.restart_ge_two source.P source.Q
          source.C0 source.germ (q, z)) - scalarHopfStateU z = _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      twoRestartCurrentStoredCoreQuadraticVector,
      twoRestartNormalVectorCLM_apply,
      twoRestartNormalVector_zero,
      twoRestartCurrentExternalCoreResponse]
    simp [scalarHopfLeadingField,
      twoRestartCurrentRescaledPhysicalDirection]
    ring
  · intro j
    have hidx : Fin.cast
        (by have hr := source.restart_ge_four; omega) (Fin.natAdd 1 j) =
          twoRestartNormalBIndex source.restart_ge_two j := by
      apply Fin.ext
      simp [twoRestartNormalBIndex]
      omega
    rw [hidx]
    rw [twoRestartCurrentRescaledRetainedCore,
      twoRestartNormalVectorCLM_apply,
      twoRestartNormalVector_succ]
    change scalarHopfStateB
        (scalarHopfLeadingField source.restart_ge_two source.P source.Q
          source.C0 source.germ (q, z)) j - scalarHopfStateB z j = _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      twoRestartCurrentStoredCoreQuadraticVector,
      twoRestartNormalVectorCLM_apply,
      twoRestartNormalVector_succ,
      twoRestartCurrentExternalCoreResponse]
    simp [scalarHopfLeadingField,
      twoRestartCurrentRescaledPhysicalDirection]
    ring

/-- The intrinsic-normal block of the rescaled remainder is the
retained leading core term plus the rescaled physical core defect. -/
theorem twoRestartCurrentExactLogRescaledRemainder_core_eq_physical
    {r : ℕ}
    (configuration : TwoRestartRealizedRegularHopfConfiguration r)
    (q : ℝ) {n : ℕ} (hn : 1 ≤ n) (z : State r) :
    twoRestartNormalVector configuration.source.restart_ge_two
        (twoRestartCurrentExactLogRescaledRemainder
          configuration.source configuration.regular.phase_coprime q n z) =
      twoRestartCurrentRescaledRetainedCore configuration.source (q, z) +
        ((n : ℝ) ^ 2 * (n + 1 : ℝ)) •
          twoRestartCurrentPhysicalScaledRemainderCore configuration
            ((q, z), (n : ℝ)⁻¹) := by
  let regular := configuration.regular
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  simp only [TwoRestartRealizedRegularHopfConfiguration.source]
  change twoRestartNormalVectorCLM regular.source
      (twoRestartCurrentExactLogRescaledRemainder regular.source
        regular.phase_coprime q n z) = _
  unfold twoRestartCurrentExactLogRescaledRemainder
  rw [map_smul, map_sub, map_sub, map_smul]
  simp only [twoRestartNormalVectorCLM_apply]
  rw [twoRestartCurrentExactLogRescaledReturn_eq_physical
    regular q hn z]
  unfold twoRestartCurrentPhysicalScaledRemainderCore
    twoRestartCurrentPhysicalRemainderCore
    twoRestartCurrentParametricPhysicalReturn
  simp only [TwoRestartRealizedRegularHopfConfiguration.source]
  rw [twoRestartCurrentPhysicalWeightedScaleInput_state]
  rw [twoRestartCurrentRealPhysicalScaleState_invNat]
  simp only [twoRestartCurrentPhysicalWeightedScaleInput]
  rw [twoRestartCurrentRescaledRetainedCore_eq_physical]
  funext i
  let k : Fin (1 + (r - 1)) := Fin.cast
    (by have hr := regular.source.restart_ge_four; omega) i
  have hi : i = Fin.cast
      (by have hr := regular.source.restart_ge_four; omega) k := by
    apply Fin.ext
    rfl
  rw [hi]
  refine Fin.addCases ?_ ?_ k
  · intro i0
    fin_cases i0
    change (_ : CoreDisplacement r)
        (twoRestartNormalUIndex regular.source.restart_ge_two) =
      (_ : CoreDisplacement r)
        (twoRestartNormalUIndex regular.source.restart_ge_two)
    have hlit :
        (⟨0, by have hr := regular.source.restart_ge_four; omega⟩ : Fin r) =
          twoRestartNormalUIndex regular.source.restart_ge_two := by
      apply Fin.ext
      rfl
    rw [hlit]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      twoRestartCurrentStoredCoreQuadraticVector,
      twoRestartCurrentExternalCoreResponse,
      twoRestartNormalVectorCLM_apply,
      twoRestartNormalVector_zero]
    simp [twoRestartLogUnscaleState,
      twoRestartPhysicalExternalToLog,
      twoRestartPhysicalScaleState,
      twoRestartCurrentRescaledPhysicalDirection,
      scalarHopfLeadingField]
    field_simp [hn0]
    ring
  · intro j
    have hcast : Fin.cast
        (by have hr := regular.source.restart_ge_four; omega) (Fin.natAdd 1 j) =
          twoRestartNormalBIndex regular.source.restart_ge_two j := by
      apply Fin.ext
      simp [twoRestartNormalBIndex]
      omega
    have hlit :
        (⟨0, by have hr := regular.source.restart_ge_four; omega⟩ : Fin r) =
          twoRestartNormalUIndex regular.source.restart_ge_two := by
      apply Fin.ext
      rfl
    rw [hcast, hlit]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      twoRestartCurrentStoredCoreQuadraticVector,
      twoRestartCurrentExternalCoreResponse,
      twoRestartNormalVectorCLM_apply,
      twoRestartNormalVector_succ]
    simp [twoRestartLogUnscaleState,
      twoRestartPhysicalExternalToLog,
      twoRestartPhysicalScaleState,
      twoRestartCurrentRescaledPhysicalDirection,
      scalarHopfLeadingField]
    field_simp [hn0]
    ring

/-- Passing the physical return through the logarithmic decoder adds
the logarithm of the exact two-step external multiplier. -/
theorem twoRestartCurrentPhysicalToLog_return_sub_input
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    (q : ℝ) (c : State r) (g : Fin 2)
    (hamp : ∀ h : Fin 2, 0 < configuration.source.germ.amplitude q h)
    (hmul : 0 < twoRestartCurrentPhysicalExternalMultiplier
      configuration.source configuration.phase_coprime q
        (twoRestartLogExternalToPhysical configuration.source q c) g) :
    scalarHopfStatePhi
        (twoRestartPhysicalExternalToLog configuration.source q
          (twoRestartCurrentIntrinsicPhysicalReturn
            configuration.source configuration.phase_coprime q
              (twoRestartLogExternalToPhysical
                configuration.source q c))) g -
      scalarHopfStatePhi c g =
        Real.log (twoRestartCurrentPhysicalExternalMultiplier
          configuration.source configuration.phase_coprime q
            (twoRestartLogExternalToPhysical configuration.source q c) g) := by
  have hfactor := twoRestartCurrentIntrinsicPhysicalReturn_external_factor
    configuration.source configuration.phase_coprime q
      (twoRestartLogExternalToPhysical configuration.source q c) g
  rw [twoRestartPhysicalExternalToLog,
    scalarHopfStatePhi_stateJoin]
  rw [hfactor]
  have hinput : scalarHopfStatePhi
      (twoRestartLogExternalToPhysical configuration.source q c) g =
        configuration.source.germ.amplitude q g *
          Real.exp (scalarHopfStatePhi c g) := by
    simp [twoRestartLogExternalToPhysical]
  rw [hinput]
  change Real.log
      ((configuration.source.germ.amplitude q g *
          Real.exp (scalarHopfStatePhi c g) *
        twoRestartCurrentPhysicalExternalMultiplier
          configuration.source configuration.phase_coprime q
            (twoRestartLogExternalToPhysical configuration.source q c) g) /
        configuration.source.germ.amplitude q g) -
      scalarHopfStatePhi c g = _
  rw [show
      (configuration.source.germ.amplitude q g *
          Real.exp (scalarHopfStatePhi c g) *
        twoRestartCurrentPhysicalExternalMultiplier
          configuration.source configuration.phase_coprime q
            (twoRestartLogExternalToPhysical configuration.source q c) g) /
        configuration.source.germ.amplitude q g =
      Real.exp (scalarHopfStatePhi c g) *
        twoRestartCurrentPhysicalExternalMultiplier
          configuration.source configuration.phase_coprime q
            (twoRestartLogExternalToPhysical configuration.source q c) g by
    field_simp [(hamp g).ne']]
  rw [Real.log_mul (Real.exp_ne_zero _) hmul.ne', Real.log_exp]
  ring

/-- The discrete change from scale `n` to `n+1`, after removing the retained
constant external drift, is the common analytic scalar correction. -/
theorem twoRestart_log_succ_sub_log_eq_scaleCorrection
    {n : ℕ} (hn : 1 ≤ n) :
    2 * (Real.log (n + 1 : ℝ) - Real.log (n : ℝ)) -
        2 / (n : ℝ) =
      restartFourScalarLogScaleCorrection (n : ℝ)⁻¹ := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hsucc0 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hratio : (n + 1 : ℝ) / (n : ℝ) =
      1 + (n : ℝ)⁻¹ := by
    field_simp
  rw [← Real.log_div hsucc0 hn0, hratio]
  unfold restartFourScalarLogScaleCorrection
  field_simp

/-- The two external coordinates of the rescaled remainder are the
quadratically rescaled scalar-correction plus full-log defects. -/
theorem twoRestartCurrentExactLogRescaledRemainder_external_eq_physical
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    (q : ℝ) {n : ℕ} (hn : 1 ≤ n) (z : State r)
    (hamp : ∀ h : Fin 2, 0 < configuration.source.germ.amplitude q h)
    (hmul : ∀ g : Fin 2,
      0 < twoRestartCurrentPhysicalExternalMultiplier
        configuration.source configuration.phase_coprime q
          (twoRestartPhysicalScaleState configuration.source q n z) g) :
    scalarHopfStatePhi
        (twoRestartCurrentExactLogRescaledRemainder
          configuration.source configuration.phase_coprime q n z) =
      (n : ℝ) ^ 2 • fun g ↦
        restartFourScalarLogScaleCorrection (n : ℝ)⁻¹ +
          twoRestartCurrentPhysicalScaledFullLogMultiplierRemainder
            configuration g ((q, z), (n : ℝ)⁻¹) := by
  let source := configuration.source
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  funext g
  have hlog := twoRestartCurrentPhysicalToLog_return_sub_input
    configuration q (twoRestartLogScaleState source q n z) g hamp (by
      rw [twoRestartLogExternalToPhysical_logScaleState source hn]
      exact hmul g)
  rw [twoRestartLogExternalToPhysical_logScaleState source hn] at hlog
  change (n : ℝ) ^ 2 *
      (scalarHopfStatePhi
          (twoRestartCurrentExactLogRescaledReturn source
            configuration.phase_coprime q n z) g -
        scalarHopfStatePhi z g - (n : ℝ)⁻¹ *
          scalarHopfStatePhi
            (scalarHopfLeadingField source.restart_ge_two source.P source.Q
              source.C0 source.germ (q, z)) g) = _
  rw [twoRestartCurrentExactLogRescaledReturn_eq_physical
    configuration q hn z]
  unfold twoRestartCurrentPhysicalScaledFullLogMultiplierRemainder
    twoRestartCurrentPhysicalFullLogMultiplierRemainder
  rw [twoRestartCurrentPhysicalWeightedScaleInput_state]
  rw [twoRestartCurrentRealPhysicalScaleState_invNat]
  simp only [twoRestartCurrentPhysicalWeightedScaleInput]
  have hidx :
      (⟨0, by have hr := source.restart_ge_four; omega⟩ : Fin r) =
        twoRestartNormalUIndex source.restart_ge_two := by
    apply Fin.ext
    rfl
  have hBscale : twoRestartCurrentCoreBDisplacement source
      ((n : ℝ)⁻¹ • twoRestartNormalVectorCLM source z) =
        (n : ℝ)⁻¹ • scalarHopfStateB z := by
    funext j
    unfold twoRestartCurrentCoreBDisplacement
    simp only [Pi.smul_apply, smul_eq_mul,
      twoRestartNormalVectorCLM_apply]
    have hj :
        (⟨(j : ℕ) + 1,
          by have hr := source.restart_ge_four; omega⟩ : Fin r) =
          twoRestartNormalBIndex source.restart_ge_two j := by
      apply Fin.ext
      simp [twoRestartNormalBIndex]
    rw [hj, twoRestartNormalVector_succ]
  dsimp only [source] at hidx hBscale
  rw [show
    (twoRestartCurrentRescaledPhysicalDirection
      configuration.source q z).1 =
        twoRestartNormalVectorCLM configuration.source z by rfl]
  dsimp only [source] at hlog ⊢
  rw [hBscale]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hDscale :
      scalarHopfDApply configuration.source.restart_ge_two
          configuration.source.germ.coreRoot
          configuration.source.germ.externalRoot configuration.source.C0 q g
          ((n : ℝ)⁻¹ • scalarHopfStateB z) =
        (n : ℝ)⁻¹ *
          scalarHopfDApply configuration.source.restart_ge_two
            configuration.source.germ.coreRoot
            configuration.source.germ.externalRoot configuration.source.C0 q g
            (scalarHopfStateB z) :=
    scalarHopfDApply_smul configuration.source.restart_ge_two
      configuration.source.germ.coreRoot
      configuration.source.germ.externalRoot configuration.source.C0 q g
      (n : ℝ)⁻¹ (scalarHopfStateB z)
  rw [hDscale]
  simp [twoRestartLogUnscaleState,
    twoRestartPhysicalExternalToLog,
    twoRestartLogScaleState,
    scalarHopfLeadingField,
    twoRestartNormalVectorCLM_apply, hidx,
    twoRestartNormalVector_zero] at hlog ⊢
  rw [← hlog]
  rw [← twoRestart_log_succ_sub_log_eq_scaleCorrection hn]
  field_simp [hn0]
  left
  ring

/-- The three weighted physical identities assembled by
`exists_twoRestartCurrentPhysicalRemainder_analyticExtension_of_coefficients`
identify the inverse-natural logarithmic remainder pointwise. -/
theorem twoRestartCurrentExactLogRescaledRemainder_eq_extension_of_relations
    {r : ℕ}
    (configuration : TwoRestartRealizedRegularHopfConfiguration r)
    (extension : ScaledPoint r → State r)
    (q : ℝ) {n : ℕ} (hn : 1 ≤ n) (z : State r)
    (hamp : ∀ h : Fin 2, 0 < configuration.source.germ.amplitude q h)
    (hmul : ∀ g : Fin 2,
      0 < twoRestartCurrentPhysicalExternalMultiplier
        configuration.source configuration.regular.phase_coprime q
          (twoRestartPhysicalScaleState configuration.source q n z) g)
    (hA : twoRestartCurrentPhysicalScaledRemainderA configuration
        ((q, z), (n : ℝ)⁻¹) =
      (n : ℝ)⁻¹ ^ 2 * scalarHopfStateA (extension ((q, z), (n : ℝ)⁻¹)))
    (hCore : (1 + (n : ℝ)⁻¹) •
        twoRestartCurrentPhysicalScaledRemainderCore configuration
          ((q, z), (n : ℝ)⁻¹) =
      (n : ℝ)⁻¹ ^ 3 •
        (twoRestartNormalVector configuration.source.restart_ge_two
            (extension ((q, z), (n : ℝ)⁻¹)) -
          twoRestartCurrentRescaledRetainedCore
            configuration.source (q, z)))
    (hExternal : (fun g ↦
        restartFourScalarLogScaleCorrection (n : ℝ)⁻¹ +
          twoRestartCurrentPhysicalScaledFullLogMultiplierRemainder
            configuration.regular g ((q, z), (n : ℝ)⁻¹)) =
      (n : ℝ)⁻¹ ^ 2 •
        scalarHopfStatePhi (extension ((q, z), (n : ℝ)⁻¹))) :
    twoRestartCurrentExactLogRescaledRemainder
        configuration.source configuration.regular.phase_coprime q n z =
      extension ((q, z), (n : ℝ)⁻¹) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hnormal :
      twoRestartNormalVector configuration.source.restart_ge_two
          (twoRestartCurrentExactLogRescaledRemainder
            configuration.source configuration.regular.phase_coprime q n z) =
        twoRestartNormalVector configuration.source.restart_ge_two
          (extension ((q, z), (n : ℝ)⁻¹)) := by
    rw [twoRestartCurrentExactLogRescaledRemainder_core_eq_physical
      configuration q hn z]
    have hscaled :
        ((n : ℝ) ^ 2 * (n + 1 : ℝ)) •
            twoRestartCurrentPhysicalScaledRemainderCore configuration
              ((q, z), (n : ℝ)⁻¹) =
          twoRestartNormalVector configuration.source.restart_ge_two
              (extension ((q, z), (n : ℝ)⁻¹)) -
            twoRestartCurrentRescaledRetainedCore
              configuration.source (q, z) := by
      funext i
      have hi := congrFun hCore i
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi ⊢
      field_simp [hn0] at hi ⊢
      nlinarith
    rw [hscaled, add_sub_cancel]
  apply scalarHopfState_ext configuration.source.restart_ge_two
  · rw [twoRestartCurrentExactLogRescaledRemainder_A_eq_physical
      configuration q hn z, hA]
    field_simp [hn0]
  · simpa only [twoRestartNormalVector_zero] using
      congrFun hnormal
        (twoRestartNormalUIndex configuration.source.restart_ge_two)
  · funext j
    simpa only [twoRestartNormalVector_succ] using
      congrFun hnormal
        (twoRestartNormalBIndex configuration.source.restart_ge_two j)
  · simp only [TwoRestartRealizedRegularHopfConfiguration.source]
    rw [twoRestartCurrentExactLogRescaledRemainder_external_eq_physical
      configuration.regular q hn z hamp hmul, hExternal]
    funext g
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hn0]
end

end ProofProject
