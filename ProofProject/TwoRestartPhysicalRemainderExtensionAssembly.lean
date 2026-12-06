module

public import ProofProject.TwoRestartPhysicalFullLogDivision
public import ProofProject.RestartFourCurrentScalarLogCorrection

@[expose] public section


/-!
# Assembly of the analytic remainder extension

This module is dimension-uniform. It combines analytic weighted quotients
for the recovery, core, and external logarithmic defects with the common
scalar scale correction. The hypotheses are precisely the three quotient
laws; their concrete construction is kept in the corresponding jet/division
modules.
-/

namespace ProofProject

noncomputable section

open Filter

local notation "State" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))
local notation "CoreDisplacement" => (fun r : ℕ ↦ (Fin r → ℝ))
local notation "ScaledPoint" => (fun r : ℕ ↦ ((ℝ × State r) × ℝ))

/-- The core part of the leading Euler increment, expressed in the intrinsic
normal coordinates used by the physical weighted remainder. -/
def twoRestartCurrentRescaledRetainedCore
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (qz : ℝ × State r) : CoreDisplacement r :=
  twoRestartNormalVectorCLM source
    (scalarHopfLeadingField source.restart_ge_two source.P source.Q source.C0
        source.germ qz - qz.2)

/-- Assemble a scalar state from its recovery coordinate, intrinsic normal
block, and two external logarithmic coordinates. -/
def twoRestartStateOfRecoveryNormalExternal
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) (normal : CoreDisplacement r) (external : Fin 2 → ℝ) :
    State r :=
  scalarHopfStateJoin source.restart_ge_two a
    (normal (twoRestartNormalUIndex source.restart_ge_two))
    (fun j ↦ normal (twoRestartNormalBIndex source.restart_ge_two j))
    external

@[simp] theorem twoRestartStateOfRecoveryNormalExternal_A
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) (normal : CoreDisplacement r) (external : Fin 2 → ℝ) :
    scalarHopfStateA
        (twoRestartStateOfRecoveryNormalExternal
          source a normal external) = a := by
  simp [twoRestartStateOfRecoveryNormalExternal]

@[simp] theorem twoRestartStateOfRecoveryNormalExternal_normal
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) (normal : CoreDisplacement r) (external : Fin 2 → ℝ) :
    twoRestartNormalVector source.restart_ge_two
        (twoRestartStateOfRecoveryNormalExternal
          source a normal external) = normal := by
  exact twoRestartNormalVector_stateJoin_of_normal
    source.restart_ge_two a normal external

@[simp] theorem twoRestartStateOfRecoveryNormalExternal_external
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) (normal : CoreDisplacement r) (external : Fin 2 → ℝ) :
    scalarHopfStatePhi
        (twoRestartStateOfRecoveryNormalExternal
          source a normal external) = external := by
  simp [twoRestartStateOfRecoveryNormalExternal]

/-- The abstract assembly step: three concrete analytic weighted quotients
produce one state-valued analytic extension satisfying the three relations
used in the exact inverse-natural identification. -/
theorem exists_twoRestartCurrentPhysicalRemainder_analyticExtension_of_coefficients
    {r : ℕ}
    (configuration : TwoRestartRealizedRegularHopfConfiguration r)
    (coefficientA : ScaledPoint r → ℝ)
    (coefficientCore : ScaledPoint r → CoreDisplacement r)
    (coefficientLog : ScaledPoint r → Fin 2 → ℝ)
    (hAanalytic : AnalyticAt ℝ coefficientA
      ((configuration.source.parameter,
        configuration.source.germ.equilibrium
          configuration.source.restart_ge_two configuration.source.parameter), 0))
    (hCoreAnalytic : AnalyticAt ℝ coefficientCore
      ((configuration.source.parameter,
        configuration.source.germ.equilibrium
          configuration.source.restart_ge_two configuration.source.parameter), 0))
    (hLogAnalytic : AnalyticAt ℝ coefficientLog
      ((configuration.source.parameter,
        configuration.source.germ.equilibrium
          configuration.source.restart_ge_two configuration.source.parameter), 0))
    (hAeq : ∀ᶠ pt in nhds
      ((configuration.source.parameter,
        configuration.source.germ.equilibrium
          configuration.source.restart_ge_two configuration.source.parameter), 0),
      twoRestartCurrentPhysicalScaledRemainderA configuration pt =
        pt.2 ^ 2 * coefficientA pt)
    (hCoreEq : ∀ᶠ pt in nhds
      ((configuration.source.parameter,
        configuration.source.germ.equilibrium
          configuration.source.restart_ge_two configuration.source.parameter), 0),
      twoRestartCurrentPhysicalScaledRemainderCore configuration pt =
        pt.2 ^ 3 • coefficientCore pt)
    (hLogEq : ∀ᶠ pt in nhds
      ((configuration.source.parameter,
        configuration.source.germ.equilibrium
          configuration.source.restart_ge_two configuration.source.parameter), 0),
      ∀ g : Fin 2,
        twoRestartCurrentPhysicalScaledFullLogMultiplierRemainder
            configuration.regular g pt =
          pt.2 ^ 2 * coefficientLog pt g) :
    ∃ extension : ScaledPoint r → State r,
      AnalyticAt ℝ extension
          ((configuration.source.parameter,
            configuration.source.germ.equilibrium
              configuration.source.restart_ge_two
              configuration.source.parameter), 0) ∧
        ∀ᶠ pt in nhds
            ((configuration.source.parameter,
              configuration.source.germ.equilibrium
                configuration.source.restart_ge_two
                configuration.source.parameter), 0),
          twoRestartCurrentPhysicalScaledRemainderA configuration pt =
              pt.2 ^ 2 * scalarHopfStateA (extension pt) ∧
          (1 + pt.2) •
              twoRestartCurrentPhysicalScaledRemainderCore
                configuration pt =
            pt.2 ^ 3 •
              (twoRestartNormalVector configuration.source.restart_ge_two
                  (extension pt) -
                twoRestartCurrentRescaledRetainedCore
                  configuration.source pt.1) ∧
          (fun g ↦ restartFourScalarLogScaleCorrection pt.2 +
              twoRestartCurrentPhysicalScaledFullLogMultiplierRemainder
                configuration.regular g pt) =
            pt.2 ^ 2 • scalarHopfStatePhi (extension pt) := by
  let source := configuration.source
  let base : ScaledPoint r :=
    ((source.parameter,
      source.germ.equilibrium source.restart_ge_two source.parameter), 0)
  obtain ⟨coefficientScale, hScaleAnalytic, hScaleEq⟩ :=
    exists_restartFourScalarLogScaleCorrection_coefficient
  have hleading : AnalyticAt ℝ
      (scalarHopfLeadingField source.restart_ge_two source.P source.Q source.C0
        source.germ)
      (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter) := by
    simpa [source.hopf_parameter, source.hopf_field_eq,
      source.hopf_equilibrium_eq] using source.hopfFamily.field_analyticAt
  have hleadingScaled : AnalyticAt ℝ
      (fun pt : ScaledPoint r ↦
        scalarHopfLeadingField source.restart_ge_two source.P source.Q source.C0
          source.germ pt.1) base :=
    hleading.comp_of_eq analyticAt_fst rfl
  have hstate : AnalyticAt ℝ (fun pt : ScaledPoint r ↦ pt.1.2) base :=
    analyticAt_snd.comp analyticAt_fst
  have hnormal : AnalyticAt ℝ
      (fun pt : ScaledPoint r ↦
        twoRestartCurrentRescaledRetainedCore source pt.1) base := by
    change AnalyticAt ℝ
      ((twoRestartNormalVectorCLM source) ∘
        fun pt : ScaledPoint r ↦
          scalarHopfLeadingField source.restart_ge_two source.P source.Q source.C0
            source.germ pt.1 - pt.1.2) base
    exact ((twoRestartNormalVectorCLM source).analyticAt _).comp
      (hleadingScaled.sub hstate)
  have ht : AnalyticAt ℝ (fun pt : ScaledPoint r ↦ pt.2) base :=
    analyticAt_snd
  have hScaleScaled : AnalyticAt ℝ
      (fun pt : ScaledPoint r ↦ coefficientScale pt.2) base :=
    hScaleAnalytic.comp (f := fun pt : ScaledPoint r ↦ pt.2) ht
  have hassembledNormal : AnalyticAt ℝ
      (fun pt : ScaledPoint r ↦
        twoRestartCurrentRescaledRetainedCore source pt.1 +
          (1 + pt.2) • coefficientCore pt) base :=
    hnormal.add ((analyticAt_const.add ht).smul hCoreAnalytic)
  have hassembledExternal : AnalyticAt ℝ
      (fun pt : ScaledPoint r ↦ fun g : Fin 2 ↦
        coefficientScale pt.2 + coefficientLog pt g) base := by
    apply AnalyticAt.pi
    intro g
    let proj : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) g
    exact hScaleScaled.add ((proj.analyticAt _).comp hLogAnalytic)
  let extension : ScaledPoint r → State r := fun pt ↦
    twoRestartStateOfRecoveryNormalExternal source
      (coefficientA pt)
      (twoRestartCurrentRescaledRetainedCore source pt.1 +
        (1 + pt.2) • coefficientCore pt)
      (fun g ↦ coefficientScale pt.2 + coefficientLog pt g)
  refine ⟨extension, ?_, ?_⟩
  · change AnalyticAt ℝ
      ((scalarHopfStateJoinCLM source.restart_ge_two) ∘
        fun pt : ScaledPoint r ↦
          (((coefficientA pt,
            (twoRestartCurrentRescaledRetainedCore source pt.1 +
              (1 + pt.2) • coefficientCore pt)
                (twoRestartNormalUIndex source.restart_ge_two)),
            ((fun j ↦
                (twoRestartCurrentRescaledRetainedCore source pt.1 +
                  (1 + pt.2) • coefficientCore pt)
                    (twoRestartNormalBIndex source.restart_ge_two j)),
              fun g ↦ coefficientScale pt.2 + coefficientLog pt g)))) base
    have hU : AnalyticAt ℝ
        (fun pt : ScaledPoint r ↦
          (twoRestartCurrentRescaledRetainedCore source pt.1 +
            (1 + pt.2) • coefficientCore pt)
              (twoRestartNormalUIndex source.restart_ge_two)) base := by
      let proj : CoreDisplacement r →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ)
          (twoRestartNormalUIndex source.restart_ge_two)
      exact (proj.analyticAt _).comp hassembledNormal
    have hB : AnalyticAt ℝ
        (fun pt : ScaledPoint r ↦ fun j ↦
          (twoRestartCurrentRescaledRetainedCore source pt.1 +
            (1 + pt.2) • coefficientCore pt)
              (twoRestartNormalBIndex source.restart_ge_two j)) base := by
      apply AnalyticAt.pi
      intro j
      let proj : CoreDisplacement r →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ)
          (twoRestartNormalBIndex source.restart_ge_two j)
      exact (proj.analyticAt _).comp hassembledNormal
    exact ((scalarHopfStateJoinCLM source.restart_ge_two).analyticAt _).comp
      ((hAanalytic.prod hU).prod (hB.prod hassembledExternal))
  · have htendsto : Tendsto (fun pt : ScaledPoint r ↦ pt.2)
        (nhds base) (nhds 0) := ht.continuousAt
    filter_upwards [hAeq, hCoreEq, hLogEq,
      htendsto.eventually hScaleEq] with pt hApt hCorePt hLogPt hScalePt
    refine ⟨?_, ?_, ?_⟩
    · simpa [extension] using hApt
    · rw [twoRestartStateOfRecoveryNormalExternal_normal]
      rw [add_sub_cancel_left]
      rw [hCorePt]
      simp only [smul_smul]
      rw [mul_comm (1 + pt.2)]
    · funext g
      have hg := hLogPt g
      rw [twoRestartStateOfRecoveryNormalExternal_external]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hScalePt, hg]
      ring

end

end ProofProject
