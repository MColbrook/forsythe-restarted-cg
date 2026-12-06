module

public import ProofProject.TwoRestartPhysicalRecoveryWeightedJet
public import ProofProject.TwoRestartPhysicalWeightedScaling
public import ProofProject.AnalyticHadamardJetDivisionExtensions

@[expose] public section


/-!
# Analytic square division of the recovery defect

The physical recovery defect has weighted order two. This module performs
the analytic division on the actual passive `(q,z)` tube used by the final
remainder extension.
-/

namespace ProofProject

noncomputable section

open Asymptotics Filter

local notation "State" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))
local notation "CoreDisplacement" => (fun r : ℕ ↦ (Fin r → ℝ))
local notation "ExternalDisplacement" => (Fin 2 → ℝ)
local notation "WeightedDisplacement" =>
  (fun r : ℕ ↦ (CoreDisplacement r × ExternalDisplacement))
local notation "PassivePoint" => (fun r : ℕ ↦ (ℝ × State r))
local notation "ScaledPoint" => (fun r : ℕ ↦ (PassivePoint r × ℝ))

/-- Pointwise anisotropic order two of the physical recovery defect, on one
common moving parameter collar. -/
theorem twoRestartCurrentPhysicalRemainderA_weightedOrder_eventually
    {r : ℕ}
    (configuration : TwoRestartRealizedRegularHopfConfiguration r) :
    ∀ᶠ qa in nhds
        (configuration.source.parameter,
          configuration.source.germ.recovery configuration.source.parameter),
      ∀ x : CoreDisplacement r, ∀ e : ExternalDisplacement,
        (fun t : ℝ ↦ twoRestartCurrentPhysicalRemainderA
          configuration qa (t • x, t ^ 2 • e)) =O[nhds 0]
            (fun t : ℝ ↦ t ^ 2) := by
  filter_upwards [
    twoRestartCurrentPhysicalRemainders_eventually_analyticAt configuration,
    twoRestartCurrentPhysicalRemainderA_eventually_zero_coreFderiv
      configuration] with qa hsmooth hjet
  intro x e
  exact weightedQuadraticAlongScaling_of_coreFirstZero
    (twoRestartCurrentPhysicalRemainderA configuration qa)
      hsmooth.1.contDiffAt hjet.1 hjet.2 x e

private theorem twoRestartCurrentQAFromPassive_tendsto_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    Tendsto (fun p : PassivePoint r ↦ (p.1, scalarHopfStateA p.2))
      (nhds (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter))
      (nhds (source.parameter,
        source.germ.recovery source.parameter)) := by
  have h : ContinuousAt
      (fun p : PassivePoint r ↦ (p.1, scalarHopfStateA p.2))
      (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter) := by
    let proj : State r →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (0 : Fin (r + 3))
    have hA : AnalyticAt ℝ
        (fun p : PassivePoint r ↦ scalarHopfStateA p.2)
        (source.parameter,
          source.germ.equilibrium source.restart_ge_two source.parameter) := by
      change AnalyticAt ℝ (proj ∘ Prod.snd) _
      exact (proj.analyticAt _).comp analyticAt_snd
    exact (analyticAt_fst.prod hA).continuousAt
  have hv :
      (source.parameter,
        scalarHopfStateA
          (source.germ.equilibrium source.restart_ge_two source.parameter)) =
        (source.parameter, source.germ.recovery source.parameter) := by
    simp [ScalarHopfLeadingGerm.equilibrium]
  simpa only [hv] using h.tendsto

private theorem twoRestartCurrentPhysicalScaledRemainderA_face
    {r : ℕ}
    (configuration : TwoRestartRealizedRegularHopfConfiguration r) :
    ∀ᶠ p in nhds
        (configuration.source.parameter,
          configuration.source.germ.equilibrium
            configuration.source.restart_ge_two configuration.source.parameter),
      twoRestartCurrentPhysicalScaledRemainderA configuration (p, 0) = 0 := by
  have hqa := twoRestartCurrentQAFromPassive_tendsto_base
    configuration.source
  have hzero :=
    twoRestartCurrentPhysicalRemainderA_eventually_zero_coreFderiv
      configuration
  filter_upwards [hqa.eventually hzero] with p hp
  change twoRestartCurrentPhysicalRemainderA configuration
      (p.1, scalarHopfStateA p.2)
      ((0 : ℝ) •
          (twoRestartCurrentRescaledPhysicalDirection
            configuration.source p.1 p.2).1,
        (0 : ℝ) ^ 2 •
          (twoRestartCurrentRescaledPhysicalDirection
            configuration.source p.1 p.2).2) = 0
  have hwzero : (((0 : CoreDisplacement r),
      (0 : ExternalDisplacement)) : WeightedDisplacement r) = 0 := by
    ext <;> simp
  rw [zero_smul, zero_pow (by decide), zero_smul, hwzero]
  exact hp.1

private theorem weightedPhysicalCurve_hasDerivAt
    {r : ℕ} (x : CoreDisplacement r) (e : ExternalDisplacement) :
    HasDerivAt
      (fun t : ℝ ↦ ((t • x, t ^ 2 • e) : WeightedDisplacement r))
      (x, 0) 0 := by
  have hx : HasDerivAt (fun t : ℝ ↦ t • x) x 0 := by
    simpa using (hasDerivAt_id (x := (0 : ℝ))).smul_const x
  have ht2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (0 : ℝ) 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ))
  have he : HasDerivAt (fun t : ℝ ↦ t ^ 2 • e)
      (0 : ExternalDisplacement) 0 := by
    simpa using ht2.smul_const e
  exact hx.prodMk he

private theorem twoRestartCurrentPhysicalScaledRemainderA_fderiv_last
    {r : ℕ}
    (configuration : TwoRestartRealizedRegularHopfConfiguration r) :
    ∀ᶠ p in nhds
        (configuration.source.parameter,
          configuration.source.germ.equilibrium
            configuration.source.restart_ge_two configuration.source.parameter),
      fderiv ℝ (twoRestartCurrentPhysicalScaledRemainderA configuration)
        (p, 0) (0, 1) = 0 := by
  let source := configuration.source
  let p₀ : PassivePoint r :=
    (source.parameter,
      source.germ.equilibrium source.restart_ge_two source.parameter)
  have hqa := twoRestartCurrentQAFromPassive_tendsto_base source
  have hjet :=
    twoRestartCurrentPhysicalRemainderA_eventually_zero_coreFderiv
      configuration
  have hsmooth :=
    twoRestartCurrentPhysicalRemainders_eventually_analyticAt configuration
  have hscaled :=
    (twoRestartCurrentPhysicalScaledRemainders_analyticAt_base
      configuration).1
  let insert : PassivePoint r → ScaledPoint r := fun p ↦ (p, 0)
  have hinsert : Tendsto insert (nhds p₀) (nhds (p₀, 0)) := by
    change ContinuousAt insert p₀
    dsimp only [insert]
    fun_prop
  filter_upwards [hqa.eventually hjet, hqa.eventually hsmooth,
      hinsert.eventually hscaled.eventually_analyticAt] with p hp hs hg
  let qa : ℝ × ℝ := (p.1, scalarHopfStateA p.2)
  let x := (twoRestartCurrentRescaledPhysicalDirection
    source p.1 p.2).1
  let e := (twoRestartCurrentRescaledPhysicalDirection
    source p.1 p.2).2
  let curve : ℝ → WeightedDisplacement r := fun t ↦ (t • x, t ^ 2 • e)
  have hcurve : HasDerivAt curve (x, 0) 0 := by
    simpa only [curve] using weightedPhysicalCurve_hasDerivAt x e
  have hcurveZero : curve 0 = 0 := by
    ext <;> simp [curve]
  have hcomp : HasDerivAt
      (fun t ↦ twoRestartCurrentPhysicalRemainderA
        configuration qa (curve t)) 0 0 := by
    have hc := hs.1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hcurve hcurveZero.symm
    rw [hp.2 x] at hc
    exact hc
  calc
    fderiv ℝ (twoRestartCurrentPhysicalScaledRemainderA configuration)
        (p, 0) (0, 1) =
        deriv (fun t ↦ twoRestartCurrentPhysicalScaledRemainderA
          configuration (p, t)) 0 := by
      simpa [ContinuousLinearMap.comp_apply] using
        AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice hg
    _ = 0 := by
      change deriv (fun t ↦ twoRestartCurrentPhysicalRemainderA
        configuration qa (curve t)) 0 = 0
      exact hcomp.deriv

/-- The recovery defect admits a joint analytic quadratic coefficient on
the actual `(q,z,t)` tube. -/
theorem exists_twoRestartCurrentPhysicalRemainderA_weightedCoefficient
    {r : ℕ}
    (configuration : TwoRestartRealizedRegularHopfConfiguration r) :
    ∃ coefficient : ScaledPoint r → ℝ,
      AnalyticAt ℝ coefficient
          ((configuration.source.parameter,
            configuration.source.germ.equilibrium
              configuration.source.restart_ge_two configuration.source.parameter), 0) ∧
        ∀ᶠ pt in nhds
            ((configuration.source.parameter,
              configuration.source.germ.equilibrium
                configuration.source.restart_ge_two configuration.source.parameter), 0),
          twoRestartCurrentPhysicalScaledRemainderA configuration pt =
            pt.2 ^ 2 * coefficient pt := by
  exact exists_analyticAt_sq_factor_last_at
    (twoRestartCurrentPhysicalScaledRemainders_analyticAt_base
      configuration).1
    (twoRestartCurrentPhysicalScaledRemainderA_face configuration)
    (twoRestartCurrentPhysicalScaledRemainderA_fderiv_last configuration)

end

end ProofProject
