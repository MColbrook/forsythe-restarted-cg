module

public import ProofProject.TwoRestartPhysicalCoreWeightedJet
public import ProofProject.TwoRestartPhysicalWeightedScaling
public import ProofProject.AnalyticHadamardJetDivisionExtensions

@[expose] public section


/-!
# Analytic cubic division of the core physical defect

This module treats the generic division step from the exact external-column
calculation. Once all first derivatives of the physical core defect vanish,
the realized cubic zero-external face upgrades the anisotropic scaling to
order three and gives a joint analytic cubic coefficient.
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

/-- Full first-jet cancellation plus the realized zero-external cubic face
imply anisotropic order three. -/
theorem twoRestartCurrentPhysicalRemainderCore_weightedOrder_eventually_of_fderiv_zero
    {r : ℕ}
    (configuration : TwoRestartRealizedRegularHopfConfiguration r)
    (hfirst : ∀ᶠ qa in nhds
        (configuration.source.parameter,
          configuration.source.germ.recovery configuration.source.parameter),
      ∀ w : WeightedDisplacement r,
        (fderiv ℝ
          (twoRestartCurrentPhysicalRemainderCore configuration qa) 0) w = 0) :
    ∀ᶠ qa in nhds
        (configuration.source.parameter,
          configuration.source.germ.recovery configuration.source.parameter),
      ∀ x : CoreDisplacement r, ∀ e : ExternalDisplacement,
        (fun t : ℝ ↦ twoRestartCurrentPhysicalRemainderCore
          configuration qa (t • x, t ^ 2 • e)) =O[nhds 0]
            (fun t : ℝ ↦ t ^ 3) := by
  filter_upwards [
    twoRestartCurrentPhysicalRemainders_eventually_analyticAt configuration,
    twoRestartCurrentPhysicalRemainderCore_eventually_zero_coreFderiv
      configuration,
    twoRestartCurrentPhysicalRemainderCore_zeroExternal_isBigO_cubic_eventually
      configuration,
    hfirst] with qa hsmooth hzero hcubic hjet
  intro x e
  exact weightedCubicAlongScaling_of_coreCubic
    (twoRestartCurrentPhysicalRemainderCore configuration qa)
      hsmooth.2.contDiffAt hzero.1 hjet hcubic x e

private theorem twoRestartCurrentCoreQAFromPassive_tendsto_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    Tendsto (fun p : PassivePoint r ↦ (p.1, scalarHopfStateA p.2))
      (nhds (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter))
      (nhds (source.parameter,
        source.germ.recovery source.parameter)) := by
  let proj : State r →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (0 : Fin (r + 3))
  have hA : AnalyticAt ℝ
      (fun p : PassivePoint r ↦ scalarHopfStateA p.2)
      (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter) := by
    change AnalyticAt ℝ (proj ∘ Prod.snd) _
    exact (proj.analyticAt _).comp analyticAt_snd
  have h := (analyticAt_fst.prod hA).continuousAt.tendsto
  have hv :
      (source.parameter,
        scalarHopfStateA
          (source.germ.equilibrium source.restart_ge_two source.parameter)) =
        (source.parameter, source.germ.recovery source.parameter) := by
    simp [ScalarHopfLeadingGerm.equilibrium]
  simpa only [hv] using h

private theorem twoRestartCurrentPhysicalScaledRemainderCore_face
    {r : ℕ}
    (configuration : TwoRestartRealizedRegularHopfConfiguration r) :
    ∀ᶠ p in nhds
        (configuration.source.parameter,
          configuration.source.germ.equilibrium
            configuration.source.restart_ge_two configuration.source.parameter),
      twoRestartCurrentPhysicalScaledRemainderCore configuration (p, 0) = 0 := by
  have hqa := twoRestartCurrentCoreQAFromPassive_tendsto_base
    configuration.source
  have hzero :=
    twoRestartCurrentPhysicalRemainderCore_eventually_zero_coreFderiv
      configuration
  filter_upwards [hqa.eventually hzero] with p hp
  change twoRestartCurrentPhysicalRemainderCore configuration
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

private theorem twoRestartCurrentPhysicalScaledRemainderCore_fderiv_last
    {r : ℕ}
    (configuration : TwoRestartRealizedRegularHopfConfiguration r)
    (hfirst : ∀ᶠ qa in nhds
        (configuration.source.parameter,
          configuration.source.germ.recovery configuration.source.parameter),
      ∀ w : WeightedDisplacement r,
        (fderiv ℝ
          (twoRestartCurrentPhysicalRemainderCore configuration qa) 0) w = 0) :
    ∀ᶠ p in nhds
        (configuration.source.parameter,
          configuration.source.germ.equilibrium
            configuration.source.restart_ge_two configuration.source.parameter),
      fderiv ℝ (twoRestartCurrentPhysicalScaledRemainderCore configuration)
        (p, 0) (0, 1) = 0 := by
  let source := configuration.source
  let p₀ : PassivePoint r :=
    (source.parameter,
      source.germ.equilibrium source.restart_ge_two source.parameter)
  have hqa := twoRestartCurrentCoreQAFromPassive_tendsto_base source
  have hsmooth :=
    twoRestartCurrentPhysicalRemainders_eventually_analyticAt configuration
  have hscaled :=
    (twoRestartCurrentPhysicalScaledRemainders_analyticAt_base
      configuration).2
  let insert : PassivePoint r → ScaledPoint r := fun p ↦ (p, 0)
  have hinsert : Tendsto insert (nhds p₀) (nhds (p₀, 0)) := by
    change ContinuousAt insert p₀
    dsimp only [insert]
    fun_prop
  filter_upwards [hqa.eventually hfirst, hqa.eventually hsmooth,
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
      (fun t ↦ twoRestartCurrentPhysicalRemainderCore
        configuration qa (curve t)) 0 0 := by
    have hc := hs.2.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hcurve hcurveZero.symm
    rw [hp (x, 0)] at hc
    exact hc
  have hinsertLine : HasDerivAt (fun t : ℝ ↦ (p, t)) (0, 1) 0 :=
    (hasDerivAt_const 0 p).prodMk (hasDerivAt_id (x := (0 : ℝ)))
  have hchain : HasDerivAt
      (fun t ↦ twoRestartCurrentPhysicalScaledRemainderCore
        configuration (p, t))
      ((fderiv ℝ
        (twoRestartCurrentPhysicalScaledRemainderCore configuration)
          (p, 0)) (0, 1)) 0 :=
    hg.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hinsertLine
  have hcomp' : HasDerivAt
      (fun t ↦ twoRestartCurrentPhysicalScaledRemainderCore
        configuration (p, t)) 0 0 := by
    simpa only [twoRestartCurrentPhysicalScaledRemainderCore,
      twoRestartCurrentPhysicalWeightedScaleInput, qa, curve, x, e,
      source] using hcomp
  exact hchain.unique hcomp'

private theorem twoRestartCurrentPhysicalScaledRemainderCore_cubic_last
    {r : ℕ}
    (configuration : TwoRestartRealizedRegularHopfConfiguration r)
    (horder : ∀ᶠ qa in nhds
        (configuration.source.parameter,
          configuration.source.germ.recovery configuration.source.parameter),
      ∀ x : CoreDisplacement r, ∀ e : ExternalDisplacement,
        (fun t : ℝ ↦ twoRestartCurrentPhysicalRemainderCore
          configuration qa (t • x, t ^ 2 • e)) =O[nhds 0]
            (fun t : ℝ ↦ t ^ 3)) :
    ∀ᶠ p in nhds
        (configuration.source.parameter,
          configuration.source.germ.equilibrium
            configuration.source.restart_ge_two configuration.source.parameter),
      ∀ i : Fin r,
        (fun t : ℝ ↦ twoRestartCurrentPhysicalScaledRemainderCore
          configuration (p, t) i) =O[nhds 0] (fun t : ℝ ↦ t ^ 3) := by
  let source := configuration.source
  have hqa := twoRestartCurrentCoreQAFromPassive_tendsto_base source
  filter_upwards [hqa.eventually horder] with p hp
  intro i
  let x := (twoRestartCurrentRescaledPhysicalDirection
    source p.1 p.2).1
  let e := (twoRestartCurrentRescaledPhysicalDirection
    source p.1 p.2).2
  have h := hp x e
  let proj : CoreDisplacement r →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) i
  have hproj := (proj.isBigO_comp _ (nhds 0)).trans h
  simpa [twoRestartCurrentPhysicalScaledRemainderCore,
    twoRestartCurrentPhysicalWeightedScaleInput, proj, x, e] using hproj

/-- A full zero first jet gives a joint analytic cubic coefficient for the
packed physical core defect. -/
theorem exists_twoRestartCurrentPhysicalRemainderCore_weightedCoefficient_of_fderiv_zero
    {r : ℕ}
    (configuration : TwoRestartRealizedRegularHopfConfiguration r)
    (hfirst : ∀ᶠ qa in nhds
        (configuration.source.parameter,
          configuration.source.germ.recovery configuration.source.parameter),
      ∀ w : WeightedDisplacement r,
        (fderiv ℝ
          (twoRestartCurrentPhysicalRemainderCore configuration qa) 0) w = 0) :
    ∃ coefficient : ScaledPoint r → CoreDisplacement r,
      AnalyticAt ℝ coefficient
          ((configuration.source.parameter,
            configuration.source.germ.equilibrium
              configuration.source.restart_ge_two configuration.source.parameter), 0) ∧
        ∀ᶠ pt in nhds
            ((configuration.source.parameter,
              configuration.source.germ.equilibrium
                configuration.source.restart_ge_two configuration.source.parameter), 0),
          twoRestartCurrentPhysicalScaledRemainderCore configuration pt =
            pt.2 ^ 3 • coefficient pt := by
  let base : ScaledPoint r :=
    ((configuration.source.parameter,
      configuration.source.germ.equilibrium
        configuration.source.restart_ge_two configuration.source.parameter), 0)
  have horder :=
    twoRestartCurrentPhysicalRemainderCore_weightedOrder_eventually_of_fderiv_zero
      configuration hfirst
  have hface := twoRestartCurrentPhysicalScaledRemainderCore_face configuration
  have hlinear :=
    twoRestartCurrentPhysicalScaledRemainderCore_fderiv_last
      configuration hfirst
  have hcubic :=
    twoRestartCurrentPhysicalScaledRemainderCore_cubic_last
      configuration horder
  have hanalytic :=
    (twoRestartCurrentPhysicalScaledRemainders_analyticAt_base
      configuration).2
  let insert : PassivePoint r → ScaledPoint r := fun p ↦ (p, 0)
  have hinsert : Tendsto insert (nhds base.1) (nhds base) := by
    change ContinuousAt insert base.1
    dsimp only [insert, base]
    fun_prop
  have hlinearCoord : ∀ᶠ p in nhds base.1, ∀ i : Fin r,
      (fderiv ℝ
        (fun pt ↦ twoRestartCurrentPhysicalScaledRemainderCore
          configuration pt i) (p, 0)) (0, 1) = 0 := by
    filter_upwards [hlinear,
      hinsert.eventually hanalytic.eventually_analyticAt] with p hp ha
    intro i
    let proj : CoreDisplacement r →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    have hc := proj.hasFDerivAt.comp (p, 0) ha.differentiableAt.hasFDerivAt
    have hfderiv : fderiv ℝ
        (fun pt ↦ twoRestartCurrentPhysicalScaledRemainderCore
          configuration pt i) (p, 0) =
        proj.comp (fderiv ℝ
          (twoRestartCurrentPhysicalScaledRemainderCore configuration)
            (p, 0)) := by
      exact hc.fderiv
    rw [hfderiv]
    simp [ContinuousLinearMap.comp_apply, hp]
  have hcoord (i : Fin r) : AnalyticAt ℝ
      (fun pt ↦ twoRestartCurrentPhysicalScaledRemainderCore
        configuration pt i) base := by
    let proj : CoreDisplacement r →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    exact (proj.analyticAt _).comp hanalytic
  choose coefficient hcoefficientAnalytic hcoefficient using fun i : Fin r ↦
    exists_analyticAt_cube_factor_last_at (hcoord i)
      (hface.mono fun p hp ↦ congrFun hp i)
      (hlinearCoord.mono fun p hp ↦ hp i)
      (hcubic.mono fun p hp ↦ hp i)
  refine ⟨fun pt i ↦ coefficient i pt, ?_, ?_⟩
  · apply AnalyticAt.pi
    exact hcoefficientAnalytic
  · have hall : ∀ᶠ pt in nhds base, ∀ i : Fin r,
        twoRestartCurrentPhysicalScaledRemainderCore configuration pt i =
          pt.2 ^ 3 * coefficient i pt := by
      rw [Filter.eventually_all]
      exact hcoefficient
    filter_upwards [hall] with pt hpt
    funext i
    simpa [Pi.smul_apply, smul_eq_mul] using hpt i

end

end ProofProject
