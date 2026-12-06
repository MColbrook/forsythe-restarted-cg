module

public import ProofProject.ContinuousCurveVolterra
public import Mathlib.Topology.Algebra.Order.Floor

@[expose] public section


/-!
# Periodic extension of a closed unit-interval curve

An exact shooting profile is represented on normalized time `[0,1]` and has
equal endpoints.  Fractional-part gluing turns it into a continuous real-time
periodic profile.  This small bridge is used after the shooting step and
before harmonic-mesh shadowing.
-/

namespace ProofProject

noncomputable section

/-- Extend a unit-interval curve by gluing its endpoints once per unit time. -/
def periodicUnitCurveExtension
    {E : Type*} [TopologicalSpace E] (x : C(UnitTime, E)) (t : ℝ) : E :=
  extendUnitCurve x (Int.fract t)

theorem periodicUnitCurveExtension_periodic
    {E : Type*} [TopologicalSpace E] (x : C(UnitTime, E)) :
    Function.Periodic (periodicUnitCurveExtension x) 1 := by
  intro t
  unfold periodicUnitCurveExtension
  rw [Int.fract_periodic ℝ t]

theorem periodicUnitCurveExtension_continuous
    {E : Type*} [TopologicalSpace E] (x : C(UnitTime, E))
    (hend : x ⟨0, by constructor <;> norm_num⟩ =
      x ⟨1, by constructor <;> norm_num⟩) :
    Continuous (periodicUnitCurveExtension x) := by
  have hcontinuous : ContinuousOn (extendUnitCurve x) (Set.Icc 0 1) :=
    (continuous_extendUnitCurve x).continuousOn
  have hends : extendUnitCurve x 0 = extendUnitCurve x 1 := by
    unfold extendUnitCurve
    have hzero : unitTimeProj 0 =
        ⟨0, by constructor <;> norm_num⟩ := by
      apply Subtype.ext
      simp [unitTimeProj]
    have hone : unitTimeProj 1 =
        ⟨1, by constructor <;> norm_num⟩ := by
      apply Subtype.ext
      simp [unitTimeProj]
    rw [hzero, hone]
    exact hend
  have h := ContinuousOn.comp_fract'' hcontinuous hends
  change Continuous (fun t : ℝ ↦ extendUnitCurve x (Int.fract t)) at h
  exact h

@[simp] theorem periodicUnitCurveExtension_zero
    {E : Type*} [TopologicalSpace E] (x : C(UnitTime, E)) :
    periodicUnitCurveExtension x 0 =
      x ⟨0, by constructor <;> norm_num⟩ := by
  unfold periodicUnitCurveExtension extendUnitCurve
  congr 1
  apply Subtype.ext
  simp [unitTimeProj]

@[simp] theorem periodicUnitCurveExtension_half
    {E : Type*} [TopologicalSpace E] (x : C(UnitTime, E)) :
    periodicUnitCurveExtension x (1 / 2) =
      x ⟨1 / 2, by constructor <;> norm_num⟩ := by
  have hfract : Int.fract (1 / 2 : ℝ) = 1 / 2 :=
    Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩
  unfold periodicUnitCurveExtension extendUnitCurve
  rw [hfract]
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by
    constructor <;> norm_num
  have hproj : unitTimeProj (1 / 2) =
      ⟨1 / 2, by constructor <;> norm_num⟩ := by
    unfold unitTimeProj
    simpa using Set.projIcc_of_mem (h := by norm_num) hmem
  rw [hproj]

/-- Rescale the normalized periodic extension to a prescribed physical
period. -/
def periodicUnitCurveExtensionAtPeriod
    {E : Type*} [TopologicalSpace E] (x : C(UnitTime, E))
    (period t : ℝ) : E :=
  periodicUnitCurveExtension x (t / period)

theorem periodicUnitCurveExtensionAtPeriod_periodic
    {E : Type*} [TopologicalSpace E] (x : C(UnitTime, E)) (period : ℝ) :
    Function.Periodic (periodicUnitCurveExtensionAtPeriod x period) period := by
  change Function.Periodic
    (fun t : ℝ ↦ periodicUnitCurveExtension x (t / period)) period
  simpa only [one_mul] using
    (periodicUnitCurveExtension_periodic x).div_const period

theorem periodicUnitCurveExtensionAtPeriod_continuous
    {E : Type*} [TopologicalSpace E] (x : C(UnitTime, E)) (period : ℝ)
    (hend : x ⟨0, by constructor <;> norm_num⟩ =
      x ⟨1, by constructor <;> norm_num⟩) :
    Continuous (periodicUnitCurveExtensionAtPeriod x period) := by
  exact (periodicUnitCurveExtension_continuous x hend).comp
    (continuous_id.div_const period)

end

end ProofProject
