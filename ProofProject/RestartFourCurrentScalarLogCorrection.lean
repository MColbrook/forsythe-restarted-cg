module

public import ProofProject.AnalyticHadamardJetDivisionExtensions
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section


/-!
# Analytic coefficient for the scalar logarithmic scale correction

The external coordinates contain
`2 * (log (1+t) - t)`. Its constant and linear terms vanish, so it has an
analytic quadratic quotient at `t = 0`.
-/

namespace ProofProject

noncomputable section

open Filter Set

def restartFourScalarLogScaleCorrection (t : ℝ) : ℝ :=
  2 * (Real.log (1 + t) - t)

private def restartFourScalarLogScaleCorrectionJoint
    (pt : ℝ × ℝ) : ℝ :=
  restartFourScalarLogScaleCorrection pt.2

private theorem restartFourScalarLogScaleCorrectionJoint_analyticAt :
    AnalyticAt ℝ restartFourScalarLogScaleCorrectionJoint (0, 0) := by
  have harg : AnalyticAt ℝ (fun pt : ℝ × ℝ ↦ 1 + pt.2) (0, 0) :=
    analyticAt_const.add analyticAt_snd
  have hvalue : (fun pt : ℝ × ℝ ↦ 1 + pt.2) (0, 0) = 1 := by
    norm_num
  have hlog : AnalyticAt ℝ
      (fun pt : ℝ × ℝ ↦ Real.log (1 + pt.2)) (0, 0) := by
    have ht := (analyticAt_log (show 0 < (1 : ℝ) by norm_num)).comp_of_eq
      harg hvalue
    simpa only [Function.comp_def] using ht
  exact analyticAt_const.mul (hlog.sub analyticAt_snd)

private theorem restartFourScalarLogScaleCorrectionJoint_face :
    ∀ᶠ p in nhds (0 : ℝ),
      restartFourScalarLogScaleCorrectionJoint (p, 0) = 0 := by
  filter_upwards [] with p
  norm_num [restartFourScalarLogScaleCorrectionJoint,
    restartFourScalarLogScaleCorrection]

private theorem restartFourScalarLogScaleCorrectionJoint_fderiv :
    ∀ᶠ p in nhds (0 : ℝ),
      fderiv ℝ restartFourScalarLogScaleCorrectionJoint (p, 0) (0, 1) = 0 := by
  have hanalytic := restartFourScalarLogScaleCorrectionJoint_analyticAt
  let insert : ℝ → ℝ × ℝ := fun p ↦ (p, 0)
  have hinsert : Tendsto insert (nhds 0) (nhds (0, 0)) := by
    change ContinuousAt insert 0
    dsimp only [insert]
    fun_prop
  filter_upwards [hinsert.eventually hanalytic.eventually_analyticAt] with p hp
  have hslice : (fun t ↦ restartFourScalarLogScaleCorrectionJoint (p, t)) =
      restartFourScalarLogScaleCorrection := by
    rfl
  calc
    fderiv ℝ restartFourScalarLogScaleCorrectionJoint (p, 0) (0, 1) =
        deriv (fun t ↦ restartFourScalarLogScaleCorrectionJoint (p, t)) 0 := by
      simpa [ContinuousLinearMap.comp_apply] using
        AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice hp
    _ = deriv restartFourScalarLogScaleCorrection 0 := by rw [hslice]
    _ = 0 := by
      have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) 1 0 := by
        have hbase := Real.hasDerivAt_log
          (show (1 + 0 : ℝ) ≠ 0 by norm_num)
        have hbase' : HasDerivAt Real.log 1 (1 + 0) :=
          hbase.congr_deriv (by norm_num)
        exact hbase'.comp_const_add 1 0
      have ht : HasDerivAt restartFourScalarLogScaleCorrection 0 0 := by
        unfold restartFourScalarLogScaleCorrection
        refine (((hlog.sub (hasDerivAt_id (x := (0 : ℝ)))).const_mul 2).congr_deriv
          (by norm_num)).congr_of_eventuallyEq ?_
        filter_upwards [] with t
        rfl
      exact ht.deriv

/-- A single analytic quadratic coefficient for the scalar scale correction. -/
theorem exists_restartFourScalarLogScaleCorrection_coefficient :
    ∃ coefficient : ℝ → ℝ,
      AnalyticAt ℝ coefficient 0 ∧
        ∀ᶠ t in nhds 0,
          restartFourScalarLogScaleCorrection t = t ^ 2 * coefficient t := by
  obtain ⟨coefficient, hcoefficient, heq⟩ :=
    exists_analyticAt_sq_factor_last_at
      restartFourScalarLogScaleCorrectionJoint_analyticAt
      restartFourScalarLogScaleCorrectionJoint_face
      restartFourScalarLogScaleCorrectionJoint_fderiv
  refine ⟨fun t ↦ coefficient (0, t), ?_, ?_⟩
  · exact hcoefficient.comp
      (f := fun t : ℝ ↦ ((0 : ℝ), t)) (analyticAt_const.prod analyticAt_id)
  · let insert : ℝ → ℝ × ℝ := fun t ↦ (0, t)
    have hinsert : Tendsto insert (nhds 0) (nhds (0, 0)) := by
      change ContinuousAt insert 0
      dsimp only [insert]
      fun_prop
    filter_upwards [hinsert.eventually heq] with t ht
    simpa [restartFourScalarLogScaleCorrectionJoint] using ht

end

end ProofProject
