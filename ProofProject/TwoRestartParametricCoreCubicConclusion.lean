module

public import ProofProject.TwoRestartParametricCoreRealizedHessian
public import ProofProject.AnalyticDistinguishedColumnCubic

@[expose] public section


/-!
# Cubic core remainder for a realized return

This is the pointwise assembly theorem. The separate regular-collar module
supplies the fixed tangent sheet and stable distinguished derivative column;
the realized Hessian module supplies the pure `U²` coefficient.
-/

namespace ProofProject

noncomputable section

open Asymptotics Filter

local notation "CoreDisplacement" => (fun r : ℕ ↦ (Fin r → ℝ))

/-- Once the regular fixed-sheet and stable-column facts hold, subtracting
the realized source `U²` coefficient leaves a cubic core remainder. -/
theorem twoRestartCurrentParametricCoreIncrement_sub_stored_isBigO_cubic
    {r : ℕ}
    (configuration : TwoRestartRealizedRegularHopfConfiguration r)
    (qa : ℝ × ℝ)
    (hfiber : AnalyticAt ℝ
      (twoRestartCurrentParametricCoreIncrement
        configuration.regular.source configuration.regular.phase_coprime qa) 0)
    (hzero : twoRestartCurrentParametricCoreIncrement
      configuration.regular.source configuration.regular.phase_coprime qa 0 = 0)
    (hfirst : fderiv ℝ
      (twoRestartCurrentParametricCoreIncrement
        configuration.regular.source configuration.regular.phase_coprime qa) 0 = 0)
    (htangent : ∀ t : CoreDisplacement r,
      t ⟨0, by have hr := configuration.regular.source.restart_ge_four; omega⟩ = 0 →
      (fun s : ℝ ↦ twoRestartCurrentParametricCoreIncrement
        configuration.regular.source configuration.regular.phase_coprime qa
          (s • t)) =ᶠ[nhds 0] fun _ ↦ 0)
    (hstable : ∀ᶠ x in nhds (0 : CoreDisplacement r),
      x ⟨0, by have hr := configuration.regular.source.restart_ge_four; omega⟩ = 0 →
        (fderiv ℝ
          (twoRestartCurrentParametricCoreIncrement
            configuration.regular.source configuration.regular.phase_coprime qa)
          x) (twoRestartCurrentCoreNormalBasis
            configuration.regular.source) = 0)
    (hjoint : AnalyticAt ℝ
      (twoRestartCurrentIntrinsicPhysicalJointReturn
        configuration.regular.source configuration.regular.phase_coprime)
      (twoRestartQuadraticCoefficientBase
        configuration.regular.source qa))
    (hcoeff : configuration.regular.source.germ.beta qa =
        twoRestartActualBetaOfJointReturn configuration.regular.source
          (twoRestartCurrentIntrinsicPhysicalJointReturn
            configuration.regular.source configuration.regular.phase_coprime) qa ∧
      configuration.regular.source.germ.qTwo qa =
        twoRestartActualQTwoOfJointReturn configuration.regular.source
          (twoRestartCurrentIntrinsicPhysicalJointReturn
            configuration.regular.source configuration.regular.phase_coprime) qa) :
    (fun x : CoreDisplacement r ↦
      twoRestartCurrentParametricCoreIncrement
          configuration.regular.source configuration.regular.phase_coprime qa x -
        x ⟨0, by have hr := configuration.regular.source.restart_ge_four; omega⟩ ^ 2 •
          twoRestartCurrentStoredCoreQuadraticVector
            configuration.regular.source qa) =O[nhds 0]
      (fun x : CoreDisplacement r ↦ ‖x‖ ^ 3) := by
  let source := configuration.regular.source
  let f := twoRestartCurrentParametricCoreIncrement source
    configuration.regular.phase_coprime qa
  let v := twoRestartCurrentStoredCoreQuadraticVector source qa
  have hpure : (2 : ℝ)⁻¹ •
      (fderiv ℝ (fderiv ℝ f) 0)
        (Pi.single ⟨0, by have hr := source.restart_ge_four; omega⟩ 1)
        (Pi.single ⟨0, by have hr := source.restart_ge_four; omega⟩ 1) = v := by
    simpa only [source, f, v, twoRestartCurrentCoreNormalBasis] using
      twoRestartCurrentParametricCoreIncrement_halfHessian_eq_stored
        configuration qa hfiber hjoint hcoeff
  simpa only [source, f, v,
    twoRestartCurrentCoreNormalBasis] using
      analytic_sub_pureDistinguishedQuadratic_isBigO_cubic
        (by have hr := configuration.regular.source.restart_ge_four; omega)
        f v hfiber hzero hfirst htangent hstable hpure

end

end ProofProject
