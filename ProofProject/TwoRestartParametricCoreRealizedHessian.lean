module

public import ProofProject.TwoRestartParametricCoreHessian

@[expose] public section


/-!
# Realized quadratic vector for the core increment

The joint return defines its `U²` coefficient through the retained
`beta` and `qTwo` functions. This module converts the projected joint
Hessian into that packed core coefficient vector.
-/

namespace ProofProject

noncomputable section

local notation "State" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))
local notation "CoreDisplacement" => (fun r : ℕ ↦ (Fin r → ℝ))

/-- Pack the stored `beta/qTwo` coefficient into the moving core order
`(U,B₀...,B_{r-2})`. -/
def twoRestartCurrentStoredCoreQuadraticVector
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (qa : ℝ × ℝ) : CoreDisplacement r :=
  twoRestartNormalVectorCLM source
    (scalarHopfStateJoin source.restart_ge_two 0 (source.germ.beta qa)
      (source.germ.qTwo qa) 0)

/-- Pointwise coefficient recognition: if the stored scalar coefficients
are the actual joint-return coefficients, the half projected pure-normal
Hessian is their packed core vector. -/
theorem twoRestartJointReturn_halfNormalProjection_eq_stored
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (jointReturn : TwoRestartParameterState r → State r)
    (qa : ℝ × ℝ)
    (hbeta : source.germ.beta qa =
      twoRestartActualBetaOfJointReturn source jointReturn qa)
    (hqTwo : source.germ.qTwo qa =
      twoRestartActualQTwoOfJointReturn source jointReturn qa) :
    (2 : ℝ)⁻¹ • twoRestartNormalVectorCLM source
        (twoRestartJointReturnSecondNormalDerivative source
          jointReturn (twoRestartQuadraticCoefficientBase source qa)) =
      twoRestartCurrentStoredCoreQuadraticVector source qa := by
  rw [← map_smul]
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
    have hidx : Fin.cast
        (by have hr := source.restart_ge_four; omega)
        (Fin.castAdd (r - 1) (⟨0, by omega⟩ : Fin 1)) =
        twoRestartNormalUIndex source.restart_ge_two := by
      apply Fin.ext
      rfl
    rw [hidx]
    simp only [twoRestartNormalVectorCLM_apply,
      twoRestartNormalVector_zero,
      twoRestartCurrentStoredCoreQuadraticVector]
    rw [hbeta]
    rfl
  · intro j
    have hidx : Fin.cast
        (by have hr := source.restart_ge_four; omega) (Fin.natAdd 1 j) =
        twoRestartNormalBIndex source.restart_ge_two j := by
      apply Fin.ext
      simp [twoRestartNormalBIndex]
      omega
    rw [hidx]
    simp only [twoRestartNormalVectorCLM_apply,
      twoRestartNormalVector_succ,
      twoRestartCurrentStoredCoreQuadraticVector]
    rw [hqTwo]
    rw [scalarHopfStateB_stateJoin]
    rfl

/-- At every locally realized sheet point, the pure-normal Hessian of the
moving core increment has exactly the stored source coefficient. -/
theorem twoRestartCurrentParametricCoreIncrement_halfHessian_eq_stored
    {r : ℕ}
    (configuration : TwoRestartRealizedRegularHopfConfiguration r)
    (qa : ℝ × ℝ)
    (hfiber : AnalyticAt ℝ
      (twoRestartCurrentParametricCoreIncrement
        configuration.regular.source configuration.regular.phase_coprime qa) 0)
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
    (2 : ℝ)⁻¹ •
        (fderiv ℝ (fderiv ℝ
          (twoRestartCurrentParametricCoreIncrement
            configuration.regular.source configuration.regular.phase_coprime qa)) 0)
          (twoRestartCurrentCoreNormalBasis configuration.regular.source)
          (twoRestartCurrentCoreNormalBasis configuration.regular.source) =
      twoRestartCurrentStoredCoreQuadraticVector
        configuration.regular.source qa := by
  rw [twoRestartCurrentParametricCoreIncrement_secondFDeriv_pureNormal
    configuration.regular qa hfiber hjoint]
  exact twoRestartJointReturn_halfNormalProjection_eq_stored
    configuration.regular.source
    (twoRestartCurrentIntrinsicPhysicalJointReturn
      configuration.regular.source configuration.regular.phase_coprime)
    qa hcoeff.1 hcoeff.2

end

end ProofProject
