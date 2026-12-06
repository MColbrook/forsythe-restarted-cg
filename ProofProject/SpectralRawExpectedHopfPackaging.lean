module

public import ProofProject.SpectralRawLeadingDerivative
public import ProofProject.SpectralExpectedHopfFamilyPackaging

@[expose] public section


/-!
# Hopf packaging directly from raw scalar leading data

This is the noncircular seam used by degree elevation. Analytic scalar data
first determine their actual state-derivative matrix; the checked raw
derivative theorem identifies its critical value with the generic block, and the expected-characteristic package then supplies the visible
Hopf seed and characteristic germ.
-/

namespace ProofProject

noncomputable section

open Filter Matrix

namespace SpectralRawLeadingData

/-- Package an analytic raw leading field once its actual derivative germ
has the source's expected characteristic and transverse functional. -/
def analyticVisibleHopfSeedAndCharacteristic {r : ℕ}
    (data : SpectralRawLeadingData r) (hr : 4 ≤ r)
    (parameter : ℝ)
    (hfield : AnalyticAt ℝ
      (fun qz : ℝ × (Fin (r + 3) → ℝ) ↦ data.stateMap qz.1 qz.2)
      (parameter, data.germ.equilibrium data.restart_ge_two parameter))
    (hequilibrium : AnalyticAt ℝ
      (data.germ.equilibrium data.restart_ge_two) parameter)
    (hequilibriumZero : ∀ᶠ q in nhds parameter,
      data.stateMap q (data.germ.equilibrium data.restart_ge_two q) = 0)
    (htangent : ∀ g : Fin 2, ∀ j : Fin (r - 1),
      DifferentiableAt ℝ (fun a ↦ data.germ.tangent parameter a g j)
        (data.germ.recovery parameter))
    (hkappa : data.kappa parameter ≠ 0)
    (thetaTrace thetaConstant : ℝ → ℝ)
    (hcharacteristic : ∀ᶠ mu in nhds 0,
      (data.centeredStateDerivativeMatrix parameter mu).charpoly =
        scalarHopfExpectedCharpoly r
          (thetaTrace mu) (thetaConstant mu))
    (htraceAnalytic : AnalyticAt ℝ thetaTrace 0)
    (hconstantAnalytic : AnalyticAt ℝ thetaConstant 0)
    (hdiscriminant : scalarHopfThetaDiscriminant
      (thetaTrace 0) (thetaConstant 0) < 0)
    (hfunctional : scalarHopfFunctionalFromTheta
      (thetaTrace 0) (thetaConstant 0) = 0)
    (huniversal :
      (spectralGenericCriticalThetaMatrix
        (data.kappa parameter) (data.pLinear parameter)
        (data.qLinear parameter) (data.weightedNormal parameter)
        (data.weightedTangent parameter) (data.ell parameter)
        (data.dLinear parameter)).mulVec
          spectralCriticalUniversalThetaVector =
        (2 : ℝ) • spectralCriticalUniversalThetaVector)
    (hcrossing : deriv (fun mu ↦
      scalarHopfFunctionalFromTheta
        (thetaTrace mu) (thetaConstant mu)) 0 ≠ 0) :
    Σ seed : AnalyticVisibleHopfFamilySeed (r + 3),
      SpectralHopfCharacteristicGerm r seed := by
  have hfieldState : AnalyticAt ℝ (data.stateMap parameter)
      (data.germ.equilibrium data.restart_ge_two parameter) := by
    have hinsert : AnalyticAt ℝ
        (fun z : Fin (r + 3) → ℝ ↦ (parameter, z))
        (data.germ.equilibrium data.restart_ge_two parameter) :=
      analyticAt_const.prod analyticAt_id
    change AnalyticAt ℝ
      ((fun qz : ℝ × (Fin (r + 3) → ℝ) ↦
        data.stateMap qz.1 qz.2) ∘ fun z ↦ (parameter, z)) _
    exact hfield.comp hinsert
  have hstate : HasFDerivAt (data.stateMap parameter)
      (((data.centeredStateDerivativeMatrix parameter 0).toLin'
        ).toContinuousLinearMap)
      (data.germ.equilibrium data.restart_ge_two parameter) := by
    simp only [centeredStateDerivativeMatrix, add_zero]
    rw [stateDerivativeMatrix_toLin]
    exact hfieldState.differentiableAt.hasFDerivAt
  have hcenteredDerivative :
      parameterizedStateFDeriv
        (fun mux ↦ data.stateMap (parameter + mux.1)
          (data.germ.equilibrium data.restart_ge_two
              (parameter + mux.1) + mux.2)) =ᶠ[nhds 0]
        fun mu ↦
          (((data.centeredStateDerivativeMatrix parameter mu).toLin'
            ).toContinuousLinearMap) :=
    Filter.Eventually.of_forall fun mu ↦
      data.parameterizedStateFDeriv_centered_eq_matrix parameter mu
  have hblock : spectralBlockReindexMatrix
      (Nat.le_trans (by omega : 1 ≤ 2) data.restart_ge_two)
      (data.centeredStateDerivativeMatrix parameter 0) =
        spectralGenericBlockJacobian
          (data.kappa parameter) (data.pLinear parameter)
          (data.qLinear parameter) (data.weightedNormal parameter)
          (data.weightedTangent parameter) (data.ell parameter)
          (data.dLinear parameter) := by
    simpa only [centeredStateDerivativeMatrix, add_zero, blockJacobian] using
      data.blockReindex_stateDerivative_eq_blockJacobian
        parameter hfieldState.differentiableAt htangent
  exact analyticVisibleHopfSeedAndCharacteristicOfReindexedGenericBlock
    hr
    (fun qz ↦ data.stateMap qz.1 qz.2)
    (data.germ.equilibrium data.restart_ge_two)
    parameter (data.centeredStateDerivativeMatrix parameter)
    thetaTrace thetaConstant
    (data.kappa parameter) (data.pLinear parameter)
    (data.qLinear parameter) (data.weightedNormal parameter)
    (data.weightedTangent parameter) (data.ell parameter)
    (data.dLinear parameter)
    hfield hequilibrium hequilibriumZero hstate hcenteredDerivative
    hblock hkappa hcharacteristic htraceAnalytic hconstantAnalytic
    hdiscriminant hfunctional huniversal hcrossing

end SpectralRawLeadingData

end

end ProofProject
