module

public import ProofProject.SpectralBlockReindexHopfVisibility

@[expose] public section


/-!
# Packaging an actual generic-block Hopf family

This module gives the common final step in the arbitrary-restart Hopf
construction. The inputs remain tied to the actual nonlinear field: the
matrix germ is assumed to be its centered state derivative, while its
reindexed value at the critical parameter is the block.
-/

namespace ProofProject

noncomputable section

open Filter Matrix

/-- An analytic field whose actual centered derivative has the expected
generic-block characteristic supplies both the visible Hopf seed and the
characteristic germ. -/
def analyticVisibleHopfSeedAndCharacteristicOfReindexedGenericBlock
    {r : ℕ} (hr : 4 ≤ r)
    (field : ℝ × (Fin (r + 3) → ℝ) → (Fin (r + 3) → ℝ))
    (equilibrium : ℝ → (Fin (r + 3) → ℝ))
    (parameter : ℝ)
    (M : ℝ → Matrix (Fin (r + 3)) (Fin (r + 3)) ℝ)
    (thetaTrace thetaConstant : ℝ → ℝ)
    (k p : ℝ) (q : Fin (r - 1) → ℝ) (ac : Fin 2 → ℝ)
    (W : Fin (r - 1) → Fin 2 → ℝ) (ell : Fin 2 → ℝ)
    (D : Fin 2 → Fin (r - 1) → ℝ)
    (hfield : AnalyticAt ℝ field (parameter, equilibrium parameter))
    (hequilibrium : AnalyticAt ℝ equilibrium parameter)
    (hequilibriumZero : ∀ᶠ parameter' in nhds parameter,
      field (parameter', equilibrium parameter') = 0)
    (hstate : HasFDerivAt (fun z ↦ field (parameter, z))
      (((M 0).toLin').toContinuousLinearMap) (equilibrium parameter))
    (hcenteredDerivative :
      parameterizedStateFDeriv
        (fun mux ↦ field
          (parameter + mux.1,
            equilibrium (parameter + mux.1) + mux.2)) =ᶠ[nhds 0]
        fun mu ↦ ((M mu).toLin').toContinuousLinearMap)
    (hblock : spectralBlockReindexMatrix (by omega : 1 ≤ r) (M 0) =
      spectralGenericBlockJacobian k p q ac W ell D)
    (hk : k ≠ 0)
    (hcharacteristic : ∀ᶠ mu in nhds 0,
      (M mu).charpoly =
        scalarHopfExpectedCharpoly r (thetaTrace mu) (thetaConstant mu))
    (htraceAnalytic : AnalyticAt ℝ thetaTrace 0)
    (hconstantAnalytic : AnalyticAt ℝ thetaConstant 0)
    (hdiscriminant : scalarHopfThetaDiscriminant
      (thetaTrace 0) (thetaConstant 0) < 0)
    (hfunctional : scalarHopfFunctionalFromTheta
      (thetaTrace 0) (thetaConstant 0) = 0)
    (huniversal :
      (spectralGenericCriticalThetaMatrix
        k p q ac W ell D).mulVec
          spectralCriticalUniversalThetaVector =
        (2 : ℝ) • spectralCriticalUniversalThetaVector)
    (hcrossing : deriv (fun mu ↦
      scalarHopfFunctionalFromTheta
        (thetaTrace mu) (thetaConstant mu)) 0 ≠ 0) :
    Σ seed : AnalyticVisibleHopfFamilySeed (r + 3),
      SpectralHopfCharacteristicGerm r seed := by
  let crossingSpeed := deriv (fun mu ↦
    scalarHopfFunctionalFromTheta
      (thetaTrace mu) (thetaConstant mu)) 0
  let linearData : VisibleTransverseHopfLinearData (r + 3) :=
    visibleTransverseHopfLinearDataOfReindexedGenericBlock
      hr (M 0) k p q ac W ell D hblock hk
      (thetaTrace 0) (thetaConstant 0)
      hcharacteristic.self_of_nhds hdiscriminant hfunctional
      huniversal crossingSpeed hcrossing
  have hlinearData : linearData.linearization = M 0 := by
    dsimp only [linearData]
    unfold visibleTransverseHopfLinearDataOfReindexedGenericBlock
    dsimp only
    unfold visibleTransverseHopfLinearDataOfExpectedCharpoly
    generalize hspec :
      scalarHopfFrequencyFromTheta_spec hdiscriminant hfunctional = spec
    rcases spec with ⟨homega, htrace, hconstant⟩
    rfl
  let seed : AnalyticVisibleHopfFamilySeed (r + 3) :=
    { field := field
      equilibrium := equilibrium
      parameter := parameter
      linearData := linearData
      field_analyticAt := hfield
      equilibrium_analyticAt := hequilibrium
      equilibrium_zero := hequilibriumZero
      hasFDerivAt_state := by
        rw [hlinearData]
        exact hstate }
  refine ⟨seed, ?_⟩
  refine
    { linearization := M
      thetaTrace := thetaTrace
      thetaConstant := thetaConstant
      linearization_zero := ?_
      stateDerivative_eventuallyEq := ?_
      thetaTrace_analyticAt := htraceAnalytic
      thetaConstant_analyticAt := hconstantAnalytic
      characteristic_eventuallyEq := hcharacteristic
      discriminant_neg := hdiscriminant
      functional_zero := hfunctional
      functional_deriv_ne_zero := hcrossing }
  · exact hlinearData.symm
  · change parameterizedStateFDeriv
        (fun mux ↦ field
          (parameter + mux.1,
            equilibrium (parameter + mux.1) + mux.2)) =ᶠ[nhds 0]
        fun mu ↦ ((M mu).toLin').toContinuousLinearMap
    exact hcenteredDerivative

end

end ProofProject
