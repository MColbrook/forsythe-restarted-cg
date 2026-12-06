module

public import RestartedCG.PrescribedPeriodicDerivativeSynthesisStatement
public import RestartedCG.PrescribedHarmonicPairStatement
public import RestartedCG.QuarticExamplePeriodicEvaluationCompatibilityStatement

@[expose] public section


open MeasureTheory

namespace ForsytheCG

/-- The real Sobolev profiles, their L² representatives, and their exact Fourier coefficients. -/
def PrescribedPeriodicProfiles : Prop :=
  ∀ (n : ℕ) (C : PrescribedComplexVectorCoordinates n) (F : PrescribedVectorFourier n)
    (c : PrescribedAugmentedFourierData (PeriodicComplexVector n))
    (a : PeriodicComplexVector n →L[ℝ] ℂ),
    let Z := PeriodicRealVector n
    let X := (realPeriodicFirstMode C.conj a).ker
    let Y := PrescribedStateL2 Z
    let u := fun h : X ↦ periodicDecodedCoefficient periodicH1Weight (h.val.val)
    (∀ v, c.conjugate v = C.conj v) →
    ∃ (profiles : PrescribedHopfProfiles X Z) (E₀ : X →L[ℝ] C(PrescribedPeriodCircle,Z))
      (E E' : X →L[ℝ] Y) (ψ ψ' : Y),
      ‖E₀‖ ≤ 1 ∧ ‖E'‖ ≤ 1 ∧
      (∀ h θ, E₀ h θ = profiles.perturbation h θ) ∧ Continuous profiles.mode ∧
      (∀ θ, ‖profiles.mode θ‖ ≤ 2*‖c.v‖) ∧
      (ψ : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.mode ∧
      (ψ' : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.modeDerivative ∧
      (∀ h : X, (E h : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.perturbation h) ∧
      (∀ h : X, (E' h : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.perturbationDerivative h) ∧
      (∀ k, F.coefficient ψ k = prescribedModeCoefficients c k) ∧
      (∀ k, F.coefficient ψ' k = prescribedModeDerivative (prescribedModeCoefficients c) k) ∧
      (∀ h k, F.coefficient (E h) k = u h k) ∧
      (∀ h k, F.coefficient (E' h) k = prescribedModeDerivative (u h) k)

end ForsytheCG
