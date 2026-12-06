module

public import RestartedCG.PrescribedPeriodicProfilesStatement

@[expose] public section


open MeasureTheory

namespace ForsytheCG

/-- The exact harmonic mode and the actual Sobolev perturbation appearing
in a given profile, with their real L² derivative representatives. -/
def PrescribedExactPeriodicProfiles (n : ℕ)
    (C : PrescribedComplexVectorCoordinates n) (F : PrescribedVectorFourier n)
    (c : PrescribedAugmentedFourierData (PeriodicComplexVector n))
    (a : PeriodicComplexVector n →L[ℝ] ℂ)
    (profiles : PrescribedHopfProfiles (realPeriodicFirstMode C.conj a).ker
      (PeriodicRealVector n)) : Prop :=
  let X := (realPeriodicFirstMode C.conj a).ker
  let Z := PeriodicRealVector n
  let Y := PrescribedStateL2 Z
  let decoded := fun h : X ↦ periodicDecodedCoefficient periodicH1Weight (h.val.val)
  ∃ (E₀ : X →L[ℝ] C(PrescribedPeriodCircle, Z)) (E E' : X →L[ℝ] Y) (ψ ψ' : Y),
    ‖E₀‖ ≤ 1 ∧ ‖E'‖ ≤ 1 ∧
    (∀ h θ, E₀ h θ = profiles.perturbation h θ) ∧
    Continuous profiles.mode ∧ (∀ θ, ‖profiles.mode θ‖ ≤ 2 * ‖c.v‖) ∧
    (ψ : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.mode ∧
    (ψ' : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.modeDerivative ∧
    (∀ h, (E h : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.perturbation h) ∧
    (∀ h, (E' h : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.perturbationDerivative h) ∧
    (∀ k, F.coefficient ψ k = prescribedModeCoefficients c k) ∧
    (∀ k, F.coefficient ψ' k = prescribedModeDerivative (prescribedModeCoefficients c) k) ∧
    (∀ h k, F.coefficient (E h) k = decoded h k) ∧
    ∀ h k, F.coefficient (E' h) k = prescribedModeDerivative (decoded h) k

end ForsytheCG
