module

public import RestartedCG.PrescribedPeriodicProfilesStatement
public import RestartedCG.PrescribedActualFourierInverseStatement
public import RestartedCG.QuarticExampleLiteralLinearizationStatement

@[expose] public section


open MeasureTheory

namespace ForsytheCG

/-- The exact periodic Newton operator, linearized in real weight
coordinates, together with its two real H¹ parameters and L² inverse. -/
def PrescribedLiteralOperatorBundle : Prop :=
  ∀ (n : ℕ) (C : PrescribedComplexVectorCoordinates n) (F : PrescribedVectorFourier n)
    (c : PrescribedAugmentedFourierData (PeriodicComplexVector n))
    (a : PeriodicComplexVector n →L[ℝ] ℂ),
    let Z := PeriodicRealVector n
    let X := (realPeriodicFirstMode C.conj a).ker
    let Y := PrescribedStateL2 Z
    ∀ (G : ℝ → Z → Z) (z : ℝ → Z) (J : ℝ → Z →L[ℝ] Z) (J' : Z →L[ℝ] Z),
      (∀ u, c.conjugate u = C.conj u) → (∀ u, c.a u = a u) →
      (∀ u, c.conjugate (c.Jprime u) = c.Jprime (c.conjugate u)) →
      (∀ v, C.ofReal (J 0 v) = c.J (C.ofReal v)) →
      (∀ v, C.ofReal (J' v) = c.Jprime (C.ofReal v)) →
      (∀ μ, fderiv ℝ (prescribedTranslatedField G z c.d.qStar μ) 0 = J μ) →
      HasDerivAt J J' 0 → ‖c.v‖ ≤ supplementDyadic 30000 →
      ‖c.Jprime‖ ≤ supplementDyadic 3000010 * (1+supplementDyadic 21200000) →
      ∃ (profiles : PrescribedHopfProfiles X Z) (E₀ : X →L[ℝ] C(PrescribedPeriodCircle,Z))
        (E E' : X →L[ℝ] Y) (ψ ψ' : Y) (D₀ : (X × ℝ × ℝ) ≃L[ℝ] Y),
        let H := prescribedHopfOperator G z c.d.qStar c.d.omegaStar profiles
        ‖E₀‖ ≤ 1 ∧ ‖E'‖ ≤ 1 ∧
        (∀ h θ, E₀ h θ = profiles.perturbation h θ) ∧ Continuous profiles.mode ∧
        (∀ θ, ‖profiles.mode θ‖ ≤ 2*‖c.v‖) ∧
        (ψ : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.mode ∧
        (ψ' : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.modeDerivative ∧
        (∀ h : X, (E h : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.perturbation h) ∧
        (∀ h : X, (E' h : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.perturbationDerivative h) ∧
        (∀ k, F.coefficient ψ k = prescribedModeCoefficients c k) ∧
        (∀ k, F.coefficient ψ' k = prescribedModeDerivative (prescribedModeCoefficients c) k) ∧
        (∀ h k, F.coefficient (E h) k = periodicDecodedCoefficient periodicH1Weight (h.val.val) k) ∧
        (∀ h k, F.coefficient (E' h) k =
          prescribedModeDerivative (periodicDecodedCoefficient periodicH1Weight (h.val.val)) k) ∧
        ‖D₀.symm.toContinuousLinearMap‖ ≤ supplementDyadic 70000000 ∧
        HasFDerivAt (fun u ↦ H u 0) D₀.toContinuousLinearMap 0 ∧ H 0 0 = 0

end ForsytheCG
