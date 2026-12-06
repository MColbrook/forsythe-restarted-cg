module

public import RestartedCG.PeriodicRayL2JetStatement
public import RestartedCG.PrescribedHopfRayJetStatement
public import RestartedCG.AffineFrequencyDifferentialStatement

@[expose] public section


open MeasureTheory Set
open scoped ENNReal

namespace ForsytheCG

/-- The integral term in the Fourier residual of (S.6.3). -/
noncomputable def prescribedHopfRayPointwise {X Z : Type}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (G : ℝ → Z → Z) (z : ℝ → Z) (q : ℝ) (profiles : PrescribedHopfProfiles X Z)
    (x : (X × ℝ × ℝ) × ℝ) (θ : PrescribedPeriodCircle) : Z :=
  let W := profiles.mode θ+profiles.perturbation x.1.1 θ
  ∫ s in (0 : ℝ)..1, fderiv ℝ (prescribedTranslatedField G z q x.1.2.1) ((s*x.2) • W) W

/-- The pointwise bounds and the Sobolev derivative representations give the derivative of the
periodic operator, with the joint Lipschitz constant used in (S.6.5). -/
def PrescribedLiteralHopfJointJet : Prop :=
  ∀ (X Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z],
  ∀ (G : ℝ → Z → Z) (z : ℝ → Z) (q ω : ℝ) (profiles : PrescribedHopfProfiles X Z),
    let E := X × ℝ × ℝ
    let U := E × ℝ
    let Y := PrescribedStateL2 Z
    let H := fun x : U ↦ prescribedHopfOperator G z q ω profiles x.1 x.2
    let D := supplementDyadic 3000010
    let w := supplementDyadic 30002
    let pmax := supplementDyadic 21200002
    let qmax := supplementDyadic 64000001
    let C := D*(pmax^2+qmax)*w+2*D*pmax
    ∀ (S : Set U) (E' : X →L[ℝ] Y) (ψ' : Y) (f : U → C(PrescribedPeriodCircle,Z))
      (g : U → PrescribedPeriodCircle → U →L[ℝ] Z),
    ‖E'‖ ≤ 1 →
    (ψ' : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.modeDerivative →
    (∀ u : X, (E' u : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.perturbationDerivative u) →
    (∀ x ∈ S, ∀ θ, f x θ = prescribedHopfRayPointwise G z q profiles x θ) →
    (∀ x ∈ S, ∃ M : ℝ, 0 ≤ M ∧ (∀ θ, ‖g x θ‖ ≤ M) ∧
      ∀ v, Continuous (fun θ ↦ g x θ v)) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ θ, ‖f y θ-f x θ-g x θ (y-x)‖ ≤ C*‖y-x‖^2) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ θ, ‖g y θ-g x θ‖ ≤ C*‖y-x‖) →
    ∃ DH : U → U →L[ℝ] Y,
      (∀ x ∈ S, MemLp (prescribedHopfPointwise G z q ω profiles x.1 x.2) 2 volume ∧
        HasFDerivWithinAt H (DH x) S x) ∧
      (∀ x ∈ S, ∀ y ∈ S, ‖DH y-DH x‖ ≤ supplementDyadic 70000000*‖y-x‖)

end ForsytheCG
