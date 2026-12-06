module

public import RestartedCG.PrescribedLiteralHopfJointJetStatement
public import RestartedCG.PeriodicRayProfilesStatement

@[expose] public section


open MeasureTheory Set
open scoped ENNReal

namespace ForsytheCG

/-- The exact nonlinear Fourier operator estimate from the joint field derivatives and the
continuous Sobolev profile on the state box. -/
def PrescribedPeriodicHopfRayAssembly : Prop :=
  ∀ (X Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z],
  ∀ (G : ℝ → Z → Z) (z z₁ z₂ : ℝ → Z) (q₀ ω : ℝ) (profiles : PrescribedHopfProfiles X Z),
    let E := X × ℝ × ℝ
    let U := E × ℝ
    let Y := PrescribedStateL2 Z
    let H := fun x : U ↦ prescribedHopfOperator G z q₀ ω profiles x.1 x.2
    let p := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ X (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ E ℝ))
    let e := ContinuousLinearMap.snd ℝ E ℝ
    let q := fun x : U ↦ q₀+p x
    let D := supplementDyadic 3000010
    let w := supplementDyadic 30002
    let pmax := supplementDyadic 21200002
    let qmax := supplementDyadic 64000001
    let C := D*(pmax^2+qmax)*w+2*D*pmax
    ∀ (S : Set U) (W₁ : PrescribedPeriodCircle → U →L[ℝ] Z) (E' : X →L[ℝ] Y) (ψ' : Y)
      (J : (ℝ × Z) → Z →L[ℝ] Z) (J₁ : (ℝ × Z) → (ℝ × Z) →L[ℝ] Z →L[ℝ] Z)
      (J₂ : (ℝ × Z) → (ℝ × Z) →L[ℝ] (ℝ × Z) →L[ℝ] Z →L[ℝ] Z),
    let W := fun θ x ↦ profiles.mode θ+W₁ θ x
    let φ := fun θ s ↦ hopfRayArgument p e (W₁ θ) (profiles.mode θ) z q₀ s
    let f := fun θ s x ↦ J (φ θ s x) (W θ x)
    let L := fun θ s ↦ hopfRayIntegrandDifferential p e (W₁ θ) (profiles.mode θ) z z₁ q₀ s J J₁
    Convex ℝ S → ‖E'‖ ≤ 1 →
    (ψ' : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.modeDerivative →
    (∀ u : X, (E' u : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.perturbationDerivative u) →
    (∀ θ, ‖W₁ θ‖ ≤ 1) → (∀ θ x, W₁ θ x = profiles.perturbation x.1.1 θ) →
    (∀ x ∈ S, ∀ θ, ‖W θ x‖ ≤ w) →
    (∀ x ∈ S, |e x| ≤ supplementDyadic (-350000000) ∧
      HasDerivAt z (z₁ (q x)) (q x) ∧ ‖z₁ (q x)‖ ≤ supplementDyadic 21200000 ∧
      HasDerivAt z₁ (z₂ (q x)) (q x) ∧ ‖z₂ (q x)‖ ≤ supplementDyadic 64000000) →
    (∀ x ∈ S, ∀ θ s, s ∈ Icc (0 : ℝ) 1 →
      J (φ θ s x) = fderiv ℝ (prescribedTranslatedField G z q₀ x.1.2.1) ((s*x.2) • W θ x) ∧
      HasFDerivAt J (J₁ (φ θ s x)) (φ θ s x) ∧ HasFDerivAt J₁ (J₂ (φ θ s x)) (φ θ s x) ∧
      ‖J (φ θ s x)‖ ≤ D ∧ ‖J₁ (φ θ s x)‖ ≤ D ∧ (∀ a, ‖J₂ (φ θ s x) a‖ ≤ D*‖a‖)) →
    (∀ x ∈ S, ContinuousOn (Function.uncurry (fun θ s ↦ f θ s x)) (univ ×ˢ Icc (0 : ℝ) 1)) →
    (∀ x ∈ S, ∀ v, ContinuousOn (Function.uncurry (fun θ s ↦ L θ s x v)) (univ ×ˢ Icc (0 : ℝ) 1)) →
    (∀ x ∈ S, ∀ θ, IntervalIntegrable (fun s ↦ L θ s x) volume 0 1) →
    ∃ DH : U → U →L[ℝ] Y,
      (∀ x ∈ S, MemLp (prescribedHopfPointwise G z q₀ ω profiles x.1 x.2) 2 volume ∧
        HasFDerivWithinAt H (DH x) S x) ∧
      (∀ x ∈ S, ∀ y ∈ S, ‖DH y-DH x‖ ≤ supplementDyadic 70000000*‖y-x‖)

end ForsytheCG
