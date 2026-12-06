module

public import RestartedCG.PrescribedLiteralNewtonFromJointStatement
public import RestartedCG.JointStateDerivativeJetsStatement

@[expose] public section


open MeasureTheory Set Metric
open scoped ContDiff

namespace ForsytheCG

/-- The unique Newton zero for the periodic equation under the smoothness and norm bounds along
the Sobolev rays. -/
def PrescribedHopfNewtonForField : Prop :=
  ∀ (X Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z],
  ∀ (G : ℝ → Z → Z) (z z₁ z₂ : ℝ → Z) (q₀ omega : ℝ)
    (profiles : PrescribedHopfProfiles X Z),
    let E := X × ℝ × ℝ
    let U := E × ℝ
    let Y := PrescribedStateL2 Z
    let S := closedBall (0 : U) (supplementDyadic (-350000000))
    let H := prescribedHopfOperator G z q₀ omega profiles
    let field := fun p : ℝ × Z ↦ G p.1 p.2
    let q := fun x : U ↦ q₀+x.1.2.1
    let W := fun (x : U) θ ↦ profiles.mode θ + profiles.perturbation x.1.1 θ
    let φ := fun (x : U) θ (s : ℝ) ↦ (q x, z (q x) + (s*x.2) • W x θ)
    let D := supplementDyadic 3000010
    ∀ (E₀ : X →L[ℝ] C(PrescribedPeriodCircle,Z))
      (E' : X →L[ℝ] Y) (ψ' : Y) (D₀ : E ≃L[ℝ] Y),
      ‖E₀‖ ≤ 1 → ‖E'‖ ≤ 1 →
      (∀ θ h, E₀ h θ = profiles.perturbation h θ) → Continuous profiles.mode →
      (ψ' : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.modeDerivative →
      (∀ h : X, (E' h : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.perturbationDerivative h) →
      (∀ x ∈ S, ∀ θ, ‖W x θ‖ ≤ supplementDyadic 30002) →
      (∀ x ∈ S, HasDerivAt z (z₁ (q x)) (q x) ∧ ‖z₁ (q x)‖ ≤ supplementDyadic 21200000 ∧
        HasDerivAt z₁ (z₂ (q x)) (q x) ∧ ‖z₂ (q x)‖ ≤ supplementDyadic 64000000) →
      (∀ x ∈ S, ∀ θ s, s ∈ Icc (0 : ℝ) 1 →
        ContDiffAt ℝ 3 field (φ x θ s) ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ‖iteratedFDeriv ℝ k field (φ x θ s)‖ ≤ D) →
      ‖D₀.symm.toContinuousLinearMap‖ ≤ supplementDyadic 70000000 →
      HasFDerivAt (fun u ↦ H u 0) D₀.toContinuousLinearMap 0 → H 0 0 = 0 →
      (∀ x ∈ S, MemLp (prescribedHopfPointwise G z q₀ omega profiles x.1 x.2) 2 volume) ∧
      (∃! u : E, ‖u‖ ≤ prescribedHopfRadius ∧ H u prescribedAmplitude = 0 ∧
        (∀ᵐ θ ∂(volume : Measure PrescribedPeriodCircle),
          prescribedHopfPointwise G z q₀ omega profiles u prescribedAmplitude θ = 0))

end ForsytheCG
