module

public import RestartedCG.PrescribedLiteralHopfJointJetStatement
public import RestartedCG.PrescribedLiteralNewtonBoundsStatement

@[expose] public section


open MeasureTheory Set Metric

namespace ForsytheCG

/-- Restrict the joint Fourier derivative to the exact amplitude slice
and solve the stated Newton contraction on its prescribed ball. -/
def PrescribedLiteralNewtonFromJoint : Prop :=
  ∀ (X Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z],
  ∀ (G : ℝ → Z → Z) (z : ℝ → Z) (q ω : ℝ) (profiles : PrescribedHopfProfiles X Z),
    let E := X × ℝ × ℝ
    let U := E × ℝ
    let Y := PrescribedStateL2 Z
    let H := prescribedHopfOperator G z q ω profiles
    let HJ := fun x : U ↦ H x.1 x.2
    let S := closedBall (0 : U) (supplementDyadic (-350000000))
    ∀ (D₀ : E ≃L[ℝ] Y) (DJ : U → U →L[ℝ] Y),
    ‖D₀.symm.toContinuousLinearMap‖ ≤ supplementDyadic 70000000 →
    HasFDerivAt (fun u ↦ H u 0) D₀.toContinuousLinearMap 0 →
    ‖H 0 prescribedAmplitude‖ ≤ supplementDyadic 30000000*prescribedAmplitude →
    (∀ x ∈ S, MemLp (prescribedHopfPointwise G z q ω profiles x.1 x.2) 2 volume ∧
      HasFDerivWithinAt HJ (DJ x) S x) →
    (∀ x ∈ S, ∀ y ∈ S, ‖DJ y-DJ x‖ ≤ supplementDyadic 70000000*‖y-x‖) →
    ∃! u : E, ‖u‖ ≤ prescribedHopfRadius ∧ H u prescribedAmplitude = 0 ∧
      (∀ᵐ θ ∂(volume : Measure PrescribedPeriodCircle),
        prescribedHopfPointwise G z q ω profiles u prescribedAmplitude θ = 0)

end ForsytheCG
