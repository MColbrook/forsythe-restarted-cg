module

public import RestartedCG.QuarticExampleLiteralNewtonStatement

@[expose] public section


open MeasureTheory

namespace ForsytheCG

/-- The quantitative Newton construction using the exact centre bound
and the first-derivative comparison with the augmented linearisation. -/
def PrescribedLiteralNewtonBounds : Prop :=
  ∀ (X Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z],
  ∀ (G : ℝ → Z → Z) (z : ℝ → Z) (q ω : ℝ) (profiles : PrescribedHopfProfiles X Z),
    let E := X × ℝ × ℝ
    let Y := PrescribedStateL2 Z
    let R := prescribedHopfPointwise G z q ω profiles
    let H := prescribedHopfOperator G z q ω profiles
    let S := Metric.closedBall (0 : E) prescribedHopfRadius
    ∀ (D₀ : E ≃L[ℝ] Y) (D : E → E →L[ℝ] Y),
    ‖D₀.symm.toContinuousLinearMap‖ ≤ supplementDyadic 70000000 →
    ‖H 0 prescribedAmplitude‖ ≤ supplementDyadic 30000000*prescribedAmplitude →
    (∀ u ∈ S, MemLp (R u prescribedAmplitude) 2 volume) →
    (∀ u ∈ S, HasFDerivWithinAt (fun v ↦ H v prescribedAmplitude) (D u) S u ∧
      ‖D u-D₀.toContinuousLinearMap‖ ≤ supplementDyadic 70000000*(‖u‖+prescribedAmplitude)) →
    ∃! u : E, ‖u‖ ≤ prescribedHopfRadius ∧ H u prescribedAmplitude = 0 ∧
      (∀ᵐ θ ∂(volume : Measure PrescribedPeriodCircle), R u prescribedAmplitude θ = 0)

end ForsytheCG
