module

public import RestartedCG.PrescribedPeriodicL2BoundsStatement
public import RestartedCG.PrescribedHopfRayBoundsStatement

@[expose] public section


open MeasureTheory Set

namespace ForsytheCG

/-- The residual at the centre of the Newton ball has periodic L² norm at most B_H|ε|. -/
def PrescribedHopfCenterBound : Prop :=
  ∀ (X Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z],
  ∀ (G : ℝ → Z → Z) (z : ℝ → Z) (q ω ε : ℝ) (profiles : PrescribedHopfProfiles X Z),
    let f := prescribedTranslatedField G z q 0
    let H := prescribedHopfOperator G z q ω profiles
    let R := prescribedHopfPointwise G z q ω profiles
    let W := fun θ ↦ profiles.mode θ + profiles.perturbation (0 : X) θ
    let D := supplementDyadic 3000010
    let w := supplementDyadic 30002
    H 0 0 = 0 →
    MemLp (R 0 ε) 2 volume → MemLp (R 0 0) 2 volume →
    (∀ θ, ‖W θ‖ ≤ w) →
    (∀ θ, IntervalIntegrable (fun s : ℝ ↦ fderiv ℝ f ((s*ε) • W θ) (W θ)) volume 0 1) →
    (∀ θ s, s ∈ Icc (0 : ℝ) 1 →
      ‖fderiv ℝ f ((s*ε) • W θ) - fderiv ℝ f 0‖ ≤ D*‖(s*ε) • W θ‖) →
    ‖H 0 ε‖ ≤ supplementDyadic 30000000*|ε|

end ForsytheCG
