module

public import Mathlib

@[expose] public section


open scoped BigOperators NNReal

namespace RestartedCG

/-- Omit one coordinate in the affine hyperplane of unit mass. -/
def weightCoordinatesWithout {ι : Type*} (p : ι) (w : ι → ℝ) :
    {i : ι // i ≠ p} → ℝ := fun i ↦ w i

/-- Restore the omitted coordinate by imposing unit total mass. -/
def reconstructUnitWeights {ι : Type*} [DecidableEq ι] [Fintype ι]
    (p : ι) (v : {i : ι // i ≠ p} → ℝ) : ι → ℝ :=
  fun i ↦ if hi : i = p then 1 - ∑ j, v j else v ⟨i, hi⟩

/-- The finite affine coordinates preserve the unit-mass constraint
and are analytic, with a common Lipschitz bound on reconstructed weights. -/
def FiniteAffineWeightChart.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (p : ι),
    let W := reconstructUnitWeights p
    let D := weightCoordinatesWithout p
    (∀ v, (∑ i, W v i) = 1) ∧
    (∀ v, D (W v) = v) ∧
    (∀ w, (∑ i, w i) = 1 → W (D w) = w) ∧
    (∀ v, AnalyticAt ℝ W v) ∧ (∀ w, AnalyticAt ℝ D w) ∧
    ∃ L : NNReal, ∀ i, LipschitzWith L (fun v ↦ W v i)

end RestartedCG
