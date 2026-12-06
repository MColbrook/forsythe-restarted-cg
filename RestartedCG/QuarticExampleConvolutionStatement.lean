module

public import Mathlib

@[expose] public section


namespace ForsytheCG

open scoped BigOperators

/-- Weighted positive scalar coefficients in the stable and complementary
rows of (S.7.13), with input forcing bounded by k⁻². -/
noncomputable def prescribedStableRowScalar (N j i : ℕ) : ℝ :=
  Real.sqrt ((N + j : ℕ) : ℝ) *
    (((N + i + 1 : ℕ) : ℝ) / ((N + j : ℕ) : ℝ)) ^ (3 / 4 : ℝ) /
    (((N + i : ℕ) : ℝ) ^ 2)

noncomputable def prescribedBackwardRowScalar (N j i : ℕ) : ℝ :=
  Real.sqrt ((N + j : ℕ) : ℝ) *
    (((N + j + i + 1 : ℕ) : ℝ) / ((N + j : ℕ) : ℝ)) ^ (1 / 4 : ℝ) /
    (((N + j + i : ℕ) : ℝ) ^ 2)

/-- The two scalar row bounds that sum to the common convolution factor
44/3, before multiplying by K_prod and the forcing size. -/
def PrescribedGreenScalarRows : Prop :=
  ∀ (N j : ℕ), 1 ≤ N →
    Summable (prescribedBackwardRowScalar N j) ∧
    (∑ i ∈ Finset.range j, prescribedStableRowScalar N j i) ≤ 10 / Real.sqrt N ∧
    (∑' i, prescribedBackwardRowScalar N j i) ≤ (14 / 3) / Real.sqrt N ∧
    (∑ i ∈ Finset.range j, prescribedStableRowScalar N j i) +
      (∑' i, prescribedBackwardRowScalar N j i) ≤ (44 / 3) / Real.sqrt N

end ForsytheCG