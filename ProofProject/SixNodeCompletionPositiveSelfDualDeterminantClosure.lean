module

public import ProofProject.SixNodePositiveCubicGcdGeneratorCurvature
public import ProofProject.SixNodeCompletionPositiveSelfDualFourLineClosure

@[expose] public section


/-!
# Completion positive cubic-gcd determinant boundary

All four-line division, inverse-chart, curvature transport, forward barrier,
and pseudo-orbit sampling arguments reduce to one exact quadratic-jet fact:
the coefficient matrix expressing the two current moving normals in
the complete-intersection generators has nonzero determinant at the tied
cubic.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

/-- The smallest remaining positive self-dual local-algebra provider: one
four-line current-normal coefficient matrix with nonzero base determinant. -/
def SixNodePositiveSelfDualCubicGcdCoefficientDeterminantProvider : Prop :=
  ∀ {lam base : Fin 6 → ℝ},
    ∀ (hord : SixNodeStrictOrder lam),
    ∀ (hbasePos : ∀ i, 0 < base i),
    ∀ (hbaseSum : ∑ i : Fin 6, base i = 1),
    ∀ (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)),
    ∀ (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base),
    ∀ {rho sigma : ℝ},
    ∀ (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)),
    ∀ (hrs : rho < sigma),
    ∀ {r₀ r₁ r₂ : ℝ},
    ∀ (split : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂),
    ∀ (hr₀r₁ : r₀ ≠ r₁),
    ∀ (hr₀r₂ : r₀ ≠ r₂),
    ∀ (hr₁r₂ : r₁ ≠ r₂),
    ∀ (hPzero : split.positiveCubic 0 =
      sixNodeCanonicalCubic lam base),
    ∃ coeff : split.PositiveFourLineCurrentNormalCoefficientData
        lam base hord.injective hbasePos hbaseSum hbaseFixed,
      coeff.determinant 0 ≠ 0

/-- The quadratic-jet determinant provider discharges the abstract
generator-change/curvature closure interface. -/
theorem
    sixNodePositiveSelfDualCubicGcdFourLineClosureProvider_of_coefficientDeterminants
    (hdet : SixNodePositiveSelfDualCubicGcdCoefficientDeterminantProvider) :
    SixNodePositiveSelfDualCubicGcdFourLineClosureProvider := by
  intro lam base hord hbasePos hbaseSum hbaseFixed hself rho sigma hK hrs
    r₀ r₁ r₂ split hr₀r₁ hr₀r₂ hr₁r₂ hPzero
  obtain ⟨coeff, hcoeff⟩ := hdet hord hbasePos hbaseSum hbaseFixed
    hself hK hrs split hr₀r₁ hr₀r₂ hr₁r₂ hPzero
  exact coeff.exists_generatorChange_with_positiveOppositeCoefficients
    split hord hbasePos hbaseSum hbaseFixed hself hK hrs
      hr₀r₁ hr₀r₂ hr₁r₂ hPzero hcoeff

end

end ProofProject
