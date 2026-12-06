module

public import ProofProject.FiniteChristoffelDarboux

@[expose] public section


/-!
# The cubic-gcd interpolation determinant

This file contains the finite algebraic calculation behind the positive
cubic-gcd current-normal rank argument.  The two relevant quadratic
obstruction polynomials are Lagrange polynomials supported at the first and
last roots of the common cubic.  Their evaluations at the two roots of the
quadratic factor form a nonsingular matrix.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- The degree-two Lagrange numerator supported at `r₀` among
`r₀,r₁,r₂`. -/
def sixNodeCubicGcdFirstLagrangeNumerator (r₁ r₂ : ℝ) : ℝ[X] :=
  (X - C r₁) * (X - C r₂)

/-- The degree-two Lagrange numerator supported at `r₂` among
`r₀,r₁,r₂`. -/
def sixNodeCubicGcdLastLagrangeNumerator (r₀ r₁ : ℝ) : ℝ[X] :=
  (X - C r₀) * (X - C r₁)

@[simp]
theorem sixNodeCubicGcdFirstLagrangeNumerator_eval
    (r₁ r₂ x : ℝ) :
    (sixNodeCubicGcdFirstLagrangeNumerator r₁ r₂).eval x =
      (x - r₁) * (x - r₂) := by
  simp [sixNodeCubicGcdFirstLagrangeNumerator]

@[simp]
theorem sixNodeCubicGcdLastLagrangeNumerator_eval
    (r₀ r₁ x : ℝ) :
    (sixNodeCubicGcdLastLagrangeNumerator r₀ r₁).eval x =
      (x - r₀) * (x - r₁) := by
  simp [sixNodeCubicGcdLastLagrangeNumerator]

/-- The elementary two-point evaluation determinant. -/
theorem sixNodeCubicGcd_lagrange_evaluation_determinant_factorization
    (r₀ r₁ r₂ rho sigma : ℝ) :
    (sixNodeCubicGcdLastLagrangeNumerator r₀ r₁).eval rho *
          (sixNodeCubicGcdFirstLagrangeNumerator r₁ r₂).eval sigma -
        (sixNodeCubicGcdFirstLagrangeNumerator r₁ r₂).eval rho *
          (sixNodeCubicGcdLastLagrangeNumerator r₀ r₁).eval sigma =
      (rho - r₁) * (sigma - r₁) * (r₂ - r₀) * (sigma - rho) := by
  simp only [sixNodeCubicGcdFirstLagrangeNumerator_eval,
    sixNodeCubicGcdLastLagrangeNumerator_eval]
  ring

/-- The obstruction supported at the last cubic root.  This is the
interpolant of `K p^2` for the primary four-line direction. -/
def sixNodePositiveCubicGcdPrimaryObstruction
    (K : ℝ[X]) (r₀ r₁ r₂ s₂ : ℝ) : ℝ[X] :=
  C (4 * s₂ ^ 2 * K.eval r₂ *
      (sixNodeCubicGcdLastLagrangeNumerator r₀ r₁).eval r₂) *
    sixNodeCubicGcdLastLagrangeNumerator r₀ r₁

/-- The obstruction for the opposite four-line direction.  Its last-root
part agrees with the primary obstruction, while its first-root part is new. -/
def sixNodePositiveCubicGcdOppositeObstruction
    (K : ℝ[X]) (r₀ r₁ r₂ s₀ s₂ : ℝ) : ℝ[X] :=
  C (4 * s₀ ^ 2 * K.eval r₀ *
      (sixNodeCubicGcdFirstLagrangeNumerator r₁ r₂).eval r₀) *
      sixNodeCubicGcdFirstLagrangeNumerator r₁ r₂ +
    sixNodePositiveCubicGcdPrimaryObstruction K r₀ r₁ r₂ s₂

/-- Evaluation of an obstruction at a quadratic-factor root, normalized by
the square of the common cubic. -/
def sixNodeCubicGcdNormalizedObstruction
    (G R : ℝ[X]) (kappa : ℝ) : ℝ :=
  R.eval kappa / (G.eval kappa) ^ 2

/-- The exact determinant factorization before nonvanishing is discharged. -/
theorem sixNodePositiveCubicGcd_normalizedObstruction_determinant_eq
    (G K : ℝ[X]) (r₀ r₁ r₂ rho sigma s₀ s₂ : ℝ) :
    let primary :=
      sixNodePositiveCubicGcdPrimaryObstruction K r₀ r₁ r₂ s₂
    let opposite :=
      sixNodePositiveCubicGcdOppositeObstruction K r₀ r₁ r₂ s₀ s₂
    sixNodeCubicGcdNormalizedObstruction G primary rho *
          sixNodeCubicGcdNormalizedObstruction G opposite sigma -
        sixNodeCubicGcdNormalizedObstruction G opposite rho *
          sixNodeCubicGcdNormalizedObstruction G primary sigma =
      (4 * s₂ ^ 2 * K.eval r₂ *
          (sixNodeCubicGcdLastLagrangeNumerator r₀ r₁).eval r₂) *
        (4 * s₀ ^ 2 * K.eval r₀ *
          (sixNodeCubicGcdFirstLagrangeNumerator r₁ r₂).eval r₀) *
        ((rho - r₁) * (sigma - r₁) * (r₂ - r₀) * (sigma - rho)) /
        (G.eval rho) ^ 2 / (G.eval sigma) ^ 2 := by
  dsimp only [sixNodeCubicGcdNormalizedObstruction,
    sixNodePositiveCubicGcdPrimaryObstruction,
    sixNodePositiveCubicGcdOppositeObstruction]
  simp only [eval_add, eval_mul, eval_C]
  calc
    _ =
        (4 * s₂ ^ 2 * K.eval r₂ *
            (sixNodeCubicGcdLastLagrangeNumerator r₀ r₁).eval r₂) *
          (4 * s₀ ^ 2 * K.eval r₀ *
            (sixNodeCubicGcdFirstLagrangeNumerator r₁ r₂).eval r₀) *
          ((sixNodeCubicGcdLastLagrangeNumerator r₀ r₁).eval rho *
              (sixNodeCubicGcdFirstLagrangeNumerator r₁ r₂).eval sigma -
            (sixNodeCubicGcdFirstLagrangeNumerator r₁ r₂).eval rho *
              (sixNodeCubicGcdLastLagrangeNumerator r₀ r₁).eval sigma) /
          (G.eval rho) ^ 2 / (G.eval sigma) ^ 2 := by ring
    _ = _ := by
      rw [sixNodeCubicGcd_lagrange_evaluation_determinant_factorization]

/-- Under the cubic and quadratic root-separation hypotheses, the
two normalized obstruction columns are linearly independent. The hypothesis
at `r₁` is retained because the cubic-gcd data naturally supplies
nonvanishing of `K` at all three cubic roots; the two selected four-line
directions only use the endpoint values. -/
theorem sixNodePositiveCubicGcd_normalizedObstruction_determinant_ne_zero
    (G K : ℝ[X]) (r₀ r₁ r₂ rho sigma s₀ s₂ : ℝ)
    (hG : G = (X - C r₀) * (X - C r₁) * (X - C r₂))
    (hK₀ : K.eval r₀ ≠ 0) (_hK₁ : K.eval r₁ ≠ 0)
    (hK₂ : K.eval r₂ ≠ 0)
    (hGrho : G.eval rho ≠ 0) (hGsigma : G.eval sigma ≠ 0)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    (hrhosigma : rho ≠ sigma) (hs₀ : s₀ ≠ 0) (hs₂ : s₂ ≠ 0) :
    let primary :=
      sixNodePositiveCubicGcdPrimaryObstruction K r₀ r₁ r₂ s₂
    let opposite :=
      sixNodePositiveCubicGcdOppositeObstruction K r₀ r₁ r₂ s₀ s₂
    sixNodeCubicGcdNormalizedObstruction G primary rho *
          sixNodeCubicGcdNormalizedObstruction G opposite sigma -
        sixNodeCubicGcdNormalizedObstruction G opposite rho *
          sixNodeCubicGcdNormalizedObstruction G primary sigma ≠ 0 := by
  dsimp only
  rw [sixNodePositiveCubicGcd_normalizedObstruction_determinant_eq]
  have hrho₁ : rho - r₁ ≠ 0 := by
    intro h
    have hrho : rho = r₁ := sub_eq_zero.mp h
    subst rho
    simp [hG] at hGrho
  have hsigma₁ : sigma - r₁ ≠ 0 := by
    intro h
    have hsigma : sigma = r₁ := sub_eq_zero.mp h
    subst sigma
    simp [hG] at hGsigma
  have hr₂r₀ : r₂ - r₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hr₀r₂)
  have hsigmaRho : sigma - rho ≠ 0 := sub_ne_zero.mpr (Ne.symm hrhosigma)
  have hlastAtLast :
      (sixNodeCubicGcdLastLagrangeNumerator r₀ r₁).eval r₂ ≠ 0 := by
    simp only [sixNodeCubicGcdLastLagrangeNumerator_eval]
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hr₀r₂))
      (sub_ne_zero.mpr (Ne.symm hr₁r₂))
  have hfirstAtFirst :
      (sixNodeCubicGcdFirstLagrangeNumerator r₁ r₂).eval r₀ ≠ 0 := by
    simp only [sixNodeCubicGcdFirstLagrangeNumerator_eval]
    exact mul_ne_zero (sub_ne_zero.mpr hr₀r₁) (sub_ne_zero.mpr hr₀r₂)
  have hnum :
      (4 * s₂ ^ 2 * K.eval r₂ *
          (sixNodeCubicGcdLastLagrangeNumerator r₀ r₁).eval r₂) *
        (4 * s₀ ^ 2 * K.eval r₀ *
          (sixNodeCubicGcdFirstLagrangeNumerator r₁ r₂).eval r₀) *
        ((rho - r₁) * (sigma - r₁) * (r₂ - r₀) * (sigma - rho)) ≠ 0 := by
    positivity
  exact div_ne_zero (div_ne_zero hnum (pow_ne_zero 2 hGrho))
    (pow_ne_zero 2 hGsigma)

end

end ProofProject
