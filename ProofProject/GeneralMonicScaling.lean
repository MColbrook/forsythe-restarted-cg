module

public import ProofProject.GeneralSquaredWeightFirstJet

@[expose] public section


/-!
# Common-scale invariance of canonical monic weight maps

Canonical monic orthogonal polynomials do not depend on the total mass of
their weight. This module gives that fact once in arbitrary degree and the
corresponding invariance of the monic squared-weight update. It is used to
remove the two irrelevant probability normalizations from exact two-block
return calculations.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Multiplying every weight by one nonzero scalar leaves the lower
coefficients of the canonical monic polynomial unchanged. -/
theorem generalMonicCoefficients_commonScale
    {r : ℕ} {lam w : ι → ℝ} {c : ℝ}
    (hc : c ≠ 0)
    (hdet : (finiteMomentGram r lam w).det ≠ 0)
    (hdetc : (finiteMomentGram r lam (fun i ↦ c * w i)).det ≠ 0) :
    generalMonicCoefficients r lam (fun i ↦ c * w i) =
      generalMonicCoefficients r lam w := by
  symm
  apply generalMonicCoefficients_eq_of_orthogonal hdetc
  intro j
  calc
    (∑ i, (c * w i) *
        generalMonicEval r (generalMonicCoefficients r lam w) (lam i) *
          lam i ^ (j : ℕ)) =
        c * ∑ i, w i *
          generalMonicEval r (generalMonicCoefficients r lam w) (lam i) *
            lam i ^ (j : ℕ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by
      rw [generalMonicCoefficients_orthogonal r lam w hdet j, mul_zero]

/-- Common scaling leaves the complete canonical monic polynomial
unchanged. -/
theorem canonicalMonicPolynomial_commonScale
    {r : ℕ} {lam w : ι → ℝ} {c : ℝ}
    (hc : c ≠ 0)
    (hdet : (finiteMomentGram r lam w).det ≠ 0)
    (hdetc : (finiteMomentGram r lam (fun i ↦ c * w i)).det ≠ 0) :
    canonicalMonicPolynomial r lam (fun i ↦ c * w i) =
      canonicalMonicPolynomial r lam w := by
  unfold canonicalMonicPolynomial
  rw [generalMonicCoefficients_commonScale hc hdet hdetc]

/-- The monic energy scales by the same scalar as the weight. -/
theorem canonicalMonicEnergy_commonScale
    {r : ℕ} {lam w : ι → ℝ} {c : ℝ}
    (hc : c ≠ 0)
    (hdet : (finiteMomentGram r lam w).det ≠ 0)
    (hdetc : (finiteMomentGram r lam (fun i ↦ c * w i)).det ≠ 0) :
    canonicalMonicEnergy r lam (fun i ↦ c * w i) =
      c * canonicalMonicEnergy r lam w := by
  unfold canonicalMonicEnergy
  rw [canonicalMonicPolynomial_commonScale hc hdet hdetc,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Consequently one normalized monic squared-weight block is invariant
under common nonzero scaling of its input weight. -/
theorem generalMonicSquaredWeightMap_commonScale
    {r : ℕ} {lam w : ι → ℝ} {c : ℝ}
    (hc : c ≠ 0)
    (hdet : (finiteMomentGram r lam w).det ≠ 0)
    (hdetc : (finiteMomentGram r lam (fun i ↦ c * w i)).det ≠ 0) :
    generalMonicSquaredWeightMap r lam (fun i ↦ c * w i) =
      generalMonicSquaredWeightMap r lam w := by
  funext i
  unfold generalMonicSquaredWeightMap
  rw [canonicalMonicPolynomial_commonScale hc hdet hdetc,
    canonicalMonicEnergy_commonScale hc hdet hdetc]
  field_simp [hc]

/-- Normalizing a finite selected block is unchanged by multiplying that
whole block by a common nonzero scalar. -/
theorem normalizeFiniteRestriction_commonScale
    {J : Type*} [Fintype J] (v : J → ℝ) {c : ℝ} (hc : c ≠ 0) :
    (fun i ↦ (c * v i) / ∑ j, c * v j) =
      fun i ↦ v i / ∑ j, v j := by
  funext i
  rw [← Finset.mul_sum]
  exact mul_div_mul_left (v i) (∑ j, v j) hc

end

end ProofProject
