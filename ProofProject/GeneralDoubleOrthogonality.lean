module

public import Mathlib

@[expose] public section


/-!
# Degree-independent double orthogonality

This module isolates the algebra common to the restart-two and restart-three
coefficient arguments.  It knows nothing about how an orthogonal
factor is constructed or what its degree is.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Two consecutive multiplicative weight updates. -/
theorem two_weight_updates
    {w₀ w₁ w₂ p₀ p₁ : ι → ℝ} {H₀ H₁ : ℝ}
    (hupdate₀ : ∀ i, w₁ i = w₀ i * p₀ i ^ 2 / H₀)
    (hupdate₁ : ∀ i, w₂ i = w₁ i * p₁ i ^ 2 / H₁)
    (hH₀ : H₀ ≠ 0) (hH₁ : H₁ ≠ 0) (i : ι) :
    w₂ i = w₀ i * (p₀ i * p₁ i) ^ 2 / (H₀ * H₁) := by
  rw [hupdate₁ i, hupdate₀ i]
  field_simp [hH₀, hH₁]

/--
Degree-independent double orthogonality.  In an application, `p₀`, `p₁`, and
`p₂` are the nodal values of three consecutive monic degree-`r` orthogonal
polynomials, while `phi` is the nodal value of an arbitrary test polynomial of
degree less than `r`.
-/
theorem general_double_orthogonality
    {w₀ w₁ w₂ p₀ p₁ p₂ phi : ι → ℝ} {H₀ H₁ : ℝ}
    (hupdate₀ : ∀ i, w₁ i = w₀ i * p₀ i ^ 2 / H₀)
    (hupdate₁ : ∀ i, w₂ i = w₁ i * p₁ i ^ 2 / H₁)
    (hH₀ : H₀ ≠ 0) (hH₁ : H₁ ≠ 0)
    (horth₀ : ∑ i, w₀ i * p₀ i * phi i = 0)
    (horth₁ : ∑ i, w₁ i * p₁ i * phi i = 0)
    (horth₂ : ∑ i, w₂ i * p₂ i * phi i = 0) :
    ∑ i, w₂ i * (p₂ i - p₀ i) * phi i =
      -(H₀ * H₁)⁻¹ *
        ∑ i, w₀ i * p₀ i * phi i * (p₀ i * p₁ i - H₁) ^ 2 := by
  let q : ι → ℝ := fun i ↦ p₀ i * p₁ i
  have hlinear : ∑ i, w₀ i * p₀ i * phi i * (q i - H₁) = 0 := by
    have hq : ∑ i, w₀ i * p₀ i * phi i * q i = 0 := by
      calc
        ∑ i, w₀ i * p₀ i * phi i * q i =
            H₀ * (∑ i, w₁ i * p₁ i * phi i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          have hw : H₀ * w₁ i = w₀ i * p₀ i ^ 2 := by
            rw [hupdate₀ i]
            field_simp [hH₀]
          dsimp [q]
          calc
            w₀ i * p₀ i * phi i * (p₀ i * p₁ i) =
                (w₀ i * p₀ i ^ 2) * (p₁ i * phi i) := by ring
            _ = (H₀ * w₁ i) * (p₁ i * phi i) := by rw [hw]
            _ = H₀ * (w₁ i * p₁ i * phi i) := by ring
        _ = 0 := by rw [horth₁, mul_zero]
    calc
      ∑ i, w₀ i * p₀ i * phi i * (q i - H₁) =
          (∑ i, w₀ i * p₀ i * phi i * q i) -
            H₁ * (∑ i, w₀ i * p₀ i * phi i) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [hq, horth₀]; ring
  have hexpand :
      ∑ i, w₀ i * p₀ i * phi i * q i ^ 2 =
        ∑ i, w₀ i * p₀ i * phi i * (q i - H₁) ^ 2 := by
    calc
      ∑ i, w₀ i * p₀ i * phi i * q i ^ 2 =
          ∑ i, w₀ i * p₀ i * phi i *
            ((q i - H₁) ^ 2 + 2 * H₁ * (q i - H₁) + H₁ ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = (∑ i, w₀ i * p₀ i * phi i * (q i - H₁) ^ 2) +
          2 * H₁ * (∑ i, w₀ i * p₀ i * phi i * (q i - H₁)) +
          H₁ ^ 2 * (∑ i, w₀ i * p₀ i * phi i) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ i, w₀ i * p₀ i * phi i * (q i - H₁) ^ 2 := by
        rw [hlinear, horth₀]
        ring
  calc
    ∑ i, w₂ i * (p₂ i - p₀ i) * phi i =
        -∑ i, w₂ i * p₀ i * phi i := by
      calc
        ∑ i, w₂ i * (p₂ i - p₀ i) * phi i =
            (∑ i, w₂ i * p₂ i * phi i) - ∑ i, w₂ i * p₀ i * phi i := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = -∑ i, w₂ i * p₀ i * phi i := by rw [horth₂]; ring
    _ = -(H₀ * H₁)⁻¹ * ∑ i, w₀ i * p₀ i * phi i * q i ^ 2 := by
      rw [show (∑ i, w₂ i * p₀ i * phi i) =
          (H₀ * H₁)⁻¹ * ∑ i, w₀ i * p₀ i * phi i * q i ^ 2 by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [two_weight_updates hupdate₀ hupdate₁ hH₀ hH₁ i]
        dsimp [q]
        field_simp [hH₀, hH₁]]
      ring
    _ = -(H₀ * H₁)⁻¹ *
        ∑ i, w₀ i * p₀ i * phi i * (p₀ i * p₁ i - H₁) ^ 2 := by
      rw [hexpand]

end

end ProofProject
