module

public import Mathlib

@[expose] public section


open scoped BigOperators

namespace RestartedCG

open Polynomial

/-- A single coordinate of the finite spectral-weight update. The dual
relation is `w P = H K / D'`. The squared ratio of successive dual
polynomials is multiplied by the same scalar `H₀ / H₁` at every node. -/
def DualWeightTransport : Prop :=
  ∀ (D w₀ w₁ w₂ P₀ P₁ K₀ K₁ H₀ H₁ : ℝ),
    D ≠ 0 → 0 < w₀ → 0 < w₂ → 0 < H₀ → 0 < H₁ →
    w₁ = w₀ * P₀ ^ 2 / H₀ → w₂ = w₁ * P₁ ^ 2 / H₁ →
    w₀ * P₀ = H₀ * K₀ / D → w₁ * P₁ = H₁ * K₁ / D →
    (P₀ * P₁) * K₀ = H₁ * K₁ ∧
      (D ^ 2 * w₂)⁻¹ = (H₀ / H₁) * (D ^ 2 * w₀)⁻¹ * (K₀ / K₁) ^ 2


/-- Finite duality for a monic orthogonal polynomial P. The nodal
polynomial D has the distinct nodes as its roots, and H is the squared
weighted norm of P. The displayed relation fixes all values of K. -/
def FiniteOrthogonalDuality.{u} : Prop :=
  ∀ {ι : Type u} [DecidableEq ι] (S : Finset ι) (x w : ι → ℝ)
    (s : ℕ) (P : ℝ[X]) (H : ℝ),
    Set.InjOn x S → s < S.card → (∀ i ∈ S, 0 < w i) →
    P.Monic → P.natDegree = s → 0 < H →
    H = (∑ i ∈ S, w i * (P.eval (x i)) ^ 2) →
    (∀ F : ℝ[X], F.degree < s →
      (∑ i ∈ S, w i * P.eval (x i) * F.eval (x i)) = 0) →
    let D := Lagrange.nodal S x
    let d := S.card - s - 1
    ∃ K : ℝ[X], K.Monic ∧ K.natDegree = d ∧
      (∀ i ∈ S, w i * P.eval (x i) = H * K.eval (x i) / D.derivative.eval (x i)) ∧
      (∀ F : ℝ[X], F.degree < d →
        (∑ i ∈ S, ((D.derivative.eval (x i)) ^ 2 * w i)⁻¹ *
          K.eval (x i) * F.eval (x i)) = 0)


end RestartedCG
