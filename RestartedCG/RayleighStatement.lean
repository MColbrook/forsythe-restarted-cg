module

public import Mathlib

@[expose] public section


open Polynomial
open scoped BigOperators

namespace ForsytheCG

/-- The linear functional of an atomic measure. -/
noncomputable def finiteMoment (X : Finset ℝ) (ν : ℝ → ℝ) (p : ℝ[X]) : ℝ :=
  ∑ x ∈ X, ν x * p.eval x

/-- The Gaussian quadrature weight obtained by integrating the cardinal polynomial. -/
noncomputable def gaussWeight (X : Finset ℝ) (ν : ℝ → ℝ) (S : Finset ℝ) (ξ : ℝ) : ℝ :=
  finiteMoment X ν (Lagrange.basis S id ξ)

set_option linter.unusedVariables false in
def FiniteOrthogonalityQuadrature : Prop :=
  ∀
    (X : Finset ℝ) (ν : ℝ → ℝ) (S : Finset ℝ) (K : ℝ[X])
    (hS : S.Nonempty) (hK : K.Monic) (hdeg : K.natDegree = S.card)
    (hζ : ∀ ξ ∈ S, K.eval ξ = 0)
    (hortho : ∀ q : ℝ[X], q.natDegree < S.card → finiteMoment X ν (K * q) = 0)
    (p : ℝ[X]) (hp : p.natDegree < 2 * S.card),
    finiteMoment X ν p = ∑ ξ ∈ S, gaussWeight X ν S ξ * p.eval ξ

set_option linter.unusedVariables false in
def CenteredQuotientMoment : Prop :=
  ∀
    (X : Finset ℝ) (ν : ℝ → ℝ) (K : ℝ[X]) (a : ℝ)
    (hdeg : 0 < K.natDegree) (ha : K.eval a = 0) (hgap : a ∉ X)
    (hortho : ∀ q : ℝ[X], q.natDegree < K.natDegree →
      finiteMoment X ν (K * q) = 0),
    (∑ x ∈ X, ν x * (K.eval x / (x - a)) ^ 2 * (x - a)) = 0

set_option linter.unusedVariables false in
def ShiftedPolynomialRayleighBound : Prop :=
  ∀
    (X : Finset ℝ) (ν : ℝ → ℝ) (S : Finset ℝ) (K : ℝ[X])
    (hν : ∀ x ∈ X, 0 ≤ ν x)
    (hS : S.Nonempty) (hK : K.Monic) (hdeg : K.natDegree = S.card)
    (hζ : ∀ ξ ∈ S, K.eval ξ = 0)
    (hortho : ∀ q : ℝ[X], q.natDegree < S.card → finiteMoment X ν (K * q) = 0)
    (p : ℝ[X]) (hp : p.natDegree < S.card)
    (a c : ℝ) (hc : ∀ ξ ∈ S, ξ ≤ c)
    (hden : 0 < ∑ x ∈ X, ν x * (p.eval x) ^ 2),
    (∑ x ∈ X, ν x * (x - a) * (p.eval x) ^ 2) /
      (∑ x ∈ X, ν x * (p.eval x) ^ 2) ≤ c - a

set_option linter.unusedVariables false in
def DualTransportGapRatio : Prop :=
  ∀
    (X S : Finset ℝ) (ν₀ ν₂ : ℝ → ℝ) (K₀ K₁ K₂ : ℝ[X]) (a b c left α C : ℝ)
    (hgap : ∀ x ∈ X, x ≤ left ∨ α ≤ x)
    (ha : left < a ∧ a < α) (hb : left < b ∧ b < α)
    (hν₀ : ∀ x ∈ X, 0 < ν₀ x) (hν₂ : ∀ x ∈ X, 0 ≤ ν₂ x)
    (hK₀ : 0 < K₀.natDegree) (hdeg₁ : K₁.natDegree = S.card)
    (hroot₀ : K₀.eval a = 0) (hroot₁ : K₁.eval b = 0)
    (hS : S.Nonempty) (hK₂ : K₂.Monic) (hdeg₂ : K₂.natDegree = S.card)
    (hroot₂ : ∀ ξ ∈ S, K₂.eval ξ = 0) (hc : ∀ ξ ∈ S, ξ ≤ c)
    (hortho₀ : ∀ q : ℝ[X], q.natDegree < K₀.natDegree → finiteMoment X ν₀ (K₀ * q) = 0)
    (hortho₂ : ∀ q : ℝ[X], q.natDegree < S.card → finiteMoment X ν₂ (K₂ * q) = 0)
    (hC : 0 < C)
    (htransport : ∀ x ∈ X, ν₂ x * (K₁.eval x) ^ 2 = C * (ν₀ x * (K₀.eval x) ^ 2))
    (hactive : ∃ x ∈ X, K₀.eval x ≠ 0),
    (α - c) / (α - b) ≤ (α - b) / (α - a)

end ForsytheCG
