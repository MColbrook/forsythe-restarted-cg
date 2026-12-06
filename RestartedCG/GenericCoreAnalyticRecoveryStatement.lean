module

public import RestartedCG.GenericCoreRecoveryStatement
public import RestartedCG.GenericCoprimeProductChartStatement

@[expose] public section


namespace RestartedCG

open Polynomial
open scoped Topology

abbrev GenericCoreCoordinates (s : ℕ) := ℝ × ℝ × ℝ × (Fin (s - 2) → ℝ)

/-- The right-hand side of (neg-core), in the free coordinates
`(a, U, C₊, lower coefficients of H - H₀)`. -/
noncomputable def genericCoreProduct (s : ℕ) (Δ H₀ : ℝ[X]) (z : GenericCoreCoordinates s) : ℝ[X] :=
  C z.2.2.1 + Δ * (H₀ + coreFactorVariation (s - 2) z.2.2.2) +
    C z.2.1 * corePolynomialDividedDifference Δ z.1

noncomputable def genericCoreRawWeight (s : ℕ) (ξ : Fin (s + 2) → ℝ)
    (D : ℝ[X]) (a : ℝ) (i : Fin (s + 2)) : ℝ :=
  (ξ i - a) / (D.eval (ξ i) * (Lagrange.nodal Finset.univ ξ).derivative.eval (ξ i))

/-- Analytic recovery of both monic factors and positive probability weights
from the full $(a,U,\mathbf b)$ core coordinates at any positive regular
coprime sheet. The polynomial factors are expressed by their lower
coefficient variations from `P`, `Q`, and `H₀`. -/
def genericCoreAnalyticRecoveryStatement : Prop :=
  ∀ (s : ℕ) (ξ : Fin (s + 2) → ℝ) (P Q H₀ : ℝ[X]) (a₀ C₀ : ℝ),
    let Δ := Lagrange.nodal Finset.univ ξ
    let z₀ : GenericCoreCoordinates s := (a₀, 0, C₀, 0)
    4 ≤ s → Function.Injective ξ → IsMonicOfDegree P s → IsMonicOfDegree Q s →
    IsMonicOfDegree H₀ (s - 2) → IsCoprime P Q → 0 < C₀ →
    P * Q = C C₀ + Δ * H₀ → (∀ i, 0 < genericCoreRawWeight s ξ P a₀ i) →
    ∃ (split : GenericCoreCoordinates s → (Fin s → ℝ) × (Fin s → ℝ))
      (weight : GenericCoreCoordinates s → Fin (s + 2) → ℝ),
      split z₀ = 0 ∧ AnalyticAt ℝ split z₀ ∧ AnalyticAt ℝ weight z₀ ∧
      weight z₀ = (fun i ↦ (∑ j, genericCoreRawWeight s ξ P a₀ j)⁻¹ *
        genericCoreRawWeight s ξ P a₀ i) ∧
      ∀ᶠ z in 𝓝 z₀,
        let D := P + coreFactorVariation s (split z).1
        let Dplus := Q + coreFactorVariation s (split z).2
        let v := genericCoreRawWeight s ξ D z.1
        D * Dplus = genericCoreProduct s Δ H₀ z ∧
        IsMonicOfDegree D s ∧ IsMonicOfDegree Dplus s ∧
        0 < z.2.2.1 ∧ (∀ i, D.eval (ξ i) ≠ 0) ∧ (∀ i, 0 < v i) ∧
        (∀ i, weight z i = (∑ j, v j)⁻¹ * v i) ∧
        (∑ i, weight z i) = 1 ∧ (∀ i, 0 < weight z i)

end RestartedCG
