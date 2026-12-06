module

public import RestartedCG.GenericCoreForwardChartStatement
public import RestartedCG.GenericCoreRecoveryStatement

@[expose] public section


namespace RestartedCG

open Polynomial
open scoped BigOperators

/-- The forward chart recovers all four supplied coordinates from the
positive weights reconstructed via the factor identity. Its polynomials
are the actual canonical incoming and outgoing monic polynomials. -/
def genericCoreChartRoundTripStatement : Prop :=
  ∀ (s : ℕ) (ξ : Fin (s + 2) → ℝ) (D Dplus H : ℝ[X]) (a U Cplus : ℝ),
    let Δ := Lagrange.nodal Finset.univ ξ
    let v := genericCoreRawWeight s ξ D a
    let w := fun i ↦ (∑ j, v j)⁻¹ * v i
    4 ≤ s → Function.Injective ξ → IsMonicOfDegree D s → IsMonicOfDegree Dplus s →
    0 < Cplus → (∀ i, D.eval (ξ i) ≠ 0) → (∀ i, 0 < v i) →
    D * Dplus = C Cplus + Δ * H + C U * corePolynomialDividedDifference Δ a →
    genericCoreForwardChart s ξ w = (a, U, Cplus, fun j : Fin (s - 2) ↦ H.coeff j)

end RestartedCG
