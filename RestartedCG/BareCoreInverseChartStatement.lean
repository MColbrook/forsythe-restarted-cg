module

public import RestartedCG.BareCoreReconstructionIdentityStatement
public import RestartedCG.BareMonicProductSplitStatement

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

/-- The jointly analytic inverse core chart constructed from moving
nodes and the bare coprime factor pair at the base point. -/
def BareCoreInverseChart : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
  ∀ (s : ℕ) (hs : 4 ≤ s) (ξ : E → Fin (s+2) → ℝ)
    (a U c : E → ℝ) (H : E → ℝ[X]) (P Q : ℝ[X]) (p : E),
    let Δ (x : E) := Lagrange.nodal Finset.univ (ξ x)
    let target (x : E) := bareCoreFactorProduct s (ξ x) (a x) (U x) (c x) (H x)
    (∀ i, AnalyticAt ℝ (fun x ↦ ξ x i) p) →
    AnalyticAt ℝ a p → AnalyticAt ℝ U p → AnalyticAt ℝ c p →
    SpectralPolynomialCoeffAnalyticAt H p →
    (∀ᶠ x in 𝓝 p, IsMonicOfDegree (H x) (s-2)) →
    IsMonicOfDegree P s → IsMonicOfDegree Q s → IsCoprime P Q →
    target p = P*Q → Function.Injective (ξ p) → 0 < c p →
    (∀ i, P.eval (ξ p i) ≠ 0) →
    (∀ i, 0 < (ξ p i-a p) / (P.eval (ξ p i) * (Δ p).derivative.eval (ξ p i))) →
    ∃ D DPlus : E → ℝ[X],
      let weight (x : E) := bareCoreReconstructedWeights s (ξ x) (a x) (D x)
      D p = P ∧ DPlus p = Q ∧
      SpectralPolynomialCoeffAnalyticAt D p ∧ SpectralPolynomialCoeffAnalyticAt DPlus p ∧
      AnalyticAt ℝ weight p ∧
      (∀ᶠ x in 𝓝 p, D x * DPlus x = target x ∧
        (∑ i, weight x i) = 1 ∧ (∀ i, 0 < weight x i) ∧
        (finiteMomentGram s (ξ x) (weight x)).det ≠ 0 ∧
        (finiteMomentGram s (ξ x) (generalMonicSquaredWeightMap s (ξ x) (weight x))).det ≠ 0 ∧
        canonicalMonicPolynomial s (ξ x) (weight x) = D x ∧
        canonicalMonicPolynomial s (ξ x) (generalMonicSquaredWeightMap s (ξ x) (weight x)) = DPlus x ∧
        bareCoreFactorCoordinates s (by omega : 2 ≤ s) (ξ x) (weight x) =
          bareCoreFactorState s (a x) (U x) (c x) (H x)) ∧
      ∀ (L R : E → ℝ[X]), L p = P → R p = Q →
        SpectralPolynomialCoeffAnalyticAt L p → SpectralPolynomialCoeffAnalyticAt R p →
        (∀ᶠ x in 𝓝 p, IsMonicOfDegree (L x) s ∧ IsMonicOfDegree (R x) s ∧ L x * R x = target x) →
        ∀ᶠ x in 𝓝 p, L x = D x ∧ R x = DPlus x

end RestartedCG
