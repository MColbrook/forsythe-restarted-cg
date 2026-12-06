module

public import RestartedCG.BareCoreFactorChartAnalyticStatement
public import ProofProject.SpectralAnalyticPolynomialFamilies

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

/-- The degree-2s product determined by the raw core factor coordinates. -/
noncomputable def bareCoreFactorProduct (s : ℕ) (ξ : Fin (s + 2) → ℝ)
    (a U c : ℝ) (H : ℝ[X]) : ℝ[X] :=
  let Δ := Lagrange.nodal Finset.univ ξ
  C c + Δ * H + C U * corePolynomialDividedDifference Δ a

/-- The scalar and polynomial coordinates specify a jointly analytic
monic product near a regular core, with its exact degree. -/
def BareCoreFactorTargetAnalytic : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
  ∀ (s : ℕ) (ξ : E → Fin (s + 2) → ℝ) (a U c : E → ℝ) (H : E → ℝ[X]) (p : E),
    let F (x : E) := bareCoreFactorProduct s (ξ x) (a x) (U x) (c x) (H x)
    4 ≤ s →
    (∀ i, AnalyticAt ℝ (fun x ↦ ξ x i) p) →
    AnalyticAt ℝ a p → AnalyticAt ℝ U p → AnalyticAt ℝ c p →
    SpectralPolynomialCoeffAnalyticAt H p →
    (∀ᶠ x in 𝓝 p, IsMonicOfDegree (H x) (s-2)) →
    SpectralPolynomialCoeffAnalyticAt F p ∧
      ∀ᶠ x in 𝓝 p, IsMonicOfDegree (F x) (2*s)

end RestartedCG
