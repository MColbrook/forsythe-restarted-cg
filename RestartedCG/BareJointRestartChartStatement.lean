module

public import RestartedCG.BareCoreInverseChartStatement
public import RestartedCG.BareFullReturnAnalyticAtCoreStatement

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

/-- The moving nodes and a coprime two-cycle determine a jointly analytic chart and return map for
any analytic parametrisation of the chart and exterior masses. -/
def BareJointRestartChart : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
  ∀ (s : ℕ) (hs : 4 ≤ s) (ξ : E → Fin (s+2) → ℝ) (η e : E → Fin 2 → ℝ)
    (a U c : E → ℝ) (H : E → ℝ[X]) (P Q : ℝ[X]) (p : E),
    let Δ (x : E) := Lagrange.nodal Finset.univ (ξ x)
    let target (x : E) := bareCoreFactorProduct s (ξ x) (a x) (U x) (c x) (H x)
    (∀ i, AnalyticAt ℝ (fun x ↦ ξ x i) p) →
    (∀ h, AnalyticAt ℝ (fun x ↦ η x h) p) →
    (∀ h, AnalyticAt ℝ (fun x ↦ e x h) p) →
    AnalyticAt ℝ a p → AnalyticAt ℝ U p → AnalyticAt ℝ c p →
    SpectralPolynomialCoeffAnalyticAt H p →
    (∀ᶠ x in 𝓝 p, IsMonicOfDegree (H x) (s-2)) →
    IsMonicOfDegree P s → IsMonicOfDegree Q s → IsCoprime P Q →
    target p = P*Q → Function.Injective (ξ p) → 0 < c p →
    U p = 0 → e p = 0 →
    (∀ i, P.eval (ξ p i) ≠ 0) →
    (∀ i, 0 < (ξ p i-a p) / (P.eval (ξ p i) * (Δ p).derivative.eval (ξ p i))) →
    (∀ h, P.eval (η p h) * Q.eval (η p h) = -(c p)) →
    ∃ w : E → Fin (s+2) → ℝ,
      let G (x : E) := bareFullFactorReturn s (by omega : 2 ≤ s) (ξ x) (w x) (η x) (e x)
      let M (x : E) (h : Fin 2) := bareExternalMassMultiplier s (ξ x) (w x) (η x) (e x) h
      AnalyticAt ℝ w p ∧ AnalyticAt ℝ G p ∧
      G p = (bareCoreFactorState s (a p) (U p) (c p) (H p), 0) ∧
      (∀ h, AnalyticAt ℝ (fun x ↦ M x h) p ∧ M p h = 1) ∧
      (∀ x h, (G x).2 h = e x h * M x h) ∧
      (∀ᶠ x in 𝓝 p, (∑ i, w x i) = 1 ∧ (∀ i, 0 < w x i) ∧
        bareCoreFactorCoordinates s (by omega : 2 ≤ s) (ξ x) (w x) =
          bareCoreFactorState s (a x) (U x) (c x) (H x))

end RestartedCG
