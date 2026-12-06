module

public import RestartedCG.BareRawCompactSourceExpansionStatement

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

/-- For analytic moving nodes, the coprime core factors determine the return and its leading
field. On every compact subset of the coordinate neighbourhood a common bound holds for the
remainder and its first derivative. -/
def BareSourceWeightedExpansion : Prop :=
  ∀ (s : ℕ) (hs : 4 ≤ s) (y₀ : ℝ × GenericWeightedState s)
    (ξ : ℝ → Fin (s+2) → ℝ) (η : ℝ → Fin 2 → ℝ) (c : ℝ → ℝ) (H : ℝ → ℝ[X])
    (P₀ Q₀ : ℝ[X]),
    let q₀ := y₀.1
    let a₀ := y₀.2.1
    let p₀ : RawCoreChart s := ((q₀,a₀),0)
    let Δ (q : ℝ) := Lagrange.nodal Finset.univ (ξ q)
    (∀ᶠ q in 𝓝 q₀, (∀ i, AnalyticAt ℝ (fun r ↦ ξ r i) q) ∧
      (∀ h, AnalyticAt ℝ (fun r ↦ η r h) q) ∧ AnalyticAt ℝ c q ∧
      SpectralPolynomialCoeffAnalyticAt H q ∧ IsMonicOfDegree (H q) (s-2) ∧
      ∀ h, (C (c q)+Δ q*H q).eval (η q h) = -c q) →
    IsMonicOfDegree P₀ s → IsMonicOfDegree Q₀ s → IsCoprime P₀ Q₀ →
    C (c q₀)+Δ q₀*H q₀ = P₀*Q₀ → Function.Injective (ξ q₀) → 0 < c q₀ →
    (∀ i, P₀.eval (ξ q₀ i) ≠ 0) →
    (∀ i, 0 < (ξ q₀ i-a₀)/(P₀.eval (ξ q₀ i)*(Δ q₀).derivative.eval (ξ q₀ i))) →
    (∀ i, ξ q₀ i ≠ a₀) → (∀ i h, ξ q₀ i ≠ η q₀ h) → (∀ h, η q₀ h ≠ a₀) →
    P₀.eval a₀ ≠ 0 → Q₀.eval a₀ ≠ 0 →
    ∃ w : RawCoreChart s → Fin (s+2) → ℝ,
      let P (qa : ℝ × ℝ) := canonicalMonicPolynomial s (ξ qa.1) (w (qa,0))
      let Q (qa : ℝ × ℝ) := canonicalMonicPolynomial s (ξ qa.1)
        (generalMonicSquaredWeightMap s (ξ qa.1) (w (qa,0)))
      let F := bareRawRestart s hs ξ η c H w
      let g := sourceWeightedRestartField s hs Δ η c P Q F
      let raw := F ∘ rawWeightedInput s
      P (q₀,a₀) = P₀ ∧ Q (q₀,a₀) = Q₀ ∧
      ∃ r > 0, ∀ K : Set (ℝ × GenericWeightedState s), IsCompact K → K ⊆ Metric.ball y₀ r →
      ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ 1 ≤ N ∧
        ∀ n ≥ N, ∀ y ∈ K,
          AnalyticAt ℝ (genericWeightedDefect s raw g n) y ∧
          ‖genericWeightedDefect s raw g n y‖ ≤ C/(n : ℝ)^2 ∧
          ‖fderiv ℝ (genericWeightedDefect s raw g n) y‖ ≤ C/(n : ℝ)^2

end RestartedCG
