module

public import RestartedCG.BareAdjacentCoreRemaindersStatement
public import RestartedCG.GenericCoreTwoChartRemainderStatement
public import RestartedCG.BareFullReturnAnalyticAtCoreStatement

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

/-- The unscaled two-restart return on the core in factor coordinates, including its analytic
quadratic remainders and the displacement of the root. -/
def BarePureCoreReturnRemainders : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
  ∀ (s : ℕ) (hs : 4 ≤ s) (ξ w : E → Fin (s+2) → ℝ) (η : E → Fin 2 → ℝ) (p : E) (c : ℝ),
    let w₁ (x : E) := generalMonicSquaredWeightMap s (ξ x) (w x)
    let z (x : E) := bareCoreFactorCoordinates s (by omega : 2 ≤ s) (ξ x) (w x)
    let G (x : E) := bareFullFactorReturn s (by omega : 2 ≤ s) (ξ x) (w x) (η x) 0
    let Δ (x : E) := Lagrange.nodal Finset.univ (ξ x)
    let iU : Fin s := ⟨0, by omega⟩
    let U (x : E) := (z x).2 iU
    let C₁ (x : E) := canonicalMonicEnergy s (ξ x) (w₁ x)
    (∀ i, AnalyticAt ℝ (fun x ↦ ξ x i) p) →
    (∀ i, AnalyticAt ℝ (fun x ↦ w x i) p) →
    Function.Injective (ξ p) → (∑ i, w p i) = 1 → 0 < c →
    (finiteMomentGram s (ξ p) (w p)).det ≠ 0 →
    (finiteMomentGram s (ξ p) (w₁ p)).det ≠ 0 →
    (∀ i, (canonicalMonicPolynomial s (ξ p) (w p)).eval (ξ p i) *
      (canonicalMonicPolynomial s (ξ p) (w₁ p)).eval (ξ p i) = c) →
    ∃ RA : E → ℝ, ∃ RB : E → Fin s → ℝ,
      AnalyticAt ℝ RA p ∧ AnalyticAt ℝ RB p ∧
      ∀ᶠ x in 𝓝 p,
        (G x).1.1 = (z x).1 + 2*(U x)*(Δ x).eval (z x).1/C₁ x + (U x)^2 * RA x ∧
        (G x).1.2 = (z x).2 + (U x)^2 • RB x ∧
        (G x).2 = 0

end RestartedCG
