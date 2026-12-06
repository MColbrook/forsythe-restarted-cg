module

public import RestartedCG.BareCoreFactorChartAnalyticStatement
public import RestartedCG.GenericCorePureReturnStatement

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

/-- The exact adjacent core factor remainders and two-step root remainder
on an arbitrary jointly analytic regular core family. -/
def BareAdjacentCoreRemainders : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
  ∀ (s : ℕ) (hs : 4 ≤ s) (ξ w : E → Fin (s+2) → ℝ) (p : E),
    let step (x : E) := generalMonicSquaredWeightMap s (ξ x)
    let w₁ (x : E) := step x (w x)
    let w₂ (x : E) := step x (w₁ x)
    let z (x : E) := bareCoreFactorCoordinates s (by omega : 2 ≤ s) (ξ x) (w x)
    let z₁ (x : E) := bareCoreFactorCoordinates s (by omega : 2 ≤ s) (ξ x) (w₁ x)
    let a₂ (x : E) := bareCoreRecoveryRoot s (ξ x) (w₂ x)
    let Δ (x : E) := Lagrange.nodal Finset.univ (ξ x)
    let iU : Fin s := ⟨0, by omega⟩
    let U (x : E) := (z x).2 iU
    let C₁ (x : E) := canonicalMonicEnergy s (ξ x) (w₁ x)
    (∀ i, AnalyticAt ℝ (fun x ↦ ξ x i) p) →
    (∀ i, AnalyticAt ℝ (fun x ↦ w x i) p) →
    Function.Injective (ξ p) →
    (finiteMomentGram s (ξ p) (w p)).det ≠ 0 →
    (finiteMomentGram s (ξ p) (w₁ p)).det ≠ 0 →
    (finiteMomentGram s (ξ p) (w₂ p)).det ≠ 0 →
    0 < canonicalMonicEnergy s (ξ p) (w p) → 0 < C₁ p →
    0 < canonicalMonicEnergy s (ξ p) (w₂ p) →
    ∃ RA : E → ℝ, ∃ RB : E → Fin s → ℝ,
      AnalyticAt ℝ RA p ∧ AnalyticAt ℝ RB p ∧
      ∀ᶠ x in 𝓝 p,
        a₂ x - (z x).1 = 2*(U x)*(Δ x).eval (z x).1 / C₁ x + (U x)^2 * RA x ∧
        (z₁ x).2 - (z x).2 = (U x)^2 • RB x

end RestartedCG
