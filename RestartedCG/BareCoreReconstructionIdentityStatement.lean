module

public import RestartedCG.BareCoreFactorTargetAnalyticStatement
public import RestartedCG.GenericCoreRecoveryStatement

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject

/-- The decoded raw core state, with the monic H factor stored by its
lower coefficients. -/
noncomputable def bareCoreFactorState (s : ℕ) (a U c : ℝ) (H : ℝ[X]) : ℝ × (Fin s → ℝ) :=
  (a, fun j ↦ if j.1 = 0 then U else if j.1 = 1 then c else H.coeff (j.1 - 2))

/-- The exact inverse chart formula for the normalized core masses. -/
noncomputable def bareCoreReconstructedWeights (s : ℕ) (ξ : Fin (s+2) → ℝ)
    (a : ℝ) (D : ℝ[X]) : Fin (s+2) → ℝ :=
  let Δ := Lagrange.nodal Finset.univ ξ
  let v (i : Fin (s+2)) := (ξ i-a) / (D.eval (ξ i) * Δ.derivative.eval (ξ i))
  fun i ↦ (∑ j, v j)⁻¹ * v i

/-- Exact reconstruction and forward-chart recovery on the positive
regular core. The two reconstructed factors are the actual canonical
polynomials on the two consecutive measures. -/
def BareCoreReconstructionIdentity : Prop :=
  ∀ (s : ℕ) (hs : 4 ≤ s) (ξ : Fin (s+2) → ℝ) (D DPlus H : ℝ[X]) (a U c : ℝ),
    let Δ := Lagrange.nodal Finset.univ ξ
    let v (i : Fin (s+2)) := (ξ i-a) / (D.eval (ξ i) * Δ.derivative.eval (ξ i))
    let w := bareCoreReconstructedWeights s ξ a D
    let wPlus := generalMonicSquaredWeightMap s ξ w
    Function.Injective ξ → IsMonicOfDegree D s → IsMonicOfDegree DPlus s → 0 < c →
    (∀ i, D.eval (ξ i) ≠ 0) → (∀ i, 0 < v i) →
    D * DPlus = bareCoreFactorProduct s ξ a U c H →
    (∑ i, w i) = 1 ∧ (∀ i, 0 < w i) ∧
      (finiteMomentGram s ξ w).det ≠ 0 ∧ (finiteMomentGram s ξ wPlus).det ≠ 0 ∧
      canonicalMonicPolynomial s ξ w = D ∧ canonicalMonicPolynomial s ξ wPlus = DPlus ∧
      bareCoreFactorCoordinates s (by omega : 2 ≤ s) ξ w = bareCoreFactorState s a U c H

end RestartedCG
