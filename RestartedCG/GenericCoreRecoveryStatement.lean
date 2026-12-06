module

public import RestartedCG.GenericCoreDivisionStatement

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject
open scoped BigOperators

/-- Recover the two positive core measures from the factor product and
the recovery coordinate, with the exact restart and energy identities. -/
def genericCoreRecoveryStatement : Prop :=
  ∀ (s : ℕ) (ξ : Fin (s + 2) → ℝ) (D DPlus H : ℝ[X]) (a U CPlus : ℝ),
    let Δ := Lagrange.nodal Finset.univ ξ
    let v := fun i ↦ (ξ i - a) / (D.eval (ξ i) * Δ.derivative.eval (ξ i))
    let ν := (∑ i, v i)⁻¹
    let w := fun i ↦ ν * v i
    let wPlus := fun i ↦ w i * (D.eval (ξ i)) ^ 2 / ν
    let aPlus := a + U * Δ.eval a / CPlus
    Function.Injective ξ → IsMonicOfDegree D s → IsMonicOfDegree DPlus s → 0 < CPlus →
    (∀ i, D.eval (ξ i) ≠ 0) → (∀ i, 0 < v i) →
    D * DPlus = C CPlus + Δ * H + C U * corePolynomialDividedDifference Δ a →
    0 < ν ∧ (∑ i, w i) = 1 ∧ (∀ i, 0 < w i) ∧
    (∀ i, w i * D.eval (ξ i) = ν * (ξ i - a) / Δ.derivative.eval (ξ i)) ∧
    (∀ p : ℝ[X], p.natDegree < s → ∑ i, w i * D.eval (ξ i) * p.eval (ξ i) = 0) ∧
    (∑ i, w i * (D.eval (ξ i)) ^ 2) = ν ∧
    (∑ i, wPlus i) = 1 ∧ (∀ i, 0 < wPlus i) ∧
    (∀ i, wPlus i * DPlus.eval (ξ i) = CPlus * (ξ i - aPlus) / Δ.derivative.eval (ξ i)) ∧
    (∀ p : ℝ[X], p.natDegree < s → ∑ i, wPlus i * DPlus.eval (ξ i) * p.eval (ξ i) = 0) ∧
    (∑ i, wPlus i * (DPlus.eval (ξ i)) ^ 2) = CPlus

end RestartedCG
