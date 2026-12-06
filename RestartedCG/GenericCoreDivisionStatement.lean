module

public import ProofProject.TwoRestartFactorHMonic

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject

/-- The polynomial divided difference at the recovery root, including its
value at that root by polynomial evaluation. -/
noncomputable def corePolynomialDividedDifference (Δ : ℝ[X]) (a : ℝ) : ℝ[X] :=
  Δ /ₘ (X - C a)

/-- Quotient, remainder and change of recovery coordinate on a core with `s + 2` distinct nodes.
Both nodal representations follow from the first-moment identities. -/
def genericCoreDivisionStatement : Prop :=
  ∀ (s : ℕ) (ξ w wPlus : Fin (s + 2) → ℝ) (D DPlus : ℝ[X]) (a aPlus ν CPlus : ℝ),
    let Δ := Lagrange.nodal Finset.univ ξ
    4 ≤ s → Function.Injective ξ → IsMonicOfDegree D s → IsMonicOfDegree DPlus s →
    0 < ν → 0 < CPlus →
    (∀ i, w i * D.eval (ξ i) = ν * (ξ i - a) / Δ.derivative.eval (ξ i)) →
    (∀ i, wPlus i = w i * (D.eval (ξ i)) ^ 2 / ν) →
    (∀ i, wPlus i * DPlus.eval (ξ i) = CPlus * (ξ i - aPlus) / Δ.derivative.eval (ξ i)) →
    let F := (X - C a) * D * DPlus
    let Q := F /ₘ Δ
    let H := Q /ₘ (X - C a)
    let U := Q.eval a
    F %ₘ Δ = C CPlus * (X - C aPlus) ∧
    Q = (X - C a) * H + C U ∧ IsMonicOfDegree H (s - 2) ∧
    (X - C a) * corePolynomialDividedDifference Δ a = Δ - C (Δ.eval a) ∧
    D * DPlus = C CPlus + Δ * H + C U * corePolynomialDividedDifference Δ a ∧
    aPlus - a = U * Δ.eval a / CPlus

end RestartedCG
