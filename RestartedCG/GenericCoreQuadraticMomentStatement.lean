module

public import RestartedCG.GenericCoreDivisionStatement

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject

/-- The first-order nodal defect cancels in the moments of the twice
restarted measure. This is the exact arbitrary-degree identity underlying
the quadratic change of the incoming monic polynomial. -/
def GenericCoreQuadraticMoment : Prop :=
  ∀ (s : ℕ) (ξ w wPlus wNext : Fin (s + 2) → ℝ)
    (D DPlus v : ℝ[X]) (a U ν CPlus : ℝ),
    let Δ := Lagrange.nodal Finset.univ ξ
    let e (i : Fin (s + 2)) := D.eval (ξ i) * DPlus.eval (ξ i) - CPlus
    Function.Injective ξ → v.natDegree < s → ν ≠ 0 → CPlus ≠ 0 →
    (∀ i, w i * D.eval (ξ i) = ν * (ξ i - a) / Δ.derivative.eval (ξ i)) →
    (∀ i, wPlus i = w i * (D.eval (ξ i)) ^ 2 / ν) →
    (∀ i, wNext i = wPlus i * (DPlus.eval (ξ i)) ^ 2 / CPlus) →
    (∑ i, wPlus i * DPlus.eval (ξ i) * v.eval (ξ i)) = 0 →
    (∀ i, e i = U * (corePolynomialDividedDifference Δ a).eval (ξ i)) →
    (∑ i, wNext i * D.eval (ξ i) * v.eval (ξ i)) =
      (∑ i, w i * D.eval (ξ i) * e i ^ 2 * v.eval (ξ i)) / (ν * CPlus)

end RestartedCG
