module

public import RestartedCG.GenericCoreDivisionStatement

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject

/-- Exact quadratic energy and recovery-root remainders for the pure
core return. The inputs are the two one-step root identities and the
first two nodal moments of the twice-restarted product. -/
def GenericCoreQuadraticScalarChange : Prop :=
  ∀ (s : ℕ) (ξ wPlus : Fin (s + 2) → ℝ) (Δ D DPlus DNext R : ℝ[X])
    (a aPlus aNext U UPlus CPlus CNext URem : ℝ),
    let dd := corePolynomialDividedDifference Δ a
    let d (i : Fin (s + 2)) := DPlus.eval (ξ i) * DNext.eval (ξ i)
    let J (i : Fin (s + 2)) := dd.eval (ξ i) + U * (DPlus * R).eval (ξ i)
    let E := (∑ i, wPlus i * (J i)^2) / CPlus
    let K := Δ.eval a / CPlus
    let A := URem * Δ.eval aPlus / CNext +
      K * dd.eval aPlus / CNext - U * Δ.eval a * E / (CPlus * CNext)
    CPlus ≠ 0 → CNext ≠ 0 →
    (∑ i, wPlus i) = 1 →
    (∑ i, wPlus i * d i) = CPlus →
    CNext = (∑ i, wPlus i * (d i)^2) / CPlus →
    (∀ i, D.eval (ξ i) * DPlus.eval (ξ i) - CPlus = U * dd.eval (ξ i)) →
    DNext - D = U^2 • R →
    UPlus - U = U^2 * URem →
    aPlus - a = U * Δ.eval a / CPlus →
    aNext - aPlus = UPlus * Δ.eval aPlus / CNext →
    CNext - CPlus = U^2 * E ∧ aNext - a = 2 * U * K + U^2 * A

end RestartedCG
