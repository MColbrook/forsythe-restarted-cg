module

public import RestartedCG.GenericCoreDivisionStatement
public import Mathlib.Algebra.Polynomial.RingDivision

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject

/-- Extraction of the two changing factor coordinates from the quadratic
coefficient displacement. The coefficient of degree s+1 in the remainder
is U, independent of the base point of the divided difference. -/
def GenericCoreQuadraticFactorChange : Prop :=
  ∀ (s : ℕ) (Δ D DPlus DNext H HPlus R : ℝ[X])
    (a aPlus U UPlus CPlus CNext : ℝ),
    let T := DPlus * R
    IsMonicOfDegree Δ (s + 2) →
    D * DPlus = C CPlus + Δ * H + C U * corePolynomialDividedDifference Δ a →
    DPlus * DNext = C CNext + Δ * HPlus + C UPlus * corePolynomialDividedDifference Δ aPlus →
    DNext - D = U^2 • R →
    HPlus - H = U^2 • (T /ₘ Δ) ∧
      UPlus - U = U^2 * (T %ₘ Δ).coeff (s + 1)

end RestartedCG
