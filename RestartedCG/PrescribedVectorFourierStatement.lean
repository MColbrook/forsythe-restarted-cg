module

public import RestartedCG.QuarticExamplePeriodicParsevalStatement
public import RestartedCG.QuarticExampleLiteralNewtonStatement

@[expose] public section


open MeasureTheory

namespace ForsytheCG

abbrev PeriodicRealVector (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev PeriodicComplexVector (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- Complex Fourier analysis of the actual real, unnormalized vector L². -/
structure PrescribedVectorFourier (n : ℕ) where
  coefficient : PrescribedStateL2 (PeriodicRealVector n) → ℤ → PeriodicComplexVector n
  coefficientFormula : ∀ f k i, (coefficient f k).ofLp i =
    fourierCoeff (fun t ↦ ((f t).ofLp i : ℂ)) k
  parseval : ∀ f, HasSum (fun k ↦ (2*Real.pi) * ‖coefficient f k‖^2) (‖f‖^2)
  real : ∀ f k i, (coefficient f (-k)).ofLp i = star ((coefficient f k).ofLp i)
  surjective : ∀ a : ℤ → PeriodicComplexVector n,
    (∀ k i, (a (-k)).ofLp i = star ((a k).ofLp i)) →
    Summable (fun k ↦ ‖a k‖^2) → ∃ f, coefficient f = a
  injective : Function.Injective coefficient

end ForsytheCG
