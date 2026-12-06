module

public import RestartedCG.QuarticExamplePeriodicParsevalStatement

@[expose] public section


open MeasureTheory
open scoped BigOperators

namespace ForsytheCG

/-- An actual vector of real periodic functions with square-integrable
Fourier derivatives and the `2π` unnormalized Sobolev norm. The finite
coordinate representation carries the ambient Euclidean sum of squares. -/
def PrescribedRealPeriodicSobolev : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℤ → ℂ),
    (∀ j k, a j (-k) = star (a j k)) →
    (∀ j, Summable (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) * ‖a j k‖ ^ 2)) →
    ∃ f : Fin n → PrescribedScalarL2 × PrescribedScalarL2,
      (∀ j, (∀ᵐ t ∂(@AddCircle.haarAddCircle (2 * Real.pi) prescribedPeriodPositive),
        star ((f j).1 t) = (f j).1 t) ∧
        (∀ᵐ t ∂(@AddCircle.haarAddCircle (2 * Real.pi) prescribedPeriodPositive),
          star ((f j).2 t) = (f j).2 t)) ∧
      (∀ j k, fourierCoeff (f j).1 k = a j k) ∧
      (∀ (j : Fin n) (k : ℤ), fourierCoeff (f j).2 k = (k : ℂ) * Complex.I * a j k) ∧
      HasSum (fun k : ℤ ↦ (2 * Real.pi) * ((1 + (k : ℝ) ^ 2) * ∑ j, ‖a j k‖ ^ 2))
        (∑ j, (prescribedScalarSquaredL2 (f j).1 + prescribedScalarSquaredL2 (f j).2))

end ForsytheCG
