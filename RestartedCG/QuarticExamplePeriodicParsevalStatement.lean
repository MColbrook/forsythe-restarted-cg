module

public import Mathlib.Analysis.Fourier.AddCircle

@[expose] public section


open MeasureTheory
open scoped ENNReal

namespace ForsytheCG

abbrev PrescribedPeriodCircle := AddCircle (2 * Real.pi)

instance prescribedPeriodPositive : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The Fourier basis uses the Haar probability measure on the circle. The
class of square-integrable functions is unchanged by scaling its measure to
the interval length, and the displayed integral uses the latter measure. -/
noncomputable abbrev PrescribedScalarL2 := Lp ℂ 2
  (@AddCircle.haarAddCircle (2 * Real.pi) prescribedPeriodPositive)

noncomputable def prescribedScalarSquaredL2 (f : PrescribedScalarL2) : ℝ :=
  ∫ t : PrescribedPeriodCircle, ‖f t‖ ^ 2

/-- The exact `2π` multiplier in the supplementary Parseval identity. -/
def PrescribedPeriodicParseval : Prop :=
  ∀ f : PrescribedScalarL2,
    HasSum (fun k : ℤ ↦ (2 * Real.pi) * ‖fourierCoeff f k‖ ^ 2)
      (prescribedScalarSquaredL2 f)

/-- Square-summable coefficients are realized by a unique scalar periodic
`L²` function. -/
def PrescribedPeriodicFourierSurjectivity : Prop :=
  ∀ a : ℤ → ℂ, Summable (fun k ↦ ‖a k‖ ^ 2) →
    ∃! f : PrescribedScalarL2, ∀ k : ℤ, fourierCoeff f k = a k

/-- A sequence with the `H¹` Fourier weight is realized by a unique pair
of periodic `L²` functions, the function and its Fourier derivative.
Parseval's formula gives the unnormalized squared `H¹` norm. -/
def PrescribedPeriodicSobolevRealization : Prop :=
  ∀ a : ℤ → ℂ, Summable (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) * ‖a k‖ ^ 2) →
    ∃! f : PrescribedScalarL2 × PrescribedScalarL2,
      (∀ k : ℤ, fourierCoeff f.1 k = a k) ∧
      (∀ k : ℤ, fourierCoeff f.2 k = (k : ℂ) * Complex.I * a k) ∧
      HasSum (fun k : ℤ ↦ (2 * Real.pi) * ((1 + (k : ℝ) ^ 2) * ‖a k‖ ^ 2))
        (prescribedScalarSquaredL2 f.1 + prescribedScalarSquaredL2 f.2)

/-- A periodic `L²` function is real almost everywhere precisely when its
Fourier coefficients at opposite modes are complex conjugates. -/
def PrescribedPeriodicFourierReality : Prop :=
  ∀ f : PrescribedScalarL2,
    (∀ᵐ t ∂(@AddCircle.haarAddCircle (2 * Real.pi) prescribedPeriodPositive), star (f t) = f t) ↔
      ∀ k : ℤ, fourierCoeff f (-k) = star (fourierCoeff f k)

end ForsytheCG
