module

public import Mathlib.Analysis.Normed.Algebra.GelfandFormula

@[expose] public section


namespace RestartedCG

/-- Uniform geometric control of all powers from strict spectral separation.
This applies to the two normalized restrictions in the Green operator. -/
def shadowingSpectralStatement : Prop :=
  ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
    ∀ (a : A) (r : ℝ), 0 < r → spectralRadius ℂ a < ENNReal.ofReal r →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, ‖a ^ n‖ ≤ C * r ^ n

end RestartedCG
