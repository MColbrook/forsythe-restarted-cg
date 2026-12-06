module

public import RestartedCG.QuarticExampleSobolevBoundStatement

@[expose] public section


namespace ForsytheCG

/-- Any uniformly convergent vector Fourier series has exactly its
displayed coefficients. -/
def PrescribedFourierSeriesCoefficients : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (a : ℤ → E) (F : C(PrescribedPeriodCircle, E)),
    HasSum (fun k : ℤ ↦ ⟨fun θ ↦ fourier k θ • a k,
      (map_continuous (fourier k)).smul continuous_const⟩) F →
    ∀ k : ℤ, fourierCoeff F k = a k

/-- The continuous representative of a weighted periodic Sobolev
profile has exactly the supplied Fourier coefficients. -/
def PrescribedUniformSobolevCoefficients : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E],
    ∀ a : ℤ → E, Summable (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) * ‖a k‖ ^ 2) →
    ∃ F : C(PrescribedPeriodCircle, E),
      (∀ k : ℤ, fourierCoeff F k = a k) ∧
      ‖F‖ ≤ Real.sqrt ((2 * Real.pi) * ∑' k : ℤ, (1 + (k : ℝ) ^ 2) * ‖a k‖ ^ 2)

end ForsytheCG
