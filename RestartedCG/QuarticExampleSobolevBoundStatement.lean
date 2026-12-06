module

public import RestartedCG.QuarticExamplePeriodicParsevalStatement

@[expose] public section


namespace ForsytheCG

/-- The series of a weighted `H¹` profile converges uniformly to a
continuous periodic function with the stated `L∞` bound. -/
def PrescribedSobolevUniformSeries : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E],
    ∀ a : ℤ → E, Summable (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) * ‖a k‖ ^ 2) →
    ∃ F : C(PrescribedPeriodCircle, E),
      HasSum (fun k : ℤ ↦ ⟨fun t ↦ fourier k t • a k,
        (map_continuous (fourier k)).smul continuous_const⟩) F ∧
      ‖F‖ ≤ Real.sqrt ((2 * Real.pi) * ∑' k : ℤ, (1 + (k : ℝ) ^ 2) * ‖a k‖ ^ 2)

end ForsytheCG
