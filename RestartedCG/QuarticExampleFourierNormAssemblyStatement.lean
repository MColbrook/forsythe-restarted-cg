module

public import RestartedCG.QuarticExampleFourierStatement
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section


namespace ForsytheCG

/-- The max norm of the normalized `H¹ × ℝ²` unknown, with the explicit
`2π` Parseval factor. -/
noncomputable def augmentedPeriodicNorm {E : Type} [NormedAddCommGroup E]
    (h : ℤ → E) (μ ν : ℝ) : ℝ :=
  max (Real.sqrt ((2 * Real.pi) * ∑' k : ℤ, (1 + (k : ℝ) ^ 2) * ‖h k‖ ^ 2))
    (max |μ| |ν|)

/-- Combine the nonresonant resolvent estimate and the resonant coefficient
and parameter bounds into the full Parseval estimate in S.6. -/
def PrescribedFourierNormAssembly : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E]
    (h y : ℤ → E) (μ ν P A D : ℝ), 1 ≤ P → 1 ≤ A → 0 ≤ D →
    Summable (fun k ↦ ‖y k‖ ^ 2) →
    (∀ k, fourierNonresonant k →
      ‖h k‖ ≤ (7 * P / (1 + |(k : ℝ)|)) * ‖y k‖) →
    ‖h 1‖ ≤ (1 + A) * (6 * P) * (1 + P * D) * ‖y 1‖ →
    ‖h (-1)‖ = ‖h 1‖ → ‖y (-1)‖ = ‖y 1‖ →
    |μ| ≤ P * ‖y 1‖ / A → |ν| ≤ (1 + P * D) * (P * ‖y 1‖ / A) →
    Summable (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) * ‖h k‖ ^ 2) ∧
    augmentedPeriodicNorm h μ ν ≤
      (100 * (1 + A) * P ^ 2 * (1 + D)) * (Real.sqrt ((2 * Real.pi) * ∑' k, ‖y k‖ ^ 2))

end ForsytheCG
