module

public import RestartedCG.QuarticExampleAugmentedFourierStatement
public import RestartedCG.QuarticExampleFourierNormAssemblyStatement

@[expose] public section


namespace ForsytheCG

/-- The full inverse of the normalized real Fourier system on the
square-summable range, with the exact S.6 norm estimate. -/
def PrescribedBoundedAugmentedFourierInverse : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : PrescribedAugmentedFourierData E) (y : ℤ → E),
    let P₀ := supplementDyadic 18100000
    (∀ k, y (-k) = c.conjugate (y k)) → Summable (fun k ↦ ‖y k‖ ^ 2) →
    ∃! result : (ℤ → E) × ℝ × ℝ,
      (∀ k, result.1 (-k) = c.conjugate (result.1 k)) ∧
      c.a (result.1 1) = 0 ∧
      (∀ k, augmentedFourierApply c result.1 result.2.1 result.2.2 k = y k) ∧
      Summable (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) * ‖result.1 k‖ ^ 2) ∧
      augmentedPeriodicNorm result.1 result.2.1 result.2.2 ≤
        (100 * (1 + ‖c.v‖) * P₀ ^ 2 * (1 + ‖c.Jprime‖)) *
          Real.sqrt ((2 * Real.pi) * ∑' k, ‖y k‖ ^ 2)

end ForsytheCG
