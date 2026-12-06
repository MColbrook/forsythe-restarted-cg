module

public import RestartedCG.QuarticExampleAugmentedFourierBoundedStatement
public import RestartedCG.QuarticExampleFourierOperatorBoundStatement

@[expose] public section


namespace ForsytheCG

/-- The inverse in (S.6.4) on the Fourier representation of the normalized
real periodic spaces, under the two quantitative input bounds of (S.5.2)
and (S.6.10). One strict operator bound works for every right-hand side. -/
def PrescribedPeriodicInverseBound : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : PrescribedAugmentedFourierData E),
    ‖c.v‖ ≤ supplementDyadic 30000 →
    ‖c.Jprime‖ ≤ supplementDyadic 3000010 * (1 + supplementDyadic 21200000) →
    ∃ B : ℝ, B < supplementDyadic 70000000 ∧
      ∀ y : ℤ → E, (∀ k, y (-k) = c.conjugate (y k)) → Summable (fun k ↦ ‖y k‖ ^ 2) →
      ∃! result : (ℤ → E) × ℝ × ℝ,
        (∀ k, result.1 (-k) = c.conjugate (result.1 k)) ∧
        c.a (result.1 1) = 0 ∧
        (∀ k, augmentedFourierApply c result.1 result.2.1 result.2.2 k = y k) ∧
        Summable (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) * ‖result.1 k‖ ^ 2) ∧
        augmentedPeriodicNorm result.1 result.2.1 result.2.2 ≤
          B * Real.sqrt ((2 * Real.pi) * ∑' k, ‖y k‖ ^ 2)

end ForsytheCG
