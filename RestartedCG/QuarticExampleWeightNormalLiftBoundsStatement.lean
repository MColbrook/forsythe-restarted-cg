module

public import RestartedCG.QuarticExampleWeightNormalLiftStatement
public import RestartedCG.QuarticExampleLiftCoefficientBoundsStatement
public import RestartedCG.QuarticExampleCoreLiftBoxesStatement

@[expose] public section


namespace ForsytheCG

open ProofProject Polynomial

/-- Component bounds for the exact normal weight lift and its a-derivative
at the critical root. The polynomial family is specified by its four
exact fixed-root values, independently of the proof of its existence. -/
def PrescribedWeightNormalLiftBounds : Prop :=
  ∀ (α : ℝ → ℝ) (c₀ : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c₀ v qStar omega
    IsRestartFourAlgebraicHopfCertificate d → ∀ q ∈ restartFourQInterval,
    ∀ (p : ℝ → ℝ[X]) (u h₀ h₁ c B : ℝ), 0 ≤ B → |u| ≤ B → |h₀| ≤ B → |h₁| ≤ B → |c| ≤ B →
    (∀ b, (p b).natDegree ≤ 3) →
    (∀ b i, (p b).eval (restartFourPRoot i) = prescribedLiftNodalValue d q b u h₀ h₁ c i) →
    ∀ i : Fin 4,
      |prescribedWeightNormalLift d q (d.alpha q) (p (d.alpha q)) c i| ≤ (2 : ℝ) ^ 54 * B ∧
      ∃ k : ℝ, HasDerivAt (fun b ↦ prescribedWeightNormalLift d q b (p b) c i) k (d.alpha q) ∧
        |k| ≤ (2 : ℝ) ^ 70 * B

end ForsytheCG
