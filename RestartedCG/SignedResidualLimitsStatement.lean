module

public import ProofProject.Basic

@[expose] public section


namespace RestartedCG

open ProofProject

/-- A nonconvergent sequence of unit signed residuals has two distinct
subsequential limits in the same Euclidean norm. -/
def SignedResidualLimits : Prop :=
  ∀ (n : ℕ) (u : ℕ → RealVector n),
    (∀ k, euclideanNorm (u k) = 1) →
    (¬ ∃ y, ConvergesInEuclideanNorm u y) →
    ∃ y z : RealVector n, y ≠ z ∧ ∃ a b : ℕ → ℕ, StrictMono a ∧ StrictMono b ∧
      ConvergesInEuclideanNorm (u ∘ a) y ∧ ConvergesInEuclideanNorm (u ∘ b) z

end RestartedCG
