module

public import ProofProject.Definitions

@[expose] public section


namespace RestartedCG

/-- A nonconvergent even subsequence for a positive diagonal system of order s+4 at every restart
length s≥4. -/
def diagonalCounterexamplesByShadowingStatement : Prop :=
  ∀ s : ℕ, 4 ≤ s → ProofProject.HasDiagonalForsytheCounterexample s

end RestartedCG
