module

public import RestartedCG.QuarticExampleLiteralScalingStatement

@[expose] public section


open scoped ContDiff

namespace ForsytheCG

open ProofProject

abbrev PrescribedWeightTimePoint := ℝ × (ℝ × (Fin 7 → ℝ))

noncomputable def prescribedTimeMagnitude : ℝ := supplementDyadic 500002

/-- The input scaling (S.4.5) with the normalized time coordinate τ = 2^500002 t. -/
noncomputable def prescribedNormalizedTimeArgument (x : PrescribedWeightTimePoint) :
    ℝ × (Fin 7 → ℝ) :=
  (x.2.1, prescribedWeightScale (x.1 / prescribedTimeMagnitude) x.2.2)

/-- Joint derivative estimates of the unscaled return along the time substitution. Normalizing the
time variable allows the same bound for the time derivatives and a further parameter or state
derivative. -/
def PrescribedNormalizedTimeReturnJet : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ (t : ℝ) (z : Fin 7 → ℝ),
    |z 0 - α q| ≤ supplementDyadic (-24) →
    ‖z‖ ≤ prescribedTimeMagnitude → |t| ≤ supplementDyadic (-2000000) →
    let x : PrescribedWeightTimePoint := (prescribedTimeMagnitude * t, q, z)
    let F := prescribedConjugatedReturn d ∘ prescribedNormalizedTimeArgument
    ContDiffAt ℝ 5 F x ∧
    ∀ k ≤ 5, ‖iteratedFDeriv ℝ k F x‖ <
      supplementDyadic 900100

end ForsytheCG