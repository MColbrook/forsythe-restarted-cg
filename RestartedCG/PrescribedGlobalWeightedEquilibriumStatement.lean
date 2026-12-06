module

public import RestartedCG.PrescribedAnalyticCenterJacobianStatement
public import RestartedCG.QuarticExampleWeightedCenter

@[expose] public section


open Filter Set
open scoped Topology

namespace ForsytheCG

open ProofProject

/-- The local identity for the prescribed equilibrium holds throughout
the interior of the certified parameter interval. -/
def PrescribedGlobalWeightedEquilibrium : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ)
    (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    IsRestartFourAlgebraicHopfCertificate d →
    let z := prescribedWeightedCenter d
    AnalyticOnNhd ℝ z (interior restartFourQInterval) →
    (∀ᶠ q in 𝓝 d.qStar, prescribedLeadingWeightField d (q,z q) = 0) →
    ∀ q ∈ interior restartFourQInterval, prescribedLeadingWeightField d (q,z q) = 0

end ForsytheCG
