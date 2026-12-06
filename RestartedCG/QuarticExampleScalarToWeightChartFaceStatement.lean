module

public import RestartedCG.QuarticExampleScalarToWeightChartWeightsStatement

@[expose] public section


open Filter
open scoped Topology

namespace ForsytheCG

open ProofProject

/-- The actual scalar-to-affine chart returns the prescribed fixed sheet
at scale zero on a full neighborhood of the scalar critical state. -/
def PrescribedScalarToWeightChartFace : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    ∀ hd : IsRestartFourAlgebraicHopfCertificate d,
    ∀ᶠ x in 𝓝 (d.qStar,restartFourLeadingEquilibrium d d.qStar),
      prescribedUnscaledAffineWeightChart hd (x,0) = prescribedRawSheet (x.2 0)

end ForsytheCG
