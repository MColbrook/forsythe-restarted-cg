module

public import RestartedCG.QuarticExampleExactWeightedExpansionStatement

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- The exact scaled return with its zero-scale identity value. -/
noncomputable def prescribedWeightReturnExtended (d : RestartFourAlgebraicData) (q : ℝ)
    (pt : ℝ × (Fin 7 → ℝ)) : Fin 7 → ℝ :=
  if pt.1 = 0 then pt.2 else prescribedWeightRescaledReturn d pt.1 q pt.2

/-- The joint first jet at zero scale on the interior of the weighted state box. The bounded
signed Taylor remainder supplies the joint differentiability needed for the chart comparison. -/
def PrescribedExactWeightTimeDerivative : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ z : Fin 7 → ℝ,
    |z 0 - α q| < supplementDyadic (-24) → ‖z‖ < prescribedTimeMagnitude →
    HasFDerivAt (prescribedWeightReturnExtended d q)
      ((ContinuousLinearMap.fst ℝ ℝ (Fin 7 → ℝ)).smulRight (prescribedLeadingWeightField d (q,z)) +
        ContinuousLinearMap.snd ℝ ℝ (Fin 7 → ℝ)) (0,z)

end ForsytheCG
