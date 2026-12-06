module

public import RestartedCG.QuarticExampleFixedCoreDataStatement

@[expose] public section


namespace ForsytheCG

open ProofProject

def prescribedCoreNormalChartIndex (i : Fin 4) : Fin 7 := ![1, 2, 3, 4] i

noncomputable def prescribedCoreDirection (V : Fin 4 → ℝ) : ℝ × (Fin 7 → ℝ) :=
  (0, ![0, V 0, V 1, V 2, V 3, 0, 0])

/-- The actual first normal block of (S.4.24) is the identity, at each
point of the prescribed fixed sheet. -/
def PrescribedLiteralCoreFirstJet : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ a : ℝ, |a - α q| ≤ supplementDyadic (-24) →
    ∀ (V : Fin 4 → ℝ) (i : Fin 4),
    ((fderiv ℝ (prescribedConjugatedReturn d) (q, prescribedRawSheet a))
        (prescribedCoreDirection V)).2 (prescribedCoreNormalChartIndex i) = V i

end ForsytheCG