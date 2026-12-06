module

public import RestartedCG.QuarticExamplePositivityStatement
public import RestartedCG.QuarticExampleDataStatement

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open ProofProject

/-- Exact maximum and ℓ¹ displacements from the fixed P phase in the raw
coordinate domain (S.4.3), including signed deviations of the exterior masses. -/
def PrescribedRawChartDisplacement : Prop :=
  ∀ (d : RestartFourAlgebraicData) (q a : ℝ) (ζ : Fin 4 → ℝ) (E : Fin 2 → ℝ),
    let δ := supplementDyadic (-1000000)
    let w := prescribedRawWeights d q a ζ E
    let w₀ := prescribedRawWeights d q a 0 0
    ‖ζ‖ + |E 0| + |E 1| ≤ δ →
    ‖w - w₀‖ ≤ 4 * δ ∧ (∑ i : Fin 8, |w i - w₀ i|) ≤ 8 * δ

def rawCoreIndex (i : Fin 6) : Fin 8 := Fin.castLE (by decide) i

/-- Uniform unit separation within the actual six core nodes in (S.9.1). -/
def PrescribedCoreSpectralGaps : Prop :=
  ∀ spectrum : Fin 8 → ℝ, (∀ i, spectrum i - 5 ∈ prescribedSelectedBox i) →
    ∀ i j : Fin 6, i ≠ j → 1 < |spectrum (rawCoreIndex i) - spectrum (rawCoreIndex j)|

end ForsytheCG