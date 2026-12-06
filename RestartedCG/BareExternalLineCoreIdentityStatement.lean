module

public import RestartedCG.BareFullFactorReturnAnalyticStatement
public import RestartedCG.GenericActualReturnedMonicJetsStatement

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject

/-- The normalized core after one external insertion agrees exactly with the core of the
normalization-free product-shape curve. The unused external coordinate stays zero. -/
def BareExternalLineCoreIdentity : Prop :=
  ∀ (s : ℕ) (ξ w : Fin (s+2) → ℝ) (η : Fin 2 → ℝ) (g : Fin 2) (t : ℝ),
    let nodes := Sum.elim ξ η
    let W₀ := bareFullWeights s w 0
    let j := (Sum.inr g : BareFullNodes s)
    let e (h : Fin 2) := if h = g then t else 0
    let W := bareFullWeights s w e
    let W₁ := generalMonicSquaredWeightMap s nodes W
    let W₂ := generalMonicSquaredWeightMap s nodes W₁
    let raw := twoRestartUnnormalizedNextWeight s nodes W
    canonicalMonicEnergy s nodes W ≠ 0 →
    canonicalMonicEnergy s nodes W₁ ≠ 0 →
    (finiteMomentGram s nodes raw).det ≠ 0 →
    (finiteMomentGram s nodes W₁).det ≠ 0 →
    bareFullWeights s (bareNormalizedCore s W₂) 0 =
      genericNormalizedReturnedCore s nodes W₀ j t

end RestartedCG
