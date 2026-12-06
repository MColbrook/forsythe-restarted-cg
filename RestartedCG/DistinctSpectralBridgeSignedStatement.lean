module

public import RestartedCG.DistinctSpectralBridgeStatement

@[expose] public section


open scoped BigOperators
open ProofProject

namespace RestartedCG

noncomputable section

/-- The monic recurrence preserves the exact sign of the normalised
SPD residual coordinates. -/
def SPDSignedMonicBlock : Prop :=
  ∀ {n s : ℕ} (A : RealMatrix n) (hA : A.PosDef) (b x y : RealVector n),
    residual A b x ≠ 0 → residual A b y ≠ 0 →
    IsUniqueMinimizerOn (errorANorm A b)
      (affineKrylovSpace s A (residual A b x) x) y →
    let J := ↥(distinctEigenvalueNodes hA.isHermitian)
    let w := distinctResidualWeight hA.isHermitian b x
    let w' := distinctResidualWeight hA.isHermitian b y
    ∃ a : Fin s → ℝ,
    let H := ∑ μ : J, w μ * generalMonicEval s a (μ : ℝ) ^ 2
    0 < H ∧
      (∀ μ, w' μ = w μ * generalMonicEval s a (μ : ℝ) ^ 2 / H) ∧
      (∀ j : Fin s, (∑ μ, w μ * generalMonicEval s a (μ : ℝ) * (μ : ℝ) ^ (j : ℕ)) = 0) ∧
      (∀ i : Fin n,
        spectralCoords hA.isHermitian (normalizedResidual A b y) i =
          (((-1 : ℝ) ^ s * generalMonicEval s a (hA.isHermitian.eigenvalues i)) / √H) *
            spectralCoords hA.isHermitian (normalizedResidual A b x) i)


end

end RestartedCG
