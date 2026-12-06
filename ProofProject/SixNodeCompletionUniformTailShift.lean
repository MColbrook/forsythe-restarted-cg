module

public import ProofProject.SixNodeCompletionCurrentReturnRootNormalForm
public import ProofProject.SixNodeCompletionFactorSequenceShift

@[expose] public section


/-!
# Tail shifts for uniform six-node root normal forms

The underlying current/return normal form already restricts to every tail.
This file retains the quantitative sign and cross-coefficient bounds under
the same restriction, so independently extracted recurrence, compactness,
and geometric-error tails can be moved to one common index.
-/

namespace ProofProject

noncomputable section

namespace SixNodePseudoOrbitFactorSequenceData

/-- A quantitative current/return root normal form restricts to every tail. -/
def UniformCurrentReturnRootNormalForm.shift
    {lam : Fin 6 → ℝ} {hord : SixNodeStrictOrder lam}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn}
    (uniform : UniformCurrentReturnRootNormalForm hord data) (N : ℕ) :
    UniformCurrentReturnRootNormalForm hord (data.shift N) where
  normalForm := uniform.normalForm.shift N
  lowerRate := uniform.lowerRate
  upperRate := uniform.upperRate
  crossBound := uniform.crossBound
  lowerRate_pos := uniform.lowerRate_pos
  upperRate_pos := uniform.upperRate_pos
  crossBound_nonneg := uniform.crossBound_nonneg
  coefficientRho_le n := uniform.coefficientRho_le (N + n)
  coefficientSigma_ge n := uniform.coefficientSigma_ge (N + n)
  crossCoeffRho_bound n := uniform.crossCoeffRho_bound (N + n)
  crossCoeffSigma_bound n := uniform.crossCoeffSigma_bound (N + n)

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
