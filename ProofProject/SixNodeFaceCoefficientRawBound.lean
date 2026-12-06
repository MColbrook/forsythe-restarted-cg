module

public import ProofProject.SixNodeCompletionFaceCoefficientAndQuotientParallelBoundary

@[expose] public section


/-!
# A common upper/lower interface for local raw bounds

The bounds refer to the exact returned gap, not to a subsequent perturbed
state. This interface is used only to patch the local geometric estimates.
-/

namespace ProofProject

noncomputable section

namespace SixNodePseudoOrbitFactorSequenceData

def faceCoefficientRawBoundAt
    {lam w rho sigma rhoReturn sigmaReturn}
    (data : SixNodePseudoOrbitFactorSequenceData lam w rho sigma rhoReturn sigmaReturn)
    (upper : Bool) (c M F K : ℝ) (n : ℕ) : Prop :=
  let d := if upper then sixNodeUpperExceptionalPivotDissipation lam rho n
    else sixNodeLowerExceptionalPivotDissipation lam sigma n
  let a := if upper then data.upperExceptionalPhysicalA n else data.lowerExceptionalPhysicalA n
  let q := if upper then data.upperExceptionalPhysicalQ n else data.lowerExceptionalPhysicalQ n
  let v := w n (if upper then 4 else 1)
  let returned := if upper then data.upperReturnedNormal n else data.lowerReturnedNormal n
  let raw := -returned / (sigmaReturn n - rhoReturn n) - q
  (raw ≤ -c * (d * a ^ 2) + M * (v * d * |a * q|) + F * (v * q ^ 2)) ∧
    |raw| ≤ K * (d * a ^ 2 + v * q ^ 2)

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
