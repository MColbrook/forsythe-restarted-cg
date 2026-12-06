module

public import ProofProject.SixNodeSignedEndpointReconstructedReturn

@[expose] public section


/-!
# Cross-amplitude symmetry of the signed endpoint root increments

The reconstructed weight depends on each signed endpoint amplitude only
through its square.  Besides the same-endpoint symmetries used for the outer
Hadamard factors, each labelled root increment is therefore also even in the
opposite signed amplitude.
-/

namespace ProofProject

noncomputable section

/-- The lower labelled root increment is globally even in the upper signed
amplitude. -/
theorem sixNodeSignedEndpointLowerRootIncrement_neg_upper
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (v : sixNodeSignedEndpointRetainedTangent gamma beta) (x y : ℝ) :
    sixNodeSignedEndpointLowerRootIncrement lam base gamma beta pivot
        (v, (x, -y)) =
      sixNodeSignedEndpointLowerRootIncrement lam base gamma beta pivot
        (v, (x, y)) := by
  simp only [sixNodeSignedEndpointLowerRootIncrement,
    sixNodeSignedEndpointReturnedLowerRoot,
    sixNodeSignedEndpointCurrentLowerRoot,
    sixNodeSignedEndpointReturnedQuadraticCoefficients,
    sixNodeSignedEndpointCurrentQuadraticCoefficients]
  rw [sixNodeSignedEndpointWeight_neg_upper]

/-- The upper labelled root increment is globally even in the lower signed
amplitude. -/
theorem sixNodeSignedEndpointUpperRootIncrement_neg_lower
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (v : sixNodeSignedEndpointRetainedTangent gamma beta) (x y : ℝ) :
    sixNodeSignedEndpointUpperRootIncrement lam base gamma beta pivot
        (v, (-x, y)) =
      sixNodeSignedEndpointUpperRootIncrement lam base gamma beta pivot
        (v, (x, y)) := by
  simp only [sixNodeSignedEndpointUpperRootIncrement,
    sixNodeSignedEndpointReturnedUpperRoot,
    sixNodeSignedEndpointCurrentUpperRoot,
    sixNodeSignedEndpointReturnedQuadraticCoefficients,
    sixNodeSignedEndpointCurrentQuadraticCoefficients]
  rw [sixNodeSignedEndpointWeight_neg_lower]

end

end ProofProject
