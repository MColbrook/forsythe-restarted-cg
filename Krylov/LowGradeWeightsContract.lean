module

public import Krylov.PositiveComplexContract

@[expose] public section
namespace ForsytheKrylov.LowGradeWeights
open ClassificationTarget PositiveComplexContract Filter
open scoped Topology ComplexOrder

/-- Start at any restart. For an active spectrum of size at most s+3, every
continuous observation of the normalized residual has limits on both parities.
Squared lengths of spectral projections give the individual spectral weights. -/
def ParityObservations : Prop :=
  ∀ (n s m : ℕ) (A : CMat n) (b : CVec n) (x : ℕ → CVec n),
    1 ≤ s → A.PosDef → cgRun s A b x → gradeLE A (residual A b (x m)) (s+3) →
    (∃ k, residual A b (x (m+k)) = 0) ∨
    ∀ j : Fin 2, ∃ y : CVec n, ∀ f : CVec n → ℝ, Continuous f →
      Tendsto (fun k : ℕ ↦ f (direction (residual A b (x (m+(2*k+j.val)))))) atTop (𝓝 (f y))

end ForsytheKrylov.LowGradeWeights
