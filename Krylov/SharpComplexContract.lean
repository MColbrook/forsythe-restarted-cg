module
public import Krylov.PositiveComplexContract

@[expose] public section
namespace ForsytheKrylov.SharpComplexContract
open ClassificationTarget PositiveComplexContract Filter
open scoped ComplexOrder Topology

/-- Classification of restarted CG for arbitrary complex initial data on a Hermitian
positive definite matrix, with real diagonal counterexamples of order exactly s+4. -/
def RestartedCGClassification : Prop :=
  (∀ (n s : ℕ) (A : CMat n) (b : CVec n) (x : ℕ → CVec n),
    s = 2 ∨ s = 3 → A.PosDef → cgRun s A b x →
    (∃ k, residual A b (x k) = 0) ∨
    ((∀ k, residual A b (x k) ≠ 0) ∧
      ∃ ye yo : CVec n, length ye = 1 ∧ length yo = 1 ∧
        Tendsto (fun k : ℕ => direction (residual A b (x (2*k)))) atTop (𝓝 ye) ∧
        Tendsto (fun k : ℕ => direction (residual A b (x (2*k+1)))) atTop (𝓝 yo))) ∧
  (∀ s : ℕ, 4 ≤ s → DiagonalWitness s (s+4) false)
end ForsytheKrylov.SharpComplexContract
