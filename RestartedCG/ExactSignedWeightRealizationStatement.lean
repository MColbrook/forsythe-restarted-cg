module

public import ProofProject.SquaredWeightCounterexampleRealization

@[expose] public section


open ProofProject Filter
open scoped Topology

namespace ForsytheCG

/-- Realization of a specified strictly positive polynomial weight
trajectory, with the original signs, initial residual and diagonal data. -/
def ExactSignedWeightRealization : Prop :=
  ∀ (n s : ℕ) (lam : Fin n → ℝ) (W : ℕ → Fin n → ℝ) (p : ℕ → Polynomial ℝ),
    let A := Matrix.diagonal lam
    let b := fun i ↦ Real.sqrt (W 0 i)
    let r := polynomialResidualOrbit lam (W 0) p
    Function.Injective lam → (∀ i, 0 < lam i) →
    (∀ k i, 0 < W k i) → (∀ k, ∑ i, W k i = 1) →
    (∀ k, (p k).eval 0 = 1) → (∀ k, (p k).natDegree ≤ s) →
    (∀ k, 0 < ∑ i, W k i * (p k).eval (lam i)^2) →
    (∀ k i, W (k+1) i = W k i*(p k).eval (lam i)^2/(∑ j, W k j*(p k).eval (lam j)^2)) →
    (∀ k (j : Fin s), ∑ i, W k i*(p k).eval (lam i)*lam i^(j : ℕ) = 0) →
    (¬ ∃ limit, Tendsto (fun k ↦ W (2*k)) atTop (𝓝 limit)) →
    ∃ x : ℕ → RealVector n,
      A.PosDef ∧ x 0 = 0 ∧ euclideanNorm b = 1 ∧
      IsRestartedCGTrajectory s A b 0 x ∧ NeverTerminates A b x ∧
      (∀ k, residual A b (x k) = r k) ∧ (∀ k i, residual A b (x k) i ≠ 0) ∧
      (∀ k, spectralWeight (normalizedResidual A b (x k)) = W k) ∧
      ¬ ∃ y : RealVector n, ConvergesInEuclideanNorm (fun k ↦ normalizedResidual A b (x (2*k))) y

end ForsytheCG
