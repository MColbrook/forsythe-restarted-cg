module

public import RestartedCG.ChebyshevStatements
public import ProofProject.Definitions

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter Set
open scoped BigOperators Topology

/-- The explicit lift of the conditional eight-node residual orbit. -/
def chebyshevCGStatement : Prop :=
  ∀ (d : ℕ) (_hd : 0 < d)
    (lam : Fin 8 → ℝ) (_hlamInjective : Function.Injective lam)
    (_hinterval : ∀ i, lam i ∈ Ioo (1 : ℝ) 10)
    (r : ℕ → RealVector 8) (p : ℕ → ℝ[X])
    (_hp0 : ∀ k, (p k).eval 0 = 1) (_hpdeg : ∀ k, (p k).natDegree = 4)
    (_hactive : ∀ k i, r k i ≠ 0)
    (_hstep : ∀ k i, r (k + 1) i = (p k).eval (lam i) * r k i)
    (_hmom : ∀ k (q : ℝ[X]), q.natDegree < 4 →
        ∑ i, r k i ^ 2 * (p k).eval (lam i) * q.eval (lam i) = 0)
    (_hnonconvergent : ¬ ∃ w : RealVector 8,
      Tendsto (fun k ↦ fun i ↦ r (2 * k) i ^ 2 / ∑ j : Fin 8, r (2 * k) j ^ 2) atTop (𝓝 w)),
    ∃ x : Fin 8 → Fin d → ℝ, ∃ e : Fin 8 × Fin d ≃ Fin (8 * d),
      (∀ i a, x i a ∈ Ioo (0 : ℝ) 2) ∧
      (∀ i a, (chebyshevMap d).eval (x i a) = lam i) ∧
      Function.Injective (fun ia : Fin 8 × Fin d ↦ x ia.1 ia.2) ∧
      let nodes : Fin (8 * d) → ℝ := fun j ↦ x (e.symm j).1 (e.symm j).2
      ∃ (b : RealVector (8 * d)) (iterates : ℕ → RealVector (8 * d)),
        (Matrix.diagonal nodes).PosDef ∧
        IsRestartedCGTrajectory (4 * d) (Matrix.diagonal nodes) b (iterates 0) iterates ∧
        (∀ k i a, residual (Matrix.diagonal nodes) b (iterates k) (e (i, a)) =
          r k i / Real.sqrt d) ∧
        (∀ k j, residual (Matrix.diagonal nodes) b (iterates k) j ≠ 0) ∧
        NeverTerminates (Matrix.diagonal nodes) b iterates ∧
        ¬ ∃ y : RealVector (8 * d),
          ConvergesInEuclideanNorm
            (fun k ↦ normalizedResidual (Matrix.diagonal nodes) b (iterates (2 * k))) y

end RestartedCG
