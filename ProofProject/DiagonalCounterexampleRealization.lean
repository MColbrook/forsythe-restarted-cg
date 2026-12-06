module

public import ProofProject.PolynomialOrbitRealization
public import ProofProject.Basic

@[expose] public section


/-!
# Realising a diagonal Forsythe counterexample

The analytic construction for the quartic example ends with a signed residual orbit on a
positive finite spectrum. This module treats the final, purely algebraic
bridge: polynomial recurrence and Galerkin moments give exact restarted CG,
and nonconvergence of the normalised residual orbit gives the specified diagonal
counterexample predicate.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

/-- A nonterminating polynomial residual orbit on `s + 4` positive diagonal
nodes is already a diagonal Forsythe counterexample, provided its normalised
even subsequence does not converge. -/
theorem hasDiagonalForsytheCounterexample_of_polynomial_residual_orbit
    {s : ℕ} (lam : Fin (s + 4) → ℝ)
    (hlam : ∀ i, 0 < lam i)
    (b : RealVector (s + 4))
    (r : ℕ → RealVector (s + 4))
    (p : ℕ → Polynomial ℝ)
    (hp0 : ∀ k, (p k).eval 0 = 1)
    (hdeg : ∀ k, (p k).natDegree ≤ s)
    (hstep : ∀ k i, r (k + 1) i = (p k).eval (lam i) * r k i)
    (hmom : ∀ k (j : Fin s),
      ∑ i : Fin (s + 4), r (k + 1) i * r k i * lam i ^ (j : ℕ) = 0)
    (hactive : ∀ k, ∃ i, r k i ≠ 0)
    (hnonconvergent :
      ¬ ∃ y : RealVector (s + 4),
        ConvergesInEuclideanNorm
          (fun k ↦ (euclideanNorm (r (2 * k)))⁻¹ • r (2 * k)) y) :
    HasDiagonalForsytheCounterexample s := by
  obtain ⟨x, hres, htrajectory, hnever⟩ :=
    exists_neverTerminating_restartedCGTrajectory_diagonal_of_polynomial_sequence
      hlam b r p hp0 hdeg hstep hmom hactive
  refine ⟨Matrix.diagonal lam, b, x 0, x, Matrix.isDiag_diagonal lam,
    posDef_diagonal_of_pos hlam, htrajectory, hnever, ?_⟩
  intro hconvergent
  apply hnonconvergent
  rcases hconvergent with ⟨y, hy⟩
  refine ⟨y, ?_⟩
  simpa only [normalizedResidual, hres] using hy

end

end ProofProject
