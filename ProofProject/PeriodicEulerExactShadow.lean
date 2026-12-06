module

public import ProofProject.PeriodicEulerShadowForcing
public import ProofProject.CriticalJacobianForcingAlgebra
public import ProofProject.CriticalJacobianSmallness

@[expose] public section


/-!
# Dimension-independent exact harmonic Euler shadow

This module joins the abstract three-halves Green contraction to the exact
index-sensitive forcing identity.  All spectral work is isolated in a
`DiscreteDichotomyEvolution` and its row bounds; all problem-specific Taylor
work is isolated in the displayed local estimates.  The conclusion is an
orbit of the original nonautonomous exact maps, not merely a solution of the
expanded error recurrence.
-/

namespace ProofProject

noncomputable section

open Filter

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A three-halves dichotomy plus the local Taylor estimates produces an
exact orbit shadowing the sampled periodic reference curve.  The theorem is
dimension-independent and keeps the physical map index `N+n+1` explicit. -/
theorem exists_periodicEulerExactShadow_of_bounds
    (D : DiscreteDichotomyEvolution E)
    (N : ℕ) (hN : 1 ≤ N)
    (J : E →L[ℝ] E)
    (hstep : ∀ n, D.step n = shiftedEulerOperatorStep J N n)
    (rows : ThreeHalvesDichotomyRowBounds D N)
    (G : E → E)
    (exactMap remainder : ℕ → E → E)
    (hexact : ∀ m : ℕ, 1 ≤ m → ∀ z : E,
      exactMap m z = z + (m : ℝ)⁻¹ • G z +
        ((m : ℝ) ^ 2)⁻¹ • remainder m z)
    (gamma : ℝ → E) (phase : ℝ)
    (epsilon quadraticConstant remainderBound remainderLipschitz
      radius : ℝ)
    (hepsilon : 0 ≤ epsilon)
    (hquadraticConstant : 0 ≤ quadraticConstant)
    (hremainderBound : 0 ≤ remainderBound)
    (hremainderLipschitz : 0 ≤ remainderLipschitz)
    (hradius : 0 ≤ radius)
    (hlinear : ∀ n,
      ‖periodicEulerShadowLinearPerturbation G J gamma phase N n‖ ≤ epsilon)
    (hquadraticBound : ∀ n x, ‖x‖ ≤ radius →
      ‖periodicEulerShadowQuadratic G gamma phase N n x‖ ≤
        quadraticConstant * ‖x‖ ^ 2)
    (hquadraticLipschitz : ∀ n x y,
      ‖x‖ ≤ radius → ‖y‖ ≤ radius →
      dist (periodicEulerShadowQuadratic G gamma phase N n x)
          (periodicEulerShadowQuadratic G gamma phase N n y) ≤
        quadraticConstant * (‖x‖ + ‖y‖) * dist x y)
    (hremainderBoundOnBall : ∀ n x, ‖x‖ ≤ radius →
      ‖periodicEulerShadowRemainder G remainder gamma phase N n x‖ ≤
        remainderBound)
    (hremainderLipschitzOnBall : ∀ n x y,
      ‖x‖ ≤ radius → ‖y‖ ≤ radius →
      dist (periodicEulerShadowRemainder G remainder gamma phase N n x)
          (periodicEulerShadowRemainder G remainder gamma phase N n y) ≤
        remainderLipschitz * dist x y)
    (hself : ((rows.estimates hN).kernel.bound : ℝ) *
      (epsilon * radius + (Real.sqrt (N : ℝ))⁻¹ *
        (quadraticConstant * radius ^ 2 + remainderBound)) ≤ radius)
    (hcontract : ((rows.estimates hN).kernel.bound : ℝ) *
      (epsilon + (Real.sqrt (N : ℝ))⁻¹ *
        (2 * quadraticConstant * radius + remainderLipschitz)) < 1) :
    ∃ error : ℕ → E,
      Tendsto error atTop (nhds 0) ∧
        (∀ n, ‖sqrtShiftWeight N n • error n‖ ≤ radius) ∧
        ∀ n,
          exactMap (N + n + 1)
              (periodicEulerShadowReference gamma phase N n + error n) =
            periodicEulerShadowReference gamma phase N (n + 1) +
              error (n + 1) := by
  have hnormalized :=
    exists_tendsto_zero_orbit_of_criticalJacobianNormalizedForcing_of_rowBound
      D N hN rows
      (periodicEulerShadowLinearPerturbation G J gamma phase N)
      (periodicEulerShadowQuadratic G gamma phase N)
      (periodicEulerShadowRemainder G remainder gamma phase N)
      epsilon quadraticConstant remainderBound remainderLipschitz radius
      hepsilon hquadraticConstant hremainderBound hremainderLipschitz
      hradius hlinear hquadraticBound hquadraticLipschitz
      hremainderBoundOnBall hremainderLipschitzOnBall hself hcontract
  obtain ⟨error, herror, herrorBound, hrec⟩ := hnormalized
  have hrecShifted : ∀ n,
      error (n + 1) =
        shiftedEulerOperatorStep J N n (error n) +
          (((N + n : ℕ) : ℝ))⁻¹ •
            periodicEulerShadowLinearPerturbation G J gamma phase N n
              (error n) +
          ((((N + n : ℕ) : ℝ) ^ 2))⁻¹ •
            (periodicEulerShadowQuadratic G gamma phase N n
                (sqrtShiftWeight N n • error n) +
              periodicEulerShadowRemainder G remainder gamma phase N n
                (sqrtShiftWeight N n • error n)) := by
    have hexpanded :=
      (criticalJacobianNormalizedRecurrence_iff N hN
        (fun n x ↦ D.step n x)
        (periodicEulerShadowLinearPerturbation G J gamma phase N)
        (periodicEulerShadowQuadratic G gamma phase N)
        (periodicEulerShadowRemainder G remainder gamma phase N)
        error).mp hrec
    intro n
    rw [← hstep n]
    exact hexpanded n
  refine ⟨error, herror, herrorBound, ?_⟩
  exact periodicEulerShadow_recurrence_implies_exact_orbit
    G J exactMap remainder hexact gamma phase N hN error hrecShifted

/-- Uniform row bounds and uniform local Taylor estimates reduce the complete
generic argument to the two strict limiting smallness inequalities. -/
theorem exists_tailIndex_periodicEulerExactShadow
    (D : ∀ N : ℕ, 1 ≤ N → DiscreteDichotomyEvolution E)
    (rows : ∀ (N : ℕ) (hN : 1 ≤ N),
      ThreeHalvesDichotomyRowBounds (D N hN) N)
    (greenBound : ℝ)
    (hgreenBound : ∀ (N : ℕ) (hN : 1 ≤ N),
      ((((rows N hN).estimates hN).kernel.bound : NNReal) : ℝ) = greenBound)
    (J : E →L[ℝ] E)
    (hstep : ∀ (N : ℕ) (hN : 1 ≤ N) n,
      (D N hN).step n = shiftedEulerOperatorStep J N n)
    (G : E → E)
    (exactMap remainder : ℕ → E → E)
    (hexact : ∀ m : ℕ, 1 ≤ m → ∀ z : E,
      exactMap m z = z + (m : ℝ)⁻¹ • G z +
        ((m : ℝ) ^ 2)⁻¹ • remainder m z)
    (gamma : ℝ → E) (phase : ℝ)
    (epsilon quadraticConstant remainderBound remainderLipschitz
      radius : ℝ)
    (hepsilon : 0 ≤ epsilon)
    (hquadraticConstant : 0 ≤ quadraticConstant)
    (hremainderBound : 0 ≤ remainderBound)
    (hremainderLipschitz : 0 ≤ remainderLipschitz)
    (hradius : 0 ≤ radius)
    (hlinear : ∀ N n,
      ‖periodicEulerShadowLinearPerturbation G J gamma phase N n‖ ≤ epsilon)
    (hquadraticBound : ∀ N n x, ‖x‖ ≤ radius →
      ‖periodicEulerShadowQuadratic G gamma phase N n x‖ ≤
        quadraticConstant * ‖x‖ ^ 2)
    (hquadraticLipschitz : ∀ N n x y,
      ‖x‖ ≤ radius → ‖y‖ ≤ radius →
      dist (periodicEulerShadowQuadratic G gamma phase N n x)
          (periodicEulerShadowQuadratic G gamma phase N n y) ≤
        quadraticConstant * (‖x‖ + ‖y‖) * dist x y)
    (hremainderBoundOnBall : ∀ N n x, ‖x‖ ≤ radius →
      ‖periodicEulerShadowRemainder G remainder gamma phase N n x‖ ≤
        remainderBound)
    (hremainderLipschitzOnBall : ∀ N n x y,
      ‖x‖ ≤ radius → ‖y‖ ≤ radius →
      dist (periodicEulerShadowRemainder G remainder gamma phase N n x)
          (periodicEulerShadowRemainder G remainder gamma phase N n y) ≤
        remainderLipschitz * dist x y)
    (hselfLimit : greenBound * (epsilon * radius) < radius)
    (hcontractLimit : greenBound * epsilon < 1) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ error : ℕ → E,
      Tendsto error atTop (nhds 0) ∧
        (∀ n, ‖sqrtShiftWeight N n • error n‖ ≤ radius) ∧
        ∀ n,
          exactMap (N + n + 1)
              (periodicEulerShadowReference gamma phase N n + error n) =
            periodicEulerShadowReference gamma phase N (n + 1) +
              error (n + 1) := by
  obtain ⟨N, hN, hself, hcontract⟩ :=
    exists_tailIndex_criticalJacobian_smallness greenBound epsilon
      quadraticConstant remainderBound remainderLipschitz radius
      hselfLimit hcontractLimit
  refine ⟨N, hN, ?_⟩
  apply exists_periodicEulerExactShadow_of_bounds
    (D N hN) N hN J (hstep N hN) (rows N hN)
    G exactMap remainder hexact gamma phase epsilon quadraticConstant
      remainderBound remainderLipschitz radius hepsilon hquadraticConstant
      hremainderBound hremainderLipschitz hradius
      (hlinear N) (hquadraticBound N) (hquadraticLipschitz N)
      (hremainderBoundOnBall N) (hremainderLipschitzOnBall N)
  · simpa only [hgreenBound N hN] using hself
  · simpa only [hgreenBound N hN] using hcontract

end

end ProofProject
