module

public import ProofProject.PeriodicEulerExactShadow
public import ProofProject.CriticalEulerSpectralRowBounds

@[expose] public section


/-!
# Exact shadow from a critical spectral splitting

This is the dimension-independent theorem. Once the
critical Jacobian has the five primary blocks and the local
Taylor estimates hold, a sufficiently late harmonic tail is an exact
orbit of the nonautonomous coordinate maps and converges to the selected
periodic leading orbit.
-/

namespace ProofProject

noncomputable section

open Filter

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem exists_criticalEulerExactShadow
    (S : CriticalEulerSpectralSplitting E)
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
      ‖periodicEulerShadowLinearPerturbation G S.jacobian gamma phase N n‖ ≤
        epsilon)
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
    (hselfLimit : (criticalEulerGreenBound S : ℝ) *
      (epsilon * radius) < radius)
    (hcontractLimit : (criticalEulerGreenBound S : ℝ) * epsilon < 1) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ error : ℕ → E,
      Tendsto error atTop (nhds 0) ∧
        (∀ n, ‖sqrtShiftWeight N n • error n‖ ≤ radius) ∧
        ∀ n,
          exactMap (N + n + 1)
              (periodicEulerShadowReference gamma phase N n + error n) =
            periodicEulerShadowReference gamma phase N (n + 1) +
              error (n + 1) := by
  apply exists_tailIndex_periodicEulerExactShadow
    (fun N hN ↦ criticalEulerDichotomy S N hN)
    (fun N hN ↦ criticalEulerThreeHalvesRowBounds S N hN)
    (criticalEulerGreenBound S : ℝ)
    (fun N hN ↦ criticalEuler_estimates_bound S N hN)
    S.jacobian (fun _N _hN _n ↦ rfl)
    G exactMap remainder hexact gamma phase epsilon quadraticConstant
      remainderBound remainderLipschitz radius hepsilon hquadraticConstant
      hremainderBound hremainderLipschitz hradius hlinear hquadraticBound
      hquadraticLipschitz hremainderBoundOnBall
      hremainderLipschitzOnBall hselfLimit hcontractLimit

end

end ProofProject
