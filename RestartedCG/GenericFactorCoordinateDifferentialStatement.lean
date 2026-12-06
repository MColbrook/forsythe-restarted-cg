module

public import RestartedCG.GenericCoreDivisionStatement
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section


namespace RestartedCG

open Polynomial Filter
open scoped Topology

/-- Differentiate the exact factor identity at a core two-cycle. The
term from varying the divided difference vanishes because U is zero. -/
def GenericFactorCoordinateDifferential : Prop :=
  ∀ (D DPlus H J : ℝ → ℝ[X]) (Ccurve Ucurve : ℝ → ℝ)
    (P Q p q dH Δ : ℝ[X]) (a dC dU : ℝ),
    let dd := corePolynomialDividedDifference Δ a
    let S := Q*p + P*q
    D 0 = P → DPlus 0 = Q → Ucurve 0 = 0 → J 0 = dd →
    HasDerivAt Ccurve dC 0 → HasDerivAt Ucurve dU 0 →
    (∀ x, HasDerivAt (fun t ↦ (D t).eval x) (p.eval x) 0) →
    (∀ x, HasDerivAt (fun t ↦ (DPlus t).eval x) (q.eval x) 0) →
    (∀ x, HasDerivAt (fun t ↦ (H t).eval x) (dH.eval x) 0) →
    (∀ x, DifferentiableAt ℝ (fun t ↦ (J t).eval x) 0) →
    (∀ᶠ t in 𝓝 (0 : ℝ),
      D t * DPlus t = C (Ccurve t) + Δ * H t + C (Ucurve t) * J t) →
    S = C dC + Δ * dH + C dU * dd

end RestartedCG
