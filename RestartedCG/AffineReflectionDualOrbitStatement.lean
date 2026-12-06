module

public import RestartedCG.AffineReflectionPolynomialsStatement

@[expose] public section


open Polynomial
open scoped BigOperators

namespace RestartedCG

/-- The primal and dual finite identities used in the restarted orbit. -/
structure FinitePrimalDualEquations
    (S : Finset ℝ) (d : ℕ) (w ν : ℕ → ℝ → ℝ)
    (P K : ℕ → ℝ[X]) (H : ℕ → ℝ) : Prop where
  orthogonal : ∀ n (q : ℝ[X]), q.natDegree < d →
    (∑ x ∈ S, ν n x * (K n * q).eval x) = 0
  primal_nodal : ∀ n x, x ∈ S →
    w n x * (P n).eval x = H n * (K n).eval x / (Lagrange.nodal S id).derivative.eval x
  dual_nodal : ∀ n x, x ∈ S →
    ν n x * (K n).eval x = (P n).eval x / (H n * (Lagrange.nodal S id).derivative.eval x)
  primal_update : ∀ n x, x ∈ S → w (n + 1) x = w n x * (P n).eval x ^ 2 / H n
  dual_update : ∀ n x, x ∈ S →
    (K (n + 1)).eval x = (P n * P (n + 1)).eval x * (K n).eval x / H (n + 1)
  dual_transport : ∀ n x, x ∈ S →
    ν (n + 2) x * ((K (n + 1)).eval x) ^ 2 =
      H n / H (n + 1) * (ν n x * ((K n).eval x) ^ 2)

/-- Reflection preserves all primal and dual identities with the same energies. -/
def AffineReflectionDualOrbit : Prop :=
  ∀ (c : ℝ) (S : Finset ℝ) (s d : ℕ) (w ν : ℕ → ℝ → ℝ) (P K : ℕ → ℝ[X]) (H : ℕ → ℝ),
    S.card = s + d + 1 → FinitePrimalDualEquations S d w ν P K H →
    FinitePrimalDualEquations (reflectedNodes c S) d
      (fun n x ↦ w n (reflectedNode c x)) (fun n x ↦ ν n (reflectedNode c x))
      (fun n ↦ reflectedPolynomial c s (P n)) (fun n ↦ reflectedPolynomial c d (K n)) H

/-- In five nodes both the cubic product identity and the external
value condition have the same form after reflection. -/
def FiveNodeReflectedProductIdentity : Prop :=
  ∀ (c α h : ℝ) (J A : Finset ℝ) (Pe Po : ℝ[X]),
    J.card = 5 → Pe * Po - C h = Lagrange.nodal J id * (X - C α) →
    (∀ x ∈ A, (Pe * Po).eval x = -h) →
    let Pe' := reflectedPolynomial c 3 Pe
    let Po' := reflectedPolynomial c 3 Po
    Pe' * Po' - C h = Lagrange.nodal (reflectedNodes c J) id * (X - C (reflectedNode c α)) ∧
    (∀ x ∈ reflectedNodes c A, (Pe' * Po').eval x = -h)

end RestartedCG
