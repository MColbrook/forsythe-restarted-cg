module

public import RestartedCG.SixNodeRootTrackingStatement

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

/-- Consecutive nodes of a finite ordered real support have opposite
signs of the nodal derivative. -/
def ConsecutiveNodalDerivativeSigns : Prop :=
  ∀ (S : Finset ℝ) (a b : ℝ),
    a ∈ S → b ∈ S → a < b → (∀ x ∈ S, x ≤ a ∨ b ≤ x) →
    (Lagrange.nodal S id).derivative.eval a *
      (Lagrange.nodal S id).derivative.eval b < 0

/-- The dual nodal formula forces a sign change in a gap with no support
node inside, when the primal values agree in sign at the endpoints. -/
def DualGapSignChange : Prop :=
  ∀ (S : Finset ℝ) (a b : ℝ) (K P : ℝ[X]) (w : ℝ → ℝ) (H : ℝ),
    a ∈ S → b ∈ S → a < b → (∀ x ∈ S, x ≤ a ∨ b ≤ x) →
    0 < H → 0 < w a → 0 < w b → 0 < P.eval a * P.eval b →
    (∀ x ∈ S, w x * P.eval x = H * K.eval x / (Lagrange.nodal S id).derivative.eval x) →
    K.eval a * K.eval b < 0

/-- A monic polynomial whose degree equals the number of disjoint
sign-changing intervals has exactly one distinct, simple root in each. -/
def PolynomialSignWindowIsolation.{u} : Prop :=
  ∀ {ι : Type u} [DecidableEq ι] (S : Finset ι) (l r : ι → ℝ) (P : ℝ[X]),
    (∀ i ∈ S, l i < r i) →
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (Set.Ioo (l i) (r i)) (Set.Ioo (l j) (r j))) →
    IsMonicOfDegree P S.card →
    (∀ i ∈ S, P.eval (l i) * P.eval (r i) < 0) →
    ∃ a : ι → ℝ,
      (∀ i ∈ S, a i ∈ Set.Ioo (l i) (r i) ∧ P.IsRoot (a i)) ∧
      P = ∏ i ∈ S, (X - C (a i)) ∧
      (∀ i ∈ S, ∀ x ∈ Set.Ioo (l i) (r i), P.IsRoot x ↔ x = a i)

end RestartedCG
