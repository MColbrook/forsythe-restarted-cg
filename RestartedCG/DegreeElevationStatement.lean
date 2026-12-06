module

public import Mathlib

@[expose] public section


open Polynomial
open scoped BigOperators

namespace ForsytheCG

noncomputable def elevatePolynomial (P : ℝ[X]) (m : ℕ) (a : ℕ → ℝ) (R : ℝ) : ℝ[X] :=
  P * ∏ j ∈ Finset.range m, (X - C (R * a j))

noncomputable def elevateDenominator (m : ℕ) (a : ℕ → ℝ) (R : ℝ) : ℝ :=
  ∏ j ∈ Finset.range m, -R * a j

noncomputable def elevateNormalized (P Q : ℝ[X]) (m : ℕ) (p q : ℕ → ℝ) (R t : ℝ) : ℝ :=
  (elevatePolynomial P m p R).eval t * (elevatePolynomial Q m q R).eval t /
    (elevateDenominator m p R * elevateDenominator m q R)

noncomputable def distantLinearFactor (a : ℝ) : ℝ[X] :=
  1 - X * C a⁻¹

noncomputable def distantPair (p q : ℕ → ℝ) (j : ℕ) : ℝ[X] :=
  distantLinearFactor (p j) * distantLinearFactor (q j)

noncomputable def distantScaledProduct (m : ℕ) (r p q : ℕ → ℝ) (ε : ℝ) : ℝ[X] :=
  (∏ i ∈ Finset.range 8, (X - C (ε * r i))) * ∏ j ∈ Finset.range m, distantPair p q j

/-- Product identity for the normalised elevated polynomials at bounded evaluation points. -/
def ElevationBoundedProduct : Prop :=
  ∀ (P Q : ℝ[X]) (m : ℕ) (p q : ℕ → ℝ) (R t : ℝ), R ≠ 0 →
    (∀ j < m, p j ≠ 0 ∧ q j ≠ 0) →
    elevateNormalized P Q m p q R t =
      P.eval t * Q.eval t * ∏ j ∈ Finset.range m, (1 - R⁻¹ * t / p j) * (1 - R⁻¹ * t / q j)

/-- Exact far-field identity after the change of variables t=z/ε. -/
def ElevationScaledProduct : Prop :=
  ∀ (P Q : ℝ[X]) (m : ℕ) (r p q : ℕ → ℝ) (ε z : ℝ), ε ≠ 0 →
    (∀ j < m, p j ≠ 0 ∧ q j ≠ 0) →
    P * Q = (∏ i ∈ Finset.range 8, (X - C (r i))) →
    ε ^ 8 * elevateNormalized P Q m p q ε⁻¹ (z / ε) =
      (distantScaledProduct m r p q ε).eval z

/-- Each distant normalized factor tends to one on taking ε to zero
at a fixed bounded evaluation point. -/
def ElevationBoundedLimit : Prop :=
  ∀ (P Q : ℝ[X]) (m : ℕ) (p q : ℕ → ℝ) (t : ℝ),
    Filter.Tendsto (fun ε : ℝ ↦ P.eval t * Q.eval t *
      ∏ j ∈ Finset.range m, (1 - ε * t / p j) * (1 - ε * t / q j))
      (nhds 0) (nhds (P.eval t * Q.eval t))

/-- For ordered positive pairs, the distant roots are simple with negative
derivative at p_j and positive derivative at q_j whenever the bounded
scaled roots all lie below p_j, including at ε=0. -/
def ElevationDistantRootSigns : Prop :=
  ∀ (m : ℕ) (r p q : ℕ → ℝ) (ε : ℝ) (j : ℕ), j < m →
    (∀ k < m, 0 < p k ∧ p k < q k) →
    (∀ i k, i < k → k < m → q i < p k) →
    let A := distantScaledProduct m r p q ε
    A.eval (p j) = 0 ∧ A.eval (q j) = 0 ∧
    ((∀ i < 8, ε * r i < p j) →
      A.derivative.eval (p j) < 0 ∧ 0 < A.derivative.eval (q j))

/-- A root of the positive level ε^8 C in the neighbourhood of q_j,
on or above p_j, lies to the right of q_j. This conditional statement
does not assert existence of the analytic continuation. -/
def ElevationDistantRightSide : Prop :=
  ∀ (m : ℕ) (r p q : ℕ → ℝ) (ε c z : ℝ) (j : ℕ),
    ε ≠ 0 → 0 < c → j < m →
    (∀ k < m, 0 < p k ∧ p k < q k) →
    (∀ i k, i < k → k < m → q i < p k) →
    (∀ i < 8, ε * r i < p j) →
    p j ≤ z → (distantScaledProduct m r p q ε).eval z = ε ^ 8 * c → q j < z

end ForsytheCG