module

public import Mathlib

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

/-- Reflection of the real spectral variable. -/
noncomputable def reflectedNode (c x : ℝ) : ℝ := c - x

/-- Reflection of a finite real spectral support. -/
noncomputable def reflectedNodes (c : ℝ) (S : Finset ℝ) : Finset ℝ :=
  S.image (reflectedNode c)

/-- The signed affine composition preserves monicity in the specified degree. -/
noncomputable def reflectedPolynomial (c : ℝ) (d : ℕ) (P : ℝ[X]) : ℝ[X] :=
  C ((-1 : ℝ) ^ d) * P.comp (C c - X)

def AffineReflectionPolynomials : Prop :=
  (∀ (c : ℝ) (d : ℕ) (P : ℝ[X]), (reflectedPolynomial c d P).natDegree = P.natDegree) ∧
  (∀ (c : ℝ) (d : ℕ) (P : ℝ[X]), IsMonicOfDegree P d →
    IsMonicOfDegree (reflectedPolynomial c d P) d) ∧
  (∀ (c x : ℝ) (d : ℕ) (P : ℝ[X]),
    (reflectedPolynomial c d P).eval (reflectedNode c x) = (-1 : ℝ) ^ d * P.eval x) ∧
  (∀ (c : ℝ) (S : Finset ℝ),
    Lagrange.nodal (reflectedNodes c S) id = reflectedPolynomial c S.card (Lagrange.nodal S id)) ∧
  (∀ (c x : ℝ) (S : Finset ℝ),
    (Lagrange.nodal (reflectedNodes c S) id).derivative.eval (reflectedNode c x) =
      (-1 : ℝ) ^ (S.card + 1) * (Lagrange.nodal S id).derivative.eval x)

def AffineReflectionCoefficientEstimate : Prop :=
  ∀ (c : ℝ) (m : ℕ), ∃ B : ℝ, 0 ≤ B ∧
    ∀ (P : ℝ[X]) (E : ℝ), P.natDegree ≤ m → 0 ≤ E →
      (∀ j, |P.coeff j| ≤ E) →
      ∀ j, |(P.comp (C c - X)).coeff j| ≤ B * E

def AffineReflectionCoefficientLimits : Prop :=
  ∀ (c : ℝ) (m d : ℕ) (P : ℕ → ℝ[X]) (Q : ℝ[X]),
    (∀ n, (P n).natDegree ≤ m) → Q.natDegree ≤ m →
    (∀ j, Tendsto (fun n ↦ (P n).coeff j) atTop (𝓝 (Q.coeff j))) →
    ∀ j, Tendsto (fun n ↦ (reflectedPolynomial c d (P n)).coeff j) atTop
      (𝓝 ((reflectedPolynomial c d Q).coeff j))

end RestartedCG
