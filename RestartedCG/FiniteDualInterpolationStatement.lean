module

public import Mathlib

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

/-- The interpolant with the reciprocal nodal derivatives already
absorbed into its coefficients. -/
noncomputable def weightedNodalInterpolant {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (x b : ι → ℝ) : ℝ[X] :=
  ∑ i ∈ S, C (b i) * Lagrange.nodal (S.erase i) x

/-- The interpolation formula for the finite dual orthogonal polynomial. -/
def FiniteDualInterpolationRecovery.{u} : Prop :=
  ∀ {ι : Type u} [DecidableEq ι] (S : Finset ι) (x w : ι → ℝ)
    (H : ℝ) (P K : ℝ[X]),
    Set.InjOn x (S : Set ι) → H ≠ 0 → K.degree < (S.card : WithBot ℕ) →
    (∀ i ∈ S, w i * P.eval (x i) =
      H * K.eval (x i) / (Lagrange.nodal S x).derivative.eval (x i)) →
    K = weightedNodalInterpolant S x (fun i ↦ w i * P.eval (x i) / H)

/-- On an even subsequence and its adjacent odd subsequence, the dual
polynomials have the same limit. The external nodes contribute their
nodal factor, leaving a monic polynomial on the core nodes. -/
def FiniteDualInterpolationTransport.{u} : Prop :=
  ∀ {ι : Type u} [DecidableEq ι] (J A : Finset ι) (d : ℕ) (x u : ι → ℝ)
    (w w' : ℕ → ι → ℝ) (P P' K K' : ℕ → ℝ[X]) (Pe Po : ℝ[X])
    (H H' : ℕ → ℝ) (h : ℝ),
    let S := J ∪ A
    let D := Lagrange.nodal S x
    Disjoint J A → d < J.card → Set.InjOn x (S : Set ι) → 0 < h →
    (∀ n, H n ≠ 0 ∧ H' n ≠ 0) →
    (∀ n, IsMonicOfDegree (K n) (A.card + d) ∧ IsMonicOfDegree (K' n) (A.card + d)) →
    (∀ n i, i ∈ S → w n i * (P n).eval (x i) = H n * (K n).eval (x i) / D.derivative.eval (x i)) →
    (∀ n i, i ∈ S → w' n i * (P' n).eval (x i) = H' n * (K' n).eval (x i) / D.derivative.eval (x i)) →
    (∀ n i, i ∈ S → w' n i = w n i * (P n).eval (x i) ^ 2 / H n) →
    Tendsto H atTop (𝓝 h) → Tendsto H' atTop (𝓝 h) →
    (∀ i ∈ S, Tendsto (fun n ↦ w n i) atTop (𝓝 (u i))) →
    (∀ i ∈ S, Tendsto (fun n ↦ (P n).eval (x i)) atTop (𝓝 (Pe.eval (x i)))) →
    (∀ i ∈ S, Tendsto (fun n ↦ (P' n).eval (x i)) atTop (𝓝 (Po.eval (x i)))) →
    (∀ i ∈ A, u i = 0) →
    (∀ i ∈ J, Pe.eval (x i) * Po.eval (x i) = h) →
    ∃ R : ℝ[X], IsMonicOfDegree R d ∧
      (∀ j, Tendsto (fun n ↦ (K n).coeff j) atTop (𝓝 ((Lagrange.nodal A x * R).coeff j))) ∧
      (∀ j, Tendsto (fun n ↦ (K' n).coeff j) atTop (𝓝 ((Lagrange.nodal A x * R).coeff j))) ∧
      (∀ i ∈ J, u i * Pe.eval (x i) = h * R.eval (x i) /
        (Lagrange.nodal J x).derivative.eval (x i))

end RestartedCG
