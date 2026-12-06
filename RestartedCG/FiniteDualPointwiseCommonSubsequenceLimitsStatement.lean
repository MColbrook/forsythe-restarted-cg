module

public import RestartedCG.FiniteDualInterpolationStatement

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

/-- Along every sequence of restarts there is a common subsequential
limit for the dual polynomials at two adjacent restarts, consisting
of the exterior nodal factor and a monic polynomial on the core. -/
def FiniteDualPointwiseCommonSubsequenceLimits.{u} : Prop :=
  ∀ {ι : Type u} [DecidableEq ι] (J A : Finset ι) (d : ℕ)
    (x : ι → ℝ) (w : ℕ → ι → ℝ) (P K : ℕ → ℝ[X])
    (Pe Po : ℝ[X]) (H : ℕ → ℝ) (h : ℝ),
    let S := J ∪ A
    let D := Lagrange.nodal S x
    Disjoint J A → d < J.card → Set.InjOn x (S : Set ι) → 0 < h →
    (∀ n, H n ≠ 0) →
    (∀ n, IsMonicOfDegree (K n) (A.card + d)) →
    (∀ n i, i ∈ S → w n i ∈ Set.Icc (0 : ℝ) 1) →
    (∀ n i, i ∈ S → w n i * (P n).eval (x i) = H n * (K n).eval (x i) / D.derivative.eval (x i)) →
    (∀ n i, i ∈ S → w (n + 1) i = w n i * (P n).eval (x i) ^ 2 / H n) →
    Tendsto H atTop (𝓝 h) →
    (∀ i ∈ S, Tendsto (fun n ↦ (P (2 * n)).eval (x i)) atTop (𝓝 (Pe.eval (x i)))) →
    (∀ i ∈ S, Tendsto (fun n ↦ (P (2 * n + 1)).eval (x i)) atTop (𝓝 (Po.eval (x i)))) →
    (∀ i ∈ A, Tendsto (fun n ↦ w n i) atTop (𝓝 0)) →
    (∀ i ∈ J, Pe.eval (x i) * Po.eval (x i) = h) →
    ∀ φ : ℕ → ℕ, StrictMono φ →
    ∃ (ψ : ℕ → ℕ) (u : ι → ℝ) (R : ℝ[X]) (b : ℕ),
      StrictMono ψ ∧ b ≤ 1 ∧ (∀ n, φ (ψ n) % 2 = b) ∧
      (∀ i ∈ S, Tendsto (fun n ↦ w (φ (ψ n)) i) atTop (𝓝 (u i))) ∧
      (∀ i, 0 ≤ u i) ∧
      IsMonicOfDegree R d ∧
      (∀ j, Tendsto (fun n ↦ (K (φ (ψ n))).coeff j) atTop
        (𝓝 ((Lagrange.nodal A x * R).coeff j))) ∧
      (∀ j, Tendsto (fun n ↦ (K (φ (ψ n) + 1)).coeff j) atTop
        (𝓝 ((Lagrange.nodal A x * R).coeff j))) ∧
      (∀ i ∈ J, u i * (if b = 0 then Pe else Po).eval (x i) =
        h * R.eval (x i) / (Lagrange.nodal J x).derivative.eval (x i))

end RestartedCG
