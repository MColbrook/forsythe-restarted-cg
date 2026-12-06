module

public import RestartedCG.FiniteDualCommonSubsequenceLimitsStatement
public import RestartedCG.FiveNodeTestIntervalStatement

@[expose] public section


open Polynomial Filter Set
open scoped Topology

namespace RestartedCG

/-- The common five-node limit has the exterior factors and one real
linear factor whose root is in the closed missing gap. -/
def FiveNodeDualLimitIntervalOnFiniteSets : Prop :=
  ∀ {ι : Type} [DecidableEq ι] (J A : Finset ι) (x : ι → ℝ)
    (l u : ι) (v : ι → ℝ) (P R : ℝ[X]) (h β : ℝ),
    let D := Lagrange.nodal J x
    Set.InjOn x (J : Set ι) → l ∈ J → u ∈ J → 0 < h → IsMonicOfDegree R 1 →
    (∀ i, 0 ≤ v i) →
    (∀ i ∈ J, v i * P.eval (x i) = h * R.eval (x i) / D.derivative.eval (x i)) →
    P.eval (x l) * D.derivative.eval (x l) ≤ 0 →
    0 ≤ P.eval (x u) * D.derivative.eval (x u) →
    x u ≤ β → (∀ i ∈ A, x i ≤ β) →
    ∃ θ ∈ Icc (x l) (x u), R = X - C θ ∧
      ∀ z, IsRoot (Lagrange.nodal A x * R) z → z ≤ β

def FiveNodeDualLimitInterval : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (J A : Finset ι) (x : ι → ℝ)
    (l u : ι) (v : ι → ℝ) (P R : ℝ[X]) (h β : ℝ),
    let D := Lagrange.nodal J x
    Set.InjOn x (J : Set ι) → l ∈ J → u ∈ J → 0 < h → IsMonicOfDegree R 1 →
    (∀ i, 0 ≤ v i) →
    (∀ i ∈ J, v i * P.eval (x i) = h * R.eval (x i) / D.derivative.eval (x i)) →
    P.eval (x l) * D.derivative.eval (x l) ≤ 0 →
    0 ≤ P.eval (x u) * D.derivative.eval (x u) →
    x u ≤ β → (∀ i ∈ A, x i ≤ β) →
    ∃ θ ∈ Icc (x l) (x u), R = X - C θ ∧
      ∀ z, IsRoot (Lagrange.nodal A x * R) z → z ≤ β

end RestartedCG
