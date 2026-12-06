module
public import Mathlib
@[expose] public section
namespace KrylovTheorems
open Polynomial Filter Set Finset
open scoped Topology BigOperators

/-- The supplement's diagonal example, using the ordinary Euclidean residual
for the reported norm ratios and directions. There is no floor on the weights. -/
def AdaptiveWeights : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∀ (x : Fin (s+1) → ℝ), Function.Injective x → (∀ i, x i ≠ 0) →
    ∀ (α : ℝ), 0 ≤ α → ∀ (r : ℕ → Fin (s+1) → ℝ) (p : ℕ → ℝ[X]), (∀ i, r 0 i ≠ 0) →
    (∀ k, (p k).degree < (s+1 : ℕ) ∧ (p k).eval 0 = 1 ∧
      (∀ q : ℝ[X], q.degree < (s+1 : ℕ) → q.eval 0 = 1 →
        ∑ i, |r k i|^(2+α)*((p k).eval (x i))^2 ≤ ∑ i, |r k i|^(2+α)*(q.eval (x i))^2) ∧
      ∀ i, r (k+1) i = (p k).eval (x i)*r k i) →
    let L := fun i ↦ (Lagrange.basis Finset.univ x i).eval 0
    let u := fun k i ↦ Real.log |r k i| - Real.log |L i|/(2+α)
    let norm := fun v : Fin (s+1) → ℝ ↦ Real.sqrt (∑ i, (v i)^2)
    let y := fun v : Fin (s+1) → ℝ ↦ fun i ↦ v i / norm v
    (∀ k i, r k i ≠ 0 ∧ (p k).eval (x i) =
      L i / ((∑ j, (L j)^2/|r k j|^(2+α)) * |r k i|^(2+α))) ∧
    (∀ k i j, u k i-u k j = (-(1+α))^k * (u 0 i-u 0 j)) ∧
    (α = 0 → ∀ k, y (r (k+2)) = y (r k)) ∧
    (0 < α → ∀ b : Fin 2, ∃ j, (∀ i, if b.val=0 then u 0 i ≤ u 0 j else u 0 j ≤ u 0 i) ∧
      let v := fun i ↦ if u 0 i = u 0 j then
        (((L i)/|L i|)^b.val * (r 0 i/|r 0 i|)) * (|L i|/|L j|) ^ (1/(2+α)) else 0
      Tendsto (fun k ↦ y (r (2*k+b.val))) atTop (𝓝 (y v))) ∧
    (0 < α → (∃ i j, u 0 i ≠ u 0 j) →
      Tendsto (fun k ↦ norm (r (k+1))/norm (r k)) atTop (𝓝 0))
end KrylovTheorems
