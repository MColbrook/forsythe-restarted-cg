module
public import Mathlib
@[expose] public section
namespace KrylovTheorems
open Filter Polynomial Finset
open scoped Topology BigOperators
/-- Quantitative estimates and invariance under rescaling the diagonal metric. -/
def AdaptiveBounds : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∀ (x : Fin (s+1) → ℝ), Function.Injective x → (∀ i,x i≠0) →
    let L := fun i => (Lagrange.basis univ x i).eval 0
    let D := fun (w : Fin (s+1) → ℝ) => ∑ i,(L i)^2/w i
    let opt := fun w i => L i/(D w*w i)
    (∀ w v, (∀ i,0<w i) → (∀ i,0<v i) →
      (opt w=opt v ↔ ∃ c : ℝ,0<c ∧ ∀ i,v i=c*w i)) ∧
    ∀ (α : ℝ),0<α → ∀ (r : ℕ → Fin (s+1) → ℝ) (p : ℕ → ℝ[X]),
      (∀ i,r 0 i≠0) →
      (∀ k,(p k).degree<(s+1 : ℕ) ∧ (p k).eval 0=1 ∧
        (∀ q : ℝ[X],q.degree<(s+1 : ℕ) → q.eval 0=1 →
          ∑ i,|r k i|^(2+α)*((p k).eval (x i))^2 ≤ ∑ i,|r k i|^(2+α)*(q.eval (x i))^2) ∧
        ∀ i,r (k+1) i=(p k).eval (x i)*r k i) →
      let u := fun i => Real.log |r 0 i|-Real.log |L i|/(2+α)
      (∀ k j b,(∀ i,(L b)^2≤(L i)^2) → (L b)^2/|r k j|^(2+α) ≤ D (fun i => |r k i|^(2+α))) ∧
      ((∃ i j,u i≠u j) → ∃ lo hi : ℕ → Fin (s+1),
        (∀ k i,|r k (lo k)|≤|r k i| ∧ |r k i|≤|r k (hi k)|) ∧
        Tendsto (fun k => |r k (lo k)|/|r k (hi k)|) atTop (𝓝 0) ∧
        ∃ C : ℝ,0<C ∧ ∀ k,|r (k+1) (hi (k+1))|≤C*|r k (lo k)|)
end KrylovTheorems
