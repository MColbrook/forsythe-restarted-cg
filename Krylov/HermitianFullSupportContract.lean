module
public import Krylov.HermitianContract
@[expose] public section
noncomputable section
open Filter Polynomial
open scoped Topology BigOperators
namespace ForsytheKrylov.HermitianContract

/-- A limiting measure with the largest possible support excludes every
persistent node on the negative level of the limiting product. -/
def FullSupportExclusion : Prop :=
  ∀ (I : Type) [Fintype I] (s : ℕ) (x : I → ℝ) (w : ℕ → I → ℝ) (p : ℕ → ℝ[X]),
    Function.Injective x → (∀ i,x i≠0) → (∀ k i,0≤w k i) → (∀ k,∑ i,w k i=1) →
    (∀ k,minimizes s x (w k) (p k)) →
    let H := fun k ↦ energy x (w k) (p k)
    (∀ k,0<H k) → (∀ k i,w (k+1) i=w k i*(p k).eval (x i)^2/H k) →
    ∀ (h : ℝ) (Q : ℝ[X]), h<1 → Tendsto H atTop (𝓝 h) →
    (∀ j,Tendsto (fun k ↦ (p k*p (k+1)).coeff j) atTop (𝓝 (Q.coeff j))) →
    ∀ (seq : ℕ → ℕ) (W : I → ℝ), StrictMono seq → Tendsto (w ∘ seq) atTop (𝓝 W) →
    (Finset.univ.filter (fun i ↦ 0<W i)).card=2*s →
    ∀ i,(∀ᶠ k in atTop,0<w k i) → Q.eval (x i) ≠ -h

end ForsytheKrylov.HermitianContract
