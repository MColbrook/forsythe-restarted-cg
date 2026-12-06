module
public import Mathlib
@[expose] public section
namespace KrylovTheorems
open Filter Set
open scoped Topology BigOperators

def ReturnMaps : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set E) (Φ : E → E) (p : E) (θ ρ : ℝ),
    IsOpen U → p ∈ U → ContDiffOn ℝ 1 Φ U → Φ p = p → 0 < θ → θ < ρ → ρ < 1 →
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (M : ℝ) (B : ℕ → E → E) (j₀ : ℕ), 0 < M →
      (∀ j ≥ j₀, ContDiffOn ℝ 1 (B j) U ∧ ∀ x ∈ U,
        ‖B j x - Φ x‖ ≤ M * θ^j ∧ ‖fderiv ℝ (B j) x - fderiv ℝ Φ x‖ ≤ M * θ^j) →
      M * θ^j₀ ≤ ε → ∃ x : ℕ → E, ∀ j : ℕ,
        x j ∈ U ∧ x (j+1) = B (j₀+j) (x j) ∧ ‖x j - p‖ ≤ C * (M * θ^j₀) * ρ^j

def Drift : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ q : ℝ, 0 < q → q ≤ 1/2 →
    let a : ℕ → ℝ := fun j ↦ ((N+j : ℕ) : ℝ) ^ (-q)
    let D : ℕ → ℝ := fun k ↦ (∑ j ∈ Finset.range k, (a j + (a j)^2)) - ∑ j ∈ Finset.range k, a j
    (∀ k, D (k+1) - D k = (a k)^2) ∧ Tendsto D atTop atTop ∧
    Tendsto (fun k ↦ D (k+1) - D k) atTop (𝓝 0) ∧
    ∀ φ : ℝ, ∃ i : ℕ → ℕ, StrictMono i ∧ ∃ m : ℕ → ℕ,
      Tendsto (fun k ↦ D (i k) - (φ + (m k : ℝ)*(2*Real.pi))) atTop (𝓝 0)

def krylov {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →ₗ[ℝ] E) (u : E) (s : ℕ) : Set E :=
  {y | ∃ c : ℕ → ℝ, y = u + ∑ j ∈ Finset.range s, c j • (A^(j+1)) u}

def least {E : Type} (S : Set E) (f : E → ℝ) (v : E) : Prop := v ∈ S ∧ ∀ w ∈ S, f v ≤ f w

/-- The initial coordinate is 0 in Z/dZ. Taking R=B^(1/d) gives the tensor
product from the supplement, with (R^d) = B. -/
def CyclicReduction : Prop :=
  ∀ (d : ℕ) [NeZero d] (s : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : E →ₗ[ℝ] E) (A : (ZMod d → E) →ₗ[ℝ] (ZMod d → E))
    (u : E) (r : ℕ → ZMod d → E),
    (∀ v j, A v j = R (v (j-1))) →
    (∀ j, r 0 j = if j=0 then u else 0) →
    (∀ k, least (krylov A (r k) s) (fun v ↦ ∑ j, ‖v j‖^2) (r (k+1))) →
    (∀ k j, r k j = if j=0 then r k 0 else 0) ∧
    (∀ k, least (krylov (R^d) (r k 0) (s/d)) (fun v ↦ ‖v‖^2) (r (k+1) 0)) ∧
    (s < d → ∀ k, r k = r 0)

end KrylovTheorems
