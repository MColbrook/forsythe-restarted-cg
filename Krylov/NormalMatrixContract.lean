module

public import Mathlib

/-! Finite-dimensional matrix statement for the sharp least-order example. -/
@[expose] public section
noncomputable section
open Polynomial Matrix Filter Topology
open scoped BigOperators

namespace ForsytheKrylov.NormalContract

def LeastOrderCircles : Prop :=
  ∀ s : ℕ, 1 ≤ s →
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (A : Matrix ι ι ℝ),
      Fintype.card ι = s+1 ∧ A.transpose * A = A * A.transpose ∧ A.det ≠ 0 ∧
      ∀ v : ι → ℂ,
      let B := A.map Complex.ofRealHom
      let mass := fun u : ι → ℂ => ∑ i, ‖u i‖^2
      let y := fun u : ι → ℂ => (↑(Real.sqrt (mass u))⁻¹ : ℂ) • u
      let run := fun (r : ℕ → ι → ℂ) (p : ℕ → ℂ[X]) =>
        ∀ k, (p k).degree < (s+1 : ℕ) ∧ (p k).eval 0 = 1 ∧
          (∀ q : ℂ[X], q.degree < (s+1 : ℕ) → q.eval 0 = 1 →
            mass ((aeval B (p k)) *ᵥ r k) ≤ mass ((aeval B q) *ᵥ r k)) ∧
          r (k+1) = (aeval B (p k)) *ᵥ r k
      (∀ q : ℂ[X], q.degree < (s+1 : ℕ) → (aeval B q) *ᵥ v = 0 → q = 0) →
      (∃ (r : ℕ → ι → ℂ) (p : ℕ → ℂ[X]), r 0 = v ∧ run r p) ∧
      ∀ (r : ℕ → ι → ℂ) (p : ℕ → ℂ[X]), r 0 = v → run r p →
        (∀ k, 0 < mass (r k) ∧ Real.sqrt (mass (r (k+1))) / Real.sqrt (mass (r k)) < 1) ∧
        ∀ j : ℕ, ∃ g : Circle → (ι → ℂ), Continuous g ∧ Function.Injective g ∧
          {z | ∃ f : ℕ → ℕ, StrictMono f ∧ Tendsto (fun k => y (r (2*f k+j))) atTop (𝓝 z)} =
          Set.range g

end ForsytheKrylov.NormalContract
