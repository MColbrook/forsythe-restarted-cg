module

public import Mathlib

/-! Matrix form of the real-arithmetic example, with real coefficients and real limits. -/
@[expose] public section
noncomputable section
open Polynomial Matrix Filter Topology
open scoped BigOperators

namespace ForsytheKrylov.NormalRealContract

def RealCircles : Prop :=
  ∀ s : ℕ, 1 ≤ s →
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (A : Matrix ι ι ℝ),
      Fintype.card ι = s+1 ∧ A.transpose*A = A*A.transpose ∧ A.det ≠ 0 ∧
      ∀ v : ι → ℝ,
      let mass := fun u : ι → ℝ => ∑ i, (u i)^2
      let y := fun u : ι → ℝ => (Real.sqrt (mass u))⁻¹ • u
      let run := fun (r : ℕ → ι → ℝ) (p : ℕ → ℝ[X]) =>
        ∀ k, (p k).degree < (s+1 : ℕ) ∧ (p k).eval 0 = 1 ∧
          (∀ q : ℝ[X], q.degree < (s+1 : ℕ) → q.eval 0 = 1 →
            mass ((aeval A (p k)) *ᵥ r k) ≤ mass ((aeval A q) *ᵥ r k)) ∧
          r (k+1) = (aeval A (p k)) *ᵥ r k
      (∀ q : ℝ[X], q.degree < (s+1 : ℕ) → (aeval A q) *ᵥ v = 0 → q = 0) →
      (∃ (r : ℕ → ι → ℝ) (p : ℕ → ℝ[X]), r 0 = v ∧ run r p) ∧
      ∀ (r : ℕ → ι → ℝ) (p : ℕ → ℝ[X]), r 0 = v → run r p →
        (∀ k, 0 < mass (r k) ∧ Real.sqrt (mass (r (k+1))) / Real.sqrt (mass (r k)) < 1) ∧
        ∀ j : ℕ, ∃ g : Circle → (ι → ℝ), Continuous g ∧ Function.Injective g ∧
          {z | ∃ f : ℕ → ℕ, StrictMono f ∧ Tendsto (fun k => y (r (2*f k+j))) atTop (𝓝 z)} =
          Set.range g

end ForsytheKrylov.NormalRealContract
