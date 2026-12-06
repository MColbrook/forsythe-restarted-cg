module
public import Mathlib

@[expose] public section
noncomputable section
namespace ForsytheKrylov.SmallDualWeightsContract
open Polynomial Filter
open scoped Topology

/-- Squared norm of a monic restart polynomial for a discrete probability measure. -/
def energy (X : Finset ℝ) (w : X → ℝ) (P : ℝ[X]) : ℝ := ∑ x : X, w x * (P.eval x.val)^2

/-- For a finite spectral orbit with dual degree at most two, both sequences
of weights converge. The nodes may be any real numbers. -/
def SmallDualWeights : Prop :=
  ∀ (X : Finset ℝ) (s : ℕ), 1 ≤ s → s < X.card → X.card - s - 1 ≤ 2 →
    ∀ (w : ℕ → X → ℝ) (P : ℕ → ℝ[X]),
      (∀ k x, 0 ≤ w k x) → (∀ k, ∑ x, w k x = 1) →
      (∀ k, (P k).Monic ∧ (P k).natDegree = s) →
      (∀ k (q : ℝ[X]), q.degree < s →
        ∑ x : X, w k x * (P k).eval x.val * q.eval x.val = 0) →
      (∀ (k : ℕ) (x : X), w (k+1) x = w k x * (P k).eval x.val ^ 2 /
        energy X (w k) (P k)) →
      ∀ j : Fin 2, ∃ v : X → ℝ, Tendsto (fun k : ℕ ↦ w (2*k+j.val)) atTop (𝓝 v)

end ForsytheKrylov.SmallDualWeightsContract
