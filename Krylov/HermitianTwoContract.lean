module
public import Mathlib

/-! # Two-step convergence on real spectral data of every finite size -/
@[expose] public section
noncomputable section
open Filter Polynomial
open scoped Topology BigOperators
namespace ForsytheKrylov.HermitianTwoContract

def TwoStep : Prop :=
  ∀ (I : Type) [Fintype I] (x : I → ℝ), Function.Injective x → (∀ i, x i ≠ 0) →
    ∀ (y : ℕ → I → ℝ) (p : ℕ → ℝ[X]),
    let E := fun k (q : ℝ[X]) => ∑ i, y k i^2 * q.eval (x i)^2
    (∀ k, ∑ i, y k i^2=1) →
    (∀ k, (p k).eval 0=1 ∧ (p k).natDegree ≤ 2 ∧
      ∀ q : ℝ[X], q.eval 0=1 → q.natDegree ≤ 2 → E k (p k) ≤ E k q) →
    (∀ k, 0 < E k (p k)) →
    (∀ k i, y (k+1) i = (p k).eval (x i) * y k i / Real.sqrt (E k (p k))) →
    ∃ ye yo, Tendsto (fun k => y (2*k)) atTop (𝓝 ye) ∧ Tendsto (fun k => y (2*k+1)) atTop (𝓝 yo)
end ForsytheKrylov.HermitianTwoContract
