module
public import Mathlib

/-! Exact one-step minimum residual iteration with real spectral nodes. -/
@[expose] public section
noncomputable section
open Polynomial Filter Topology
open scoped BigOperators

namespace ForsytheKrylov.HermitianOneContract

def OneStep : Prop :=
  ∀ (ι : Type) [Fintype ι] (x : ι → ℝ) (_ : Function.Injective x) (_ : ∀ i, x i ≠ 0)
    (y : ℕ → ι → ℝ) (p : ℕ → ℝ[X]),
    let mass := fun k (q : ℝ[X]) => ∑ i, y k i ^ 2 * q.eval (x i) ^ 2
    let S := {t : ℝ | ∃ i, x i = t ∧ ∀ k, 0 < (y k i)^2}
    let active := fun v : ι → ℝ => (Finset.univ.filter (fun i => 0 < (v i)^2)).image x
    (∀ k, ∑ i, y k i^2 = 1) →
    (∀ k, (p k).eval 0 = 1 ∧ (p k).natDegree ≤ 1 ∧
      ∀ q : ℝ[X], q.eval 0 = 1 → q.natDegree ≤ 1 → mass k (p k) ≤ mass k q) →
    (∀ k, 0 < mass k (p k)) →
    (∀ k i, y (k+1) i = (p k).eval (x i)*y k i / Real.sqrt (mass k (p k))) →
    ∃ ye yo, Tendsto (fun k => y (2*k)) atTop (𝓝 ye) ∧
      Tendsto (fun k => y (2*k+1)) atTop (𝓝 yo) ∧
      ((∃ K, ∀ k ≥ K, y k = y K ∧ p k = 1) ∨
        ∃ ρ a b : ℝ, 0 < ρ ∧ ρ < 1 ∧ Tendsto (fun k => Real.sqrt (mass k (p k))) atTop (𝓝 ρ) ∧
          a < b ∧ a ∈ S ∧ b ∈ S ∧ active ye = {a,b} ∧ active yo = {a,b} ∧
          (((∃ t ∈ S, t < 0) ∧ (∃ u ∈ S, 0 < u)) →
            a < 0 ∧ 0 < b ∧ (∀ t ∈ S, t < 0 → t ≤ a) ∧ (∀ t ∈ S, 0 < t → b ≤ t)))

end ForsytheKrylov.HermitianOneContract
