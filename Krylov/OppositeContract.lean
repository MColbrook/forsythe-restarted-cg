module
public import Mathlib
@[expose] public section
noncomputable section
open Filter Polynomial Matrix
open scoped Topology BigOperators MatrixOrder

namespace ForsytheKrylov.OppositeContract
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Pair (n : ℕ) := Space n × Space n
def oper {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) : Pair n →ₗ[ℝ] Pair n :=
  let T := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) R).toLinearMap
  T.prodMap (-T)
def mass {n : ℕ} (v : Pair n) := ‖v.1‖^2+‖v.2‖^2
def unit {n : ℕ} (v : Pair n) := (Real.sqrt (mass v))⁻¹ • v
def run {n : ℕ} (s : ℕ) (R : Matrix (Fin n) (Fin n) ℝ) (r : ℕ → Pair n) : Prop :=
  ∀ k, let S : Set (Pair n) := {w | ∃ c : ℕ → ℝ,
          w = r k + ∑ j ∈ Finset.range s, c j • ((oper R)^(j+1)) (r k)}
       r (k+1) ∈ S ∧ ∀ w ∈ S, mass (r (k+1)) ≤ mass w

/-- On the direct sum of the positive square root of B and its negative,
the equal initial components have equal projections on each pair of
opposite eigenspaces. The order in the counterexample is twice m. -/
def Classification : Prop :=
  (∀ n s : ℕ, 1 ≤ s → s ≤ 7 → ∀ (B : Matrix (Fin n) (Fin n) ℝ), B.PosDef →
    ∀ (u : Space n) (r : ℕ → Pair n), r 0 = (u,u) → run s (B ^ ((2:ℝ)⁻¹)) r →
    (∀ k, (r k).1 = (r k).2) ∧ (s = 1 → ∀ k, r k = (u,u)) ∧
    ((∃ k, r k = 0) ∨ ∀ j : Fin 2, ∃ v, Tendsto (fun k ↦ unit (r (2*k+j.val))) atTop (𝓝 v))) ∧
  (∀ s : ℕ, 8 ≤ s → let m := s/2+4
    ∃ (B : Matrix (Fin m) (Fin m) ℝ) (u : Space m) (r : ℕ → Pair m),
      B.PosDef ∧ r 0 = (u,u) ∧ run s (B ^ ((2:ℝ)⁻¹)) r ∧ (∀ k, (r k).1 = (r k).2) ∧
      (∀ k, r k ≠ 0) ∧ ¬ ∃ v, Tendsto (fun k ↦ unit (r (2*k))) atTop (𝓝 v))

end ForsytheKrylov.OppositeContract
