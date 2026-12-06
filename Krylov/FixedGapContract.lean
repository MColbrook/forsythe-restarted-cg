module
public import RestartedCG.FiniteDualInterpolationStatement

@[expose] public section
noncomputable section
namespace ForsytheKrylov.FixedGapContract
open Filter Polynomial
open scoped Topology

def energy (X : Finset ℝ) (w : ℝ → ℝ) (P : ℝ[X]) := ∑ x ∈ X, w x * (P.eval x)^2

/-- The dual monic polynomial in its finite interpolation formula. -/
def dual (X : Finset ℝ) (w : ℝ → ℝ) (P : ℝ[X]) :=
  RestartedCG.weightedNodalInterpolant X id (fun x ↦ w x * P.eval x / energy X w P)

/-- At a node in E₊, the product of the limiting even and odd primal polynomials equals h. -/
def positiveLevel (H : ℕ → ℝ) (P : ℕ → ℝ[X]) (b : ℝ) : Prop :=
  ∃ (h : ℝ) (Pe Po : ℝ[X]), 0 < h ∧ Tendsto H atTop (𝓝 h) ∧
    (∀ x, Tendsto (fun n ↦ (P (2*n)).eval x) atTop (𝓝 (Pe.eval x))) ∧
    (∀ x, Tendsto (fun n ↦ (P (2*n+1)).eval x) atTop (𝓝 (Po.eval x))) ∧
    (Pe*Po).eval b = h

/-- The extreme dual root in an eventual fixed gap, for arbitrary dual degree. -/
def FixedGap : Prop :=
  ∀ (X : Finset ℝ) (s : ℕ) (w : ℕ → ℝ → ℝ) (P : ℕ → ℝ[X]), 1 ≤ s → s < X.card →
    (∀ k x, x ∈ X → 0 < w k x) → (∀ k, ∑ x ∈ X, w k x = 1) →
    (∀ k, (P k).Monic ∧ (P k).natDegree = s) →
    (∀ k (f : ℝ[X]), f.degree < s → ∑ x ∈ X, w k x * (P k).eval x * f.eval x = 0) →
    (∀ k x, x ∈ X → w (k+1) x = w k x * (P k).eval x ^ 2 / energy X (w k) (P k)) →
    let K := fun k ↦ dual X (w k) (P k)
    ∀ (l r : ℝ) (right : Bool) (a : ℕ → ℝ),
      l ∈ X → r ∈ X → (∀ x ∈ X, x ≤ l ∨ r ≤ x) →
      (∀ᶠ k in atTop, a k ∈ Set.Ioo l r ∧ (K k).IsRoot (a k) ∧
        ∀ x, (K k).IsRoot x → if right then x ≤ a k else a k ≤ x) →
      positiveLevel (fun k ↦ energy X (w k) (P k)) P (if right then r else l) →
      (∃ N : ℕ, if right then Antitone (fun k ↦ a (k+N)) else Monotone (fun k ↦ a (k+N))) ∧
      ∃ L : ℝ, (if right then L < r else l < L) ∧ Tendsto a atTop (𝓝 L)

end ForsytheKrylov.FixedGapContract
