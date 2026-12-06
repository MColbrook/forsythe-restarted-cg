module

public import RestartedCG.FiniteExteriorWindowsStatement

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

/-- A stable sign change in the interior gap, with simple exterior
factors in every subsequential limit, locates the extreme dual root. -/
def FiveNodeExtremeGapSelection : Prop :=
  ∀ (A : Finset ℝ) (K : ℕ → ℝ[X]) (l r : ℝ) (exteriorRight : Bool),
    l < r →
    (∀ g ∈ A, if exteriorRight then r < g else g < l) →
    (∀ n, IsMonicOfDegree (K n) (A.card + 1)) →
    (∀ᶠ n in atTop, (K n).eval l * (K n).eval r < 0) →
    (∀ φ : ℕ → ℕ, StrictMono φ → ∃ (ψ : ℕ → ℕ) (θ : ℝ),
      StrictMono ψ ∧ θ ∈ Set.Icc l r ∧
      ∀ j, Tendsto (fun n ↦ (K (φ (ψ n))).coeff j) atTop
        (𝓝 ((Lagrange.nodal A id * (X - C θ)).coeff j))) →
    ∃ (N : ℕ) (t : ℕ → Option ↥A → ℝ),
      (∀ n, t n none ∈ Set.Ioo l r ∧ (K (N + n)).IsRoot (t n none) ∧
        ∀ x, (K (N + n)).IsRoot x → if exteriorRight then t n none ≤ x else x ≤ t n none) ∧
      (∀ n, K (N + n) = ∏ i, (X - C (t n i))) ∧
      (∀ g : ↥A, Tendsto (fun n ↦ t n (some g)) atTop (𝓝 (g : ℝ)))

end RestartedCG
