module

public import RestartedCG.ExteriorDualSignWindowsStatement

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

/-- The two middle gap roots are isolated for the whole tail.
The other roots can be chosen one per exterior node, and approach
those nodes. Adjacent increments of both middle roots tend to zero. -/
def SixNodeWindowRootOrbit : Prop :=
  ∀ (A : Finset ℝ) (p : ℕ → ℝ[X]) (a b c d : ℝ) (l r : ℝ → ℝ),
    let I := Fin 2 ⊕ ↥A
    let L : I → ℝ := Sum.elim (fun i ↦ if i = 0 then a else c) (fun g ↦ l g)
    let U : I → ℝ := Sum.elim (fun i ↦ if i = 0 then b else d) (fun g ↦ r g)
    a < b → b < c → c < d →
    (∀ n, IsMonicOfDegree (p n) (A.card + 2)) →
    (∀ g ∈ A, l g < g ∧ g < r g) →
    (∀ g ∈ A, ∀ q ∈ A, q ≠ g → q < l g ∨ r g < q) →
    (∀ g ∈ A, (r g < a ∨ b < l g) ∧ (r g < c ∨ d < l g)) →
    Pairwise (fun i j ↦ Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) →
    (∀ᶠ n in atTop, (p n).eval a * (p n).eval b < 0 ∧ (p n).eval c * (p n).eval d < 0) →
    (∀ φ : ℕ → ℕ, StrictMono φ → ∃ (ψ : ℕ → ℕ) (ρ σ : ℝ),
      let Q := Lagrange.nodal A id * (X - C ρ) * (X - C σ)
      StrictMono ψ ∧ ρ ∈ Set.Icc a b ∧ σ ∈ Set.Icc c d ∧
      (∀ j, Tendsto (fun n ↦ (p (φ (ψ n))).coeff j) atTop (𝓝 (Q.coeff j))) ∧
      (∀ j, Tendsto (fun n ↦ (p (φ (ψ n) + 1)).coeff j) atTop (𝓝 (Q.coeff j)))) →
    ∃ (N : ℕ) (t : ℕ → I → ℝ),
      (∀ n i, t n i ∈ Set.Ioo (L i) (U i) ∧ (p (N + n)).IsRoot (t n i)) ∧
      (∀ n, p (N + n) = ∏ i, (X - C (t n i))) ∧
      (∀ n i x, x ∈ Set.Ioo (L i) (U i) → ((p (N + n)).IsRoot x ↔ x = t n i)) ∧
      (∀ g : ↥A, Tendsto (fun n ↦ t n (Sum.inr g)) atTop (𝓝 (g : ℝ))) ∧
      (∀ i : Fin 2, Tendsto (fun n ↦ t (n + 1) (Sum.inl i) - t n (Sum.inl i)) atTop (𝓝 0))

end RestartedCG
