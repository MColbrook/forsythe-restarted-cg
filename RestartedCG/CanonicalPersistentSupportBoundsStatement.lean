module

public import ProofProject.GeneralSquaredWeightFirstJet

@[expose] public section


open Filter Polynomial ProofProject
open scoped BigOperators Topology

namespace RestartedCG

/-- The retained weights have ratio one and the omitted mass is geometric
when the retained product values are exactly the persistent values of
modulus h. A positive limiting mass can occur only where the product is h. -/
def CanonicalPersistentSupportBounds.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (S : Finset ι) (s : ℕ)
    (lam : ι → ℝ) (w : ℕ → ι → ℝ) (Pe Po : ℝ[X]) (h : ℝ),
    let T := generalMonicSquaredWeightMap s lam
    let H := canonicalMonicEnergy s lam
    let P := canonicalMonicPolynomial s lam
    let q := fun i ↦ Pe.eval (lam i) * Po.eval (lam i)
    0 < h → Pe.natDegree ≤ s → Po.natDegree ≤ s →
    (∀ n i, 0 ≤ w n i) → (∀ n, (∑ i, w n i) = 1) →
    (∀ n, w (n + 1) = T (w n)) →
    Tendsto (fun n ↦ H (w n)) atTop (𝓝 h) →
    (∀ j, Tendsto (fun n ↦ (P (w (2 * n))).coeff j) atTop (𝓝 (Pe.coeff j))) →
    (∀ j, Tendsto (fun n ↦ (P (w (2 * n + 1))).coeff j) atTop (𝓝 (Po.coeff j))) →
    (∀ a (φ : ℕ → ℕ), StrictMono φ → Tendsto (fun n ↦ w (2 * φ n)) atTop (𝓝 a) →
      ∀ i, 0 < a i → q i = h) →
    (∀ i ∈ S, q i ^ 2 = h ^ 2) → (∀ n i, i ∈ S → 0 < w (2 * n) i) →
    (∀ i ∉ S, (∀ᶠ n in atTop, w (2 * n) i = 0) ∨
      ((∀ n, 0 < w (2 * n) i) ∧ q i ^ 2 ≠ h ^ 2)) →
    (∀ i ∈ S, Tendsto (fun n ↦ w (2 * (n + 1)) i / w (2 * n) i) atTop (𝓝 1)) ∧
    (∃ (N : ℕ) (C θ : ℝ), 0 ≤ C ∧ 0 < θ ∧ θ < 1 ∧
      ∀ n, 0 ≤ 1 - (∑ i ∈ S, w (2 * (N + n)) i) ∧
        1 - (∑ i ∈ S, w (2 * (N + n)) i) ≤ C * θ ^ n) ∧
    (∀ u (φ : ℕ → ℕ), StrictMono φ → Tendsto (fun n ↦ w (2 * φ n)) atTop (𝓝 u) →
      ∀ i, 0 < u i → i ∈ S)

end RestartedCG
