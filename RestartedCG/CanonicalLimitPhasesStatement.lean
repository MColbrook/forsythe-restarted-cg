module

public import RestartedCG.SupportedWeightReturnStatement

@[expose] public section


open Filter Polynomial ProofProject
open scoped BigOperators Topology

namespace RestartedCG

/-- The common energy and parity polynomials of a canonical orbit agree
with the canonical quantities at both phases of every even cluster point. -/
def CanonicalLimitPhases.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] (s : ℕ) (lam : ι → ℝ) (w : ℕ → ι → ℝ)
    (Pe Po : ℝ[X]) (h : ℝ),
    let T := generalMonicSquaredWeightMap s lam
    let H := canonicalMonicEnergy s lam
    let P := canonicalMonicPolynomial s lam
    0 < s → Function.Injective lam → (∀ i, 0 < lam i) →
    (∀ n i, 0 ≤ w n i) → (∀ n, (∑ i, w n i) = 1) →
    (∀ n, w (n + 1) = T (w n)) →
    (∀ p (φ : ℕ → ℕ), StrictMono φ → Tendsto (w ∘ φ) atTop (𝓝 p) →
      ∃ e : Fin (s + 1) ↪ ι, ∀ j, 0 < p (e j)) →
    Tendsto (fun n ↦ H (w n)) atTop (𝓝 h) →
    (∀ j, Tendsto (fun n ↦ (P (w (2 * n))).coeff j) atTop (𝓝 (Pe.coeff j))) →
    (∀ j, Tendsto (fun n ↦ (P (w (2 * n + 1))).coeff j) atTop (𝓝 (Po.coeff j))) →
    ∀ p (φ : ℕ → ℕ), StrictMono φ → Tendsto (fun n ↦ w (2 * φ n)) atTop (𝓝 p) →
      SupportedWeightPhaseRegularity s lam p ∧ SupportedWeightPhaseRegularity s lam (T p) ∧
      Tendsto (fun n ↦ w (2 * φ n + 1)) atTop (𝓝 (T p)) ∧
      P p = Pe ∧ P (T p) = Po ∧ H p = h ∧ H (T p) = h

end RestartedCG
