module

public import RestartedCG.CanonicalZeroExtensionStatement

@[expose] public section


open Filter Set Polynomial ProofProject
open scoped BigOperators Topology

namespace RestartedCG

/-- Apply the restricted-face shadow to the nonterminating canonical
orbit and its parity polynomial limits. The retained spectral set
contains only product values of modulus the common positive energy. -/
def CanonicalSpectralRestrictionShadow : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset ι) (p : ↥S) (s : ℕ)
    (lam : ι → ℝ) (w : ℕ → ι → ℝ) (Pe Po : ℝ[X]) (h C θ : ℝ),
    Nonempty {i : ↥S // i ≠ p} →
    let T := generalMonicSquaredWeightMap s lam
    let H := canonicalMonicEnergy s lam
    let P := canonicalMonicPolynomial s lam
    let q := fun i ↦ Pe.eval (lam i) * Po.eval (lam i)
    let mu := fun i : ↥S ↦ lam i
    let T' := generalMonicSquaredWeightMap s mu
    let m := fun n ↦ ∑ i ∈ S, w (2 * n) i
    let r := fun n (i : ↥S) ↦ w (2 * n) i / m n
    0 < s → Function.Injective lam → (∀ i, 0 < lam i) → 0 < h → 0 ≤ C → 0 < θ → θ < 1 →
    (∀ n i, 0 ≤ w n i) → (∀ n, (∑ i, w n i) = 1) →
    (∀ n, w (n + 1) = T (w n)) →
    (∀ a (φ : ℕ → ℕ), StrictMono φ → Tendsto (w ∘ φ) atTop (𝓝 a) →
      ∃ e : Fin (s + 1) ↪ ι, ∀ j, 0 < a (e j)) →
    Tendsto (fun n ↦ H (w n)) atTop (𝓝 h) →
    (∀ j, Tendsto (fun n ↦ (P (w (2 * n))).coeff j) atTop (𝓝 (Pe.coeff j))) →
    (∀ j, Tendsto (fun n ↦ (P (w (2 * n + 1))).coeff j) atTop (𝓝 (Po.coeff j))) →
    (∀ a (φ : ℕ → ℕ), StrictMono φ → Tendsto (fun n ↦ w (2 * φ n)) atTop (𝓝 a) →
      ∀ i, 0 < a i → q i = h) →
    (∀ i ∈ S, q i ^ 2 = h ^ 2) → q p = h →
    (∀ n i, i ∈ S → 0 < w (2 * n) i) →
    (∀ i ∈ S, Tendsto (fun n ↦ w (2 * (n + 1)) i / w (2 * n) i) atTop (𝓝 1)) →
    (∀ n, 0 < m n ∧ 1 - m n ≤ C * θ ^ n) →
    ∃ (v : ℕ → ↥S → ℝ) (N : ℕ) (B : ℝ), 0 ≤ B ∧
      (∀ n, v (n + 1) = T' (T' (v n))) ∧
      (∀ n, (∑ i, v n i) = 1 ∧ (∑ i, T' (v n) i) = 1 ∧
        ∀ i, 0 < v n i ∧ 0 < T' (v n) i) ∧
      (∀ n, dist (v n) (r (N + n)) ≤ B * θ ^ n) ∧
      Tendsto (fun n ↦ dist (extendWeightsByZero S (v n)) (w (2 * (N + n)))) atTop (𝓝 0)

end RestartedCG
