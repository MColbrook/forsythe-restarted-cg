module

public import RestartedCG.CanonicalPersistentRestrictionShadowStatement

@[expose] public section


open Filter Set Polynomial ProofProject
open scoped BigOperators Topology

namespace RestartedCG

/-- Restriction to the persistent nodes of modulus h, with an exact
positive restarted orbit on the retained face, the same parity limit
sets after zero extension, and the same limiting polynomials. -/
def CanonicalSupportRestriction : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset ι) (p : ↥S) (s : ℕ)
    (lam : ι → ℝ) (w : ℕ → ι → ℝ) (Pe Po : ℝ[X]) (h : ℝ),
    Nonempty {i : ↥S // i ≠ p} →
    let T := generalMonicSquaredWeightMap s lam
    let H := canonicalMonicEnergy s lam
    let P := canonicalMonicPolynomial s lam
    let q := fun i ↦ Pe.eval (lam i) * Po.eval (lam i)
    let mu := fun i : ↥S ↦ lam i
    let T' := generalMonicSquaredWeightMap s mu
    let m := fun n ↦ ∑ i ∈ S, w (2 * n) i
    let r := fun n (i : ↥S) ↦ w (2 * n) i / m n
    0 < s → Function.Injective lam → (∀ i, 0 < lam i) → 0 < h → Pe.natDegree ≤ s → Po.natDegree ≤ s →
    (∀ n i, 0 ≤ w n i) → (∀ n, (∑ i, w n i) = 1) →
    (∀ n, w (n + 1) = T (w n)) →
    (∀ n, ∃ e : Fin (s + 1) ↪ ι, ∀ j, 0 < w n (e j)) →
    (∀ a (φ : ℕ → ℕ), StrictMono φ → Tendsto (w ∘ φ) atTop (𝓝 a) →
      ∃ e : Fin (s + 1) ↪ ι, ∀ j, 0 < a (e j)) →
    Tendsto (fun n ↦ H (w n)) atTop (𝓝 h) →
    (∀ j, Tendsto (fun n ↦ (P (w (2 * n))).coeff j) atTop (𝓝 (Pe.coeff j))) →
    (∀ j, Tendsto (fun n ↦ (P (w (2 * n + 1))).coeff j) atTop (𝓝 (Po.coeff j))) →
    (∀ a (φ : ℕ → ℕ), StrictMono φ → Tendsto (fun n ↦ w (2 * φ n)) atTop (𝓝 a) →
      ∀ i, 0 < a i → q i = h) →
    (∀ i ∈ S, q i ^ 2 = h ^ 2) → q p = h →
    (∀ n i, i ∈ S → 0 < w (2 * n) i) →
    (∀ i ∉ S, (∀ᶠ n in atTop, w (2 * n) i = 0) ∨
      ((∀ n, 0 < w (2 * n) i) ∧ q i ^ 2 ≠ h ^ 2)) →
    ∃ (v : ℕ → ↥S → ℝ) (N : ℕ) (B θ : ℝ), 0 ≤ B ∧ 0 < θ ∧ θ < 1 ∧
      (∀ n, v (n + 1) = T' (T' (v n))) ∧
      (∀ n, (∑ i, v n i) = 1 ∧ (∑ i, T' (v n) i) = 1 ∧
        ∀ i, 0 < v n i ∧ 0 < T' (v n) i) ∧
      (∀ n, dist (v n) (r (N + n)) ≤ B * θ ^ n) ∧
      Tendsto (fun n ↦ dist (extendWeightsByZero S (v n)) (w (2 * (N + n)))) atTop (𝓝 0) ∧
      (∀ a : ι → ℝ,
        ((∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n ↦ w (2 * φ n)) atTop (𝓝 a)) ↔
         (∃ φ : ℕ → ℕ, StrictMono φ ∧
           Tendsto (fun n ↦ extendWeightsByZero S (v (φ n))) atTop (𝓝 a))) ∧
        ((∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n ↦ w (2 * φ n + 1)) atTop (𝓝 a)) ↔
         (∃ φ : ℕ → ℕ, StrictMono φ ∧
           Tendsto (fun n ↦ extendWeightsByZero S (T' (v (φ n)))) atTop (𝓝 a)))) ∧
      (∀ j, Tendsto (fun n ↦ (canonicalMonicPolynomial s mu (v n)).coeff j)
        atTop (𝓝 (Pe.coeff j))) ∧
      (∀ j, Tendsto (fun n ↦ (canonicalMonicPolynomial s mu (T' (v n))).coeff j)
        atTop (𝓝 (Po.coeff j)))

end RestartedCG
