module

public import RestartedCG.CanonicalZeroExtensionStatement

@[expose] public section


open Filter Polynomial ProofProject
open scoped BigOperators Topology

namespace RestartedCG

/-- Transfer the parity subsequential limits and the coefficient limits
from a full canonical weight orbit to an asymptotically close sequence of
weights on a retained face. The odd weights are the canonical one-step
images of the even weights on that face. -/
def CanonicalParityTransfer.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (S : Finset ι) (s : ℕ)
    (lam : ι → ℝ) (w : ℕ → ι → ℝ) (v : ℕ → ↥S → ℝ) (Pe Po : ℝ[X]),
    0 < s → Function.Injective lam → (∀ i, 0 < lam i) →
    (∀ n i, 0 ≤ w n i) → (∀ n, (∑ i, w n i) = 1) →
    let T := generalSquaredWeightMap s lam
    let mu := fun i : ↥S ↦ lam i
    let T' := generalSquaredWeightMap s mu
    let E := extendWeightsByZero S
    (∀ n, w (n + 1) = T (w n)) →
    (∀ (p : ι → ℝ) (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun n ↦ w (2 * φ n)) atTop (𝓝 p) →
      (∃ e : Fin (s + 1) ↪ ι, ∀ j, 0 < p (e j)) ∧
      (∃ e : Fin (s + 1) ↪ ι, ∀ j, 0 < T p (e j))) →
    Tendsto (fun n ↦ dist (E (v n)) (w (2 * n))) atTop (𝓝 0) →
    (∀ j, Tendsto (fun n ↦ (canonicalMonicPolynomial s lam (w (2 * n))).coeff j)
      atTop (𝓝 (Pe.coeff j))) →
    (∀ j, Tendsto (fun n ↦ (canonicalMonicPolynomial s lam (w (2 * n + 1))).coeff j)
      atTop (𝓝 (Po.coeff j))) →
    (∀ (p : ι → ℝ) (φ : ℕ → ℕ), StrictMono φ →
      (Tendsto (fun n ↦ w (2 * φ n)) atTop (𝓝 p) ↔
       Tendsto (fun n ↦ E (v (φ n))) atTop (𝓝 p)) ∧
      (Tendsto (fun n ↦ w (2 * φ n + 1)) atTop (𝓝 p) ↔
       Tendsto (fun n ↦ E (T' (v (φ n)))) atTop (𝓝 p))) ∧
    (∀ j, Tendsto (fun n ↦ (canonicalMonicPolynomial s mu (v n)).coeff j)
      atTop (𝓝 (Pe.coeff j))) ∧
    (∀ j, Tendsto (fun n ↦ (canonicalMonicPolynomial s mu (T' (v n))).coeff j)
      atTop (𝓝 (Po.coeff j)))

end RestartedCG
