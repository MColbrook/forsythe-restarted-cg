module

public import ProofProject.GeneralSquaredWeightFirstJet

@[expose] public section


open Filter Polynomial ProofProject
open scoped Topology

namespace RestartedCG

/-- The squared two-restart multiplier on every fixed spectral node
has the limit determined by the two parity polynomials and common energy. -/
def CanonicalMultiplierLimits.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] (s : ℕ) (lam : ι → ℝ) (w : ℕ → ι → ℝ)
    (Pe Po : ℝ[X]) (h : ℝ),
    let T := generalMonicSquaredWeightMap s lam
    let H := canonicalMonicEnergy s lam
    let P := canonicalMonicPolynomial s lam
    let a := fun n i ↦
      ((P (w (2 * n))).eval (lam i) * (P (w (2 * n + 1))).eval (lam i)) ^ 2 /
        (H (w (2 * n)) * H (w (2 * n + 1)))
    0 < h → Pe.natDegree ≤ s → Po.natDegree ≤ s →
    (∀ n, w (n + 1) = T (w n)) →
    Tendsto (fun n ↦ H (w n)) atTop (𝓝 h) →
    (∀ j, Tendsto (fun n ↦ (P (w (2 * n))).coeff j) atTop (𝓝 (Pe.coeff j))) →
    (∀ j, Tendsto (fun n ↦ (P (w (2 * n + 1))).coeff j) atTop (𝓝 (Po.coeff j))) →
    (∀ n i, w (2 * (n + 1)) i = w (2 * n) i * a n i) ∧
    (∀ i, Tendsto (fun n ↦ a n i) atTop (𝓝 ((Pe.eval (lam i) * Po.eval (lam i)) ^ 2 / (h * h))))

end RestartedCG
