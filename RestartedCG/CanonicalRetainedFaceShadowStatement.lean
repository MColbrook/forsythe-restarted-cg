module

public import RestartedCG.CanonicalZeroExtensionStatement
public import RestartedCG.FiniteAffineWeightChartStatement

@[expose] public section


open Filter Set Polynomial ProofProject
open scoped BigOperators Topology

namespace RestartedCG

/-- The shadow on the retained face is an exact orbit of the canonical
monic two-restart map. The limit-set data specify the core product and
the neutral outside coordinates. -/
def CanonicalRetainedFaceShadow : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (J : Finset ι) (p : ↥J)
    (s : ℕ) (lam : ι → ℝ)
    (x : ℕ → {i : ι // i ≠ (p : ι)} → ℝ)
    (K : Set ({i : ι // i ≠ (p : ι)} → ℝ)) (C θ : ℝ),
    Nonempty {i : ι // i ≠ (p : ι)} →
    let W := reconstructUnitWeights (p : ι)
    let T := generalMonicSquaredWeightMap s lam
    let H := canonicalMonicEnergy s lam
    let P := canonicalMonicPolynomial s lam
    let G := weightCoordinatesWithout (p : ι) ∘ T ∘ T ∘ W
    IsCompact K → (∀ U, IsOpen U → K ⊆ U → ∀ᶠ n in atTop, x n ∈ U) →
    (∀ u ∈ K,
      (∀ i ∉ J, W u i = 0) ∧
      (finiteMomentGram s lam (W u)).det ≠ 0 ∧
      (finiteMomentGram s lam (T (W u))).det ≠ 0 ∧
      0 < H (W u) ∧ H (T (W u)) = H (W u) ∧
      (∀ i ∈ J, (P (W u)).eval (lam i) * (P (T (W u))).eval (lam i) = H (T (W u))) ∧
      (∀ i ∉ J, ((P (W u)).eval (lam i) * (P (T (W u))).eval (lam i)) ^ 2 =
        H (W u) * H (T (W u)))) →
    (∀ n i, 0 < W (x n) i) →
    (∀ i, Tendsto (fun n ↦ W (x (n + 1)) i / W (x n) i) atTop (𝓝 1)) →
    0 ≤ C → 0 < θ → θ < 1 →
    (∀ n, dist (G (x n)) (x (n + 1)) ≤ C * θ ^ n) →
    ∃ (v : ℕ → ι → ℝ) (N : ℕ) (B : ℝ), 0 ≤ B ∧
      (∀ n, v (n + 1) = T (T (v n))) ∧
      (∀ n, (∑ i, v n i) = 1 ∧ (∑ i, T (v n) i) = 1 ∧
        ∀ i, 0 < v n i ∧ 0 < T (v n) i) ∧
      (∀ n, dist (v n) (W (x (N + n))) ≤ B * θ ^ n)

end RestartedCG
