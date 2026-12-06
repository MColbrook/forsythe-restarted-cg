module

public import RestartedCG.CanonicalZeroExtensionStatement
public import RestartedCG.FiniteAffineWeightChartStatement

@[expose] public section


open Filter Set ProofProject
open scoped BigOperators Topology

namespace RestartedCG

/-- Renormalising a canonical full two-restart orbit on a retained face
produces a geometric defect for the actual canonical affine return.
The two full phases are regular at the compact set approached by the orbit. -/
def CanonicalRestrictionDefect.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (S : Finset ι) (p : ↥S) (s : ℕ)
    (lam : ι → ℝ) (w : ℕ → ι → ℝ) (K : Set (ι → ℝ)) (C θ : ℝ),
    0 ≤ C → 0 < θ → θ < 1 →
    let T := generalMonicSquaredWeightMap s lam
    let H := canonicalMonicEnergy s lam
    let mu := fun i : ↥S ↦ lam i
    let T' := generalMonicSquaredWeightMap s mu
    let W := reconstructUnitWeights p
    let D := weightCoordinatesWithout p
    let G := D ∘ T' ∘ T' ∘ W
    let m := fun n ↦ ∑ i ∈ S, w n i
    let r := fun n (i : ↥S) ↦ w n i / m n
    (∀ n i, 0 ≤ w n i) → (∀ n, (∑ i, w n i) = 1) →
    (∀ n, w (n + 1) = T (T (w n))) →
    (∀ n, 0 < m n ∧ 1 - m n ≤ C * θ ^ n) →
    IsCompact K → (∀ U, IsOpen U → K ⊆ U → ∀ᶠ n in atTop, w n ∈ U) →
    (∀ z ∈ K, (finiteMomentGram s lam z).det ≠ 0 ∧
      (finiteMomentGram s lam (T z)).det ≠ 0 ∧ H z ≠ 0 ∧ H (T z) ≠ 0) →
    (∀ n, W (D (r n)) = r n) ∧
    ∃ (N : ℕ) (B : ℝ), 0 ≤ B ∧
      ∀ n, dist (G (D (r (N + n)))) (D (r (N + n + 1))) ≤ B * θ ^ n

end RestartedCG
