module

public import RestartedCG.CanonicalZeroExtensionStatement

@[expose] public section


open Filter
open scoped BigOperators Topology

namespace RestartedCG

/-- A restriction that loses geometrically decaying mass retains the
ratio-one property on its positive retained coordinates. -/
def RestrictionRetainsRatioOne.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (S : Finset ι) (w : ℕ → ι → ℝ)
    (C θ : ℝ),
    0 ≤ C → 0 ≤ θ → θ < 1 → (∀ n i, 0 ≤ w n i) → (∀ n, (∑ i, w n i) = 1) →
    let m := fun n ↦ ∑ i ∈ S, w n i
    (∀ n, 0 < m n ∧ 1 - m n ≤ C * θ ^ n) →
    (∀ n i, i ∈ S → 0 < w n i) →
    (∀ i ∈ S, Tendsto (fun n ↦ w (n + 1) i / w n i) atTop (𝓝 1)) →
    (∀ i : ↥S, Tendsto (fun n ↦ (w (n + 1) i / m (n + 1)) / (w n i / m n)) atTop (𝓝 1))

/-- Asymptotic tracking on the retained normalized face lifts to tracking
of the original full probability vectors when omitted mass tends to zero. -/
def RestrictionClosenessExtends.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (w : ℕ → ι → ℝ) (v : ℕ → ↥S → ℝ) (C θ : ℝ),
    0 ≤ C → 0 ≤ θ → θ < 1 → (∀ n i, 0 ≤ w n i) → (∀ n, (∑ i, w n i) = 1) →
    let m := fun n ↦ ∑ i ∈ S, w n i
    (∀ n, 0 < m n ∧ 1 - m n ≤ C * θ ^ n) →
    Tendsto (fun n ↦ dist (v n) (fun i : ↥S ↦ w n i / m n)) atTop (𝓝 0) →
    Tendsto (fun n ↦ dist (extendWeightsByZero S (v n)) (w n)) atTop (𝓝 0)

end RestartedCG
