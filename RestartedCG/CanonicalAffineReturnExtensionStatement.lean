module

public import RestartedCG.FiniteAffineWeightChartStatement
public import RestartedCG.SupportedWeightReturnStatement

@[expose] public section


open Set ProofProject
open scoped BigOperators NNReal

namespace RestartedCG

/-- A globally Lipschitz map in affine unit-mass coordinates agrees
with the exact canonical two-restart map near the regular compact limit set. -/
def CanonicalAffineReturnExtension.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (s : ℕ) (lam : ι → ℝ) (p : ι)
    (K : Set ({i : ι // i ≠ p} → ℝ)),
    0 < s → Function.Injective lam → (∀ i, 0 < lam i) → IsCompact K →
    let W := reconstructUnitWeights p
    let D := weightCoordinatesWithout p
    let T := generalSquaredWeightMap s lam
    (∀ v ∈ K, (∀ i, 0 ≤ W v i) ∧
      (∃ e : Fin (s + 1) ↪ ι, ∀ j, 0 < W v (e j)) ∧
      (∃ e : Fin (s + 1) ↪ ι, ∀ j, 0 < T (W v) (e j))) →
    let G := D ∘ T ∘ T ∘ W
    ∃ (U : Set ({i : ι // i ≠ p} → ℝ)) (L : NNReal) (F : ({i : ι // i ≠ p} → ℝ) →
        ({i : ι // i ≠ p} → ℝ)),
      IsOpen U ∧ K ⊆ U ∧ LipschitzWith L F ∧ EqOn G F U ∧
      (∀ v ∈ U, W (F v) = T (T (W v))) ∧
      (∀ v ∈ K, AnalyticAt ℝ G v)

end RestartedCG
