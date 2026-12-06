module

public import RestartedCG.PeriodicOrbitTubeStatement
public import RestartedCG.TimeIndexedOrbitStatement

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

/-- The sum of the time increments in a finite prefix of one period block. -/
def eulerBlockTime (h : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, h i

/-- Finite-step comparison with the periodic state and its variational
solution. The estimates retain the initial displacement and the
maximum step size separately. -/
def PeriodicEulerBlockEstimates : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
    ∀ (U : Set E) (G : E → E) (γ : ℝ → E) (r M : ℝ),
      IsOpen U → 1 ≤ M → PeriodicOrbitTubeData U G γ r M →
      ∀ (F : ℕ → E → E) (V : ℝ → E →L[ℝ] E) (h : ℕ → ℝ) (n : ℕ)
        (φ H R C B J : ℝ),
        0 ≤ H → 0 ≤ R → R ≤ 1 → 0 ≤ C → 0 ≤ B → 0 ≤ J →
        (∀ i < n, 0 ≤ h i ∧ h i ≤ R) → eulerBlockTime h n ≤ H →
        V 0 = 1 → (∀ t ∈ Set.Icc (0 : ℝ) H, ‖V t‖ ≤ B) →
        (∀ i < n,
          ‖V (eulerBlockTime h (i + 1)) -
            (1 + h i • fderiv ℝ G (γ (φ + eulerBlockTime h i))) * V (eulerBlockTime h i)‖
            ≤ J * (h i) ^ 2) →
        (∀ i < n, ContDiffOn ℝ 1 (F i) U ∧
          ∀ z ∈ Metric.closedBall (γ (φ + eulerBlockTime h i)) r,
            ‖F i z - (z + h i • G z)‖ ≤ C * (h i) ^ 2 ∧
            ‖fderiv ℝ (F i) z - (1 + h i • fderiv ℝ G z)‖ ≤ C * (h i) ^ 2) →
        ∀ (x : E) (a : ℝ), 0 ≤ a → ‖x - γ φ‖ ≤ a →
          let dmax := (a + (C + M ^ 2) * R * H) * Real.exp (M * H)
          dmax ≤ r →
          (∀ i ≤ n, let z := indexedComposition F 0 i x
            z ∈ U ∧ ‖z - γ (φ + eulerBlockTime h i)‖ ≤ dmax) ∧
          ∃ D : E →L[ℝ] E, HasFDerivAt (indexedComposition F 0 n) D x ∧
            ‖D - V (eulerBlockTime h n)‖ ≤
              (M * B * dmax + (C * B + J) * R) * H * Real.exp ((M + C) * H)

end ForsytheCG
