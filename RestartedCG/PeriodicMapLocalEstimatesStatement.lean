module

public import RestartedCG.PeriodicEulerBlockEstimatesStatement
public import RestartedCG.ShadowingFixedPointStatement

@[expose] public section


namespace ForsytheCG

/-- The one-step C¹ error bound for shadowing near a periodic orbit. -/
def periodicEulerConsistency {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (G : E → E) (F : ℕ → E → E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀,
    ContDiffOn ℝ 1 (F n) U ∧ ∀ x ∈ U,
      ‖F n x - (x + (n : ℝ)⁻¹ • G x)‖ ≤ C / (n : ℝ) ^ 2 ∧
      ‖fderiv ℝ (F n) x -
        (ContinuousLinearMap.id ℝ E + (n : ℝ)⁻¹ • fderiv ℝ G x)‖ ≤ C / (n : ℝ) ^ 2

/-- The exact discrete period maps have a uniform linearization along
the periodic orbit, a bounded weighted right inverse at each phase,
and state estimates throughout each block. -/
def PeriodicMapLocalEstimates : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (U : Set E) (G : E → E) (γ : ℝ → E) (T : ℝ) (F : ℕ → E → E),
      IsOpen U → ContDiffOn ℝ 3 G U → 0 < T → Function.Periodic γ T →
      (∀ t, γ t ∈ U ∧ HasDerivAt γ (G (γ t)) t) →
      periodicEulerConsistency U G F →
      ∃ (N₀ : ℕ) (ρ r C Q : ℝ), 2 ≤ N₀ ∧
        1 ≤ (N₀ : ℝ) * (Real.exp T - 1) ∧ Real.exp (-T) < ρ ∧ ρ < 1 ∧
        0 < r ∧ 1 ≤ C ∧ 1 ≤ Q ∧ LipschitzWith C.toNNReal γ ∧
        ∀ φ ∈ Set.Icc (0 : ℝ) T,
          ∃ (L : E →L[ℝ] E) (K : RestartedCG.ShadowingSequence E →L[ℝ] RestartedCG.ShadowingSequence E),
            ‖K‖ ≤ Q ∧
            (∀ f j, RestartedCG.shadowingCoordinate ρ (K f) (j + 1) -
              L (RestartedCG.shadowingCoordinate ρ (K f) j) = RestartedCG.shadowingCoordinate ρ f j) ∧
            ∀ N ≥ N₀,
              let b := fun j : ℕ ↦ ⌊(N : ℝ) * Real.exp ((j : ℝ) * T)⌋₊
              ∀ (j : ℕ) (x : E), ‖x - γ φ‖ ≤ r →
                let m := b j
                let l := b (j + 1) - m
                (∀ i ≤ l,
                  let z := indexedComposition F m i x
                  z ∈ U ∧ ‖z - γ (Real.log (((m + i : ℕ) : ℝ) / m) + φ)‖ ≤
                    C * (‖x - γ φ‖ + (m : ℝ)⁻¹)) ∧
                ∃ D : E →L[ℝ] E, HasFDerivAt (indexedComposition F m l) D x ∧
                  ‖D - L‖ ≤ C * (‖x - γ φ‖ + (m : ℝ)⁻¹)

end ForsytheCG
