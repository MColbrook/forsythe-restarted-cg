module

public import RestartedCG.LogarithmicWeightShadowStatement

@[expose] public section

namespace KrylovTheorems

open Set Filter ProofProject RestartedCG
open scoped Topology

/-- Subsequential limits of a single real-valued observable. -/
def coreWeightLimitSet (w : ℕ → ℝ) : Set ℝ :=
  {x | ∃ j : ℕ → ℕ, StrictMono j ∧ Tendsto (w ∘ j) atTop (𝓝 x)}

def CoreWeightProfileIntervals : Prop :=
  ∀ (s : ℕ), 4 ≤ s →
    ∃ (configuration : TwoRestartRealizedRegularHopfConfiguration s)
      (p : SpectralNonconstantCenteredPeriodicProfile configuration.regular.source)
      (orbit : LogarithmicWeightOrbit p), SignedCGShadowRealization orbit ∧
      0 < p.orbitTimeScale ∧
      (∀ g : Fin 2, Tendsto (fun k ↦ orbit.weight k (Fin.natAdd (s+2) g)) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ generalSquaredWeightMap s (configuration.regular.source.spectrumAt p.orbitParameter)
          (orbit.weight k) (Fin.natAdd (s+2) g)) atTop (𝓝 0)) ∧ ∀ i : Fin (s+2),
        coreWeightLimitSet (fun k ↦ orbit.weight k (spectralCoreSpectrumIndex i)) =
          range (p.phasePPhysicalWeightProfile i) ∧
        ∃ lo hi : ℝ, lo < hi ∧ range (p.phasePPhysicalWeightProfile i) = Icc lo hi

def CoreWeightIntervals : Prop :=
  ∀ (s : ℕ), 4 ≤ s →
    ∃ (pNodes : Fin (s+4) → ℝ) (b : RealVector (s+4)) (x : ℕ → RealVector (s+4)),
      Function.Injective pNodes ∧ (∀ j, 0 < pNodes j) ∧
      IsRestartedCGTrajectory s (Matrix.diagonal pNodes) b 0 x ∧
      NeverTerminates (Matrix.diagonal pNodes) b x ∧
      (∀ g : Fin 2,
        Tendsto (fun k ↦ spectralWeight (normalizedResidual (Matrix.diagonal pNodes) b (x (2*k)))
          (Fin.natAdd (s+2) g)) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ spectralWeight (normalizedResidual (Matrix.diagonal pNodes) b (x (2*k+1)))
          (Fin.natAdd (s+2) g)) atTop (𝓝 0)) ∧
      ∀ i : Fin (s+2), ∃ lo hi : ℝ, lo < hi ∧
        coreWeightLimitSet (fun k ↦ spectralWeight (normalizedResidual (Matrix.diagonal pNodes) b (x (2*k)))
          (spectralCoreSpectrumIndex i)) = Icc lo hi

end KrylovTheorems
