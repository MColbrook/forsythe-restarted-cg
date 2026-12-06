module

public import ProofProject.TwoStepFourClusterConvergence
public import ProofProject.SpectralCompression

@[expose] public section


/-!
# Global restart-two spectral convergence

The injective-node theorem is the disjoint union of the four-cluster and
no-four-cluster branches.  Repeated eigenvalues are then removed exactly by
spectral-fiber compression and lifted back along their fixed initial
directions.
-/

namespace ProofProject

noncomputable section

open scoped Topology
open Filter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Restart-two convergence for an injectively indexed positive spectrum. -/
theorem twoStepSpectralOrbit_even_odd_tendsto_of_injective
    {lam : ι → ℝ} (hlamPos : ∀ i, 0 < lam i)
    (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1))) :
    ∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
      Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  by_cases hfour : ∃ (φ : ℕ → ℕ) (u : ι → ℝ),
      StrictMono φ ∧ Tendsto (fun n ↦ y (2 * φ n)) atTop (nhds u) ∧
        (activeIndices u).card = 4
  · obtain ⟨φ, u, hφ, hu, hcard⟩ := hfour
    exact twoStepOrbit_even_odd_tendsto_of_four_cluster
      hlamPos hlam hblock hφ hu hcard
  · exact twoStepOrbit_even_odd_tendsto_of_no_four_cluster hlam hblock
      (by
        intro φ hφ u hu hcard
        exact hfour ⟨φ, u, hφ, hu, hcard⟩)

/-- Restart-two convergence for an arbitrary positive spectrum, including
repeated eigenvalues. -/
theorem twoStepSpectralOrbit_even_odd_tendsto
    {lam : ι → ℝ} (hlamPos : ∀ i, 0 < lam i)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1))) :
    ∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
      Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  let z : ℕ → SpectralNode lam → ℝ := fun k ↦
    compressSignedSpectral lam (y 0) (y k)
  obtain ⟨hmultiple, hzblock, hlift⟩ :=
    twoStepSpectralOrbit_compression hblock
  obtain ⟨u, v, hu, hv⟩ :=
    twoStepSpectralOrbit_even_odd_tendsto_of_injective
      (spectralNodeValue_pos hlamPos) (spectralNodeValue_injective lam)
      hzblock
  let direction := spectralFiberDirection lam (y 0)
  let uLift := liftSpectralFibers lam direction u
  let vLift := liftSpectralFibers lam direction v
  refine ⟨uLift, vLift, ?_, ?_⟩
  · have ht := tendsto_liftSpectralFibers
      (lam := lam) (direction := direction) hu
    apply ht.congr'
    exact Eventually.of_forall fun n ↦ by
      simpa [z, direction, uLift] using (hlift (2 * n))
  · have ht := tendsto_liftSpectralFibers
      (lam := lam) (direction := direction) hv
    apply ht.congr'
    exact Eventually.of_forall fun n ↦ by
      simpa [z, direction, vLift] using (hlift (2 * n + 1))

end

end ProofProject
