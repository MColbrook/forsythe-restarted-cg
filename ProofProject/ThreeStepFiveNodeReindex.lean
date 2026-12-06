module

public import ProofProject.ThreeStepSpectralCompression
public import ProofProject.FiveNodeTailConvergence

@[expose] public section


/-!
# Reindexing an exact five-node restart-three orbit

This module is the small cardinality bridge between abstract finite spectral
types and the `Fin 5` convergence theorem.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter

/-- Reindex a pointwise limit along a finite equivalence. -/
theorem tendsto_pi_equiv_symm
    {κ ι : Type*} [Fintype κ] [Fintype ι]
    (e : κ ≃ ι) {f : ℕ → κ → ℝ} {u : κ → ℝ}
    (h : Tendsto f atTop (nhds u)) :
    Tendsto (fun n i ↦ f n (e.symm i)) atTop
      (nhds (fun i ↦ u (e.symm i))) := by
  apply tendsto_pi_nhds.2
  intro i
  exact tendsto_pi_nhds.1 h (e.symm i)

/-- The `Fin 5` convergence theorem transported to any finite type of
cardinality five. -/
theorem fiveNodeOrbit_even_odd_tendsto_of_card_eq_five
    {ι : Type*} [Fintype ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (hcard : Fintype.card ι = 5) :
    ∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
      Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  let e : Fin 5 ≃ ι := Fintype.equivOfCardEq (by simpa using hcard.symm)
  let lam5 : Fin 5 → ℝ := lam ∘ e
  let y5 : ℕ → Fin 5 → ℝ := fun k ↦ y k ∘ e
  have hlam5 : Function.Injective lam5 := hlam.comp e.injective
  have hblock5 :
      ∀ k, IsThreeStepSpectralBlock lam5 (y5 k) (y5 (k + 1)) := by
    simpa [lam5, y5] using threeStepSpectralOrbit_reindex e hblock
  have hnonzero5 : ∀ k i, y5 k i ≠ 0 := by
    intro k i
    exact hnonzero k (e i)
  obtain ⟨u5, v5, hu5, hv5⟩ :=
    fiveNodeOrbit_even_odd_tendsto_unconditional hlam5 hblock5 hnonzero5
  let u : ι → ℝ := fun i ↦ u5 (e.symm i)
  let v : ι → ℝ := fun i ↦ v5 (e.symm i)
  refine ⟨u, v, ?_, ?_⟩
  · have hu := tendsto_pi_equiv_symm e hu5
    simpa [y5, u, Function.comp_apply] using hu
  · have hv := tendsto_pi_equiv_symm e hv5
    simpa [y5, v, Function.comp_apply] using hv

/-- If signed spectral compression has exactly five distinct nodes, the
compressed restart-three orbit has convergent even and odd subsequences. -/
theorem threeStepCompressedFiveNodeOrbit_even_odd_tendsto
    {ι : Type*} [Fintype ι]
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (hcard : Fintype.card (SpectralNode lam) = 5) :
    let z : ℕ → SpectralNode lam → ℝ :=
      fun k ↦ compressSignedSpectral lam (y 0) (y k)
    ∃ u v : SpectralNode lam → ℝ,
      Tendsto (fun n ↦ z (2 * n)) atTop (nhds u) ∧
      Tendsto (fun n ↦ z (2 * n + 1)) atTop (nhds v) := by
  dsimp only
  let z : ℕ → SpectralNode lam → ℝ :=
    fun k ↦ compressSignedSpectral lam (y 0) (y k)
  have hcompression := threeStepSpectralOrbit_compression hblock
  dsimp only at hcompression
  have hmultiple : ∀ k, IsFiberwiseMultiple lam (y 0) (y k) :=
    hcompression.1
  have hzblock : ∀ k,
      IsThreeStepSpectralBlock spectralNodeValue (z k) (z (k + 1)) := by
    simpa [z] using hcompression.2.1
  have hznonzero : ∀ k t, z k t ≠ 0 := by
    intro k t
    exact compressSignedSpectral_ne_zero (hmultiple k)
      (hnonzero 0) (hnonzero k) t
  exact fiveNodeOrbit_even_odd_tendsto_of_card_eq_five
    (spectralNodeValue_injective lam) hzblock hznonzero hcard

/-- Full lift back to the original coordinates when the original spectrum has
exactly five distinct values. -/
theorem threeStepOrbit_even_odd_tendsto_of_five_spectral_nodes
    {ι : Type*} [Fintype ι]
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (hcard : Fintype.card (SpectralNode lam) = 5) :
    ∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
      Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  let z : ℕ → SpectralNode lam → ℝ :=
    fun k ↦ compressSignedSpectral lam (y 0) (y k)
  obtain ⟨u, v, hu, hv⟩ :=
    threeStepCompressedFiveNodeOrbit_even_odd_tendsto
      hblock hnonzero hcard
  let direction := spectralFiberDirection lam (y 0)
  let uLift := liftSpectralFibers lam direction u
  let vLift := liftSpectralFibers lam direction v
  have hcompression := threeStepSpectralOrbit_compression hblock
  dsimp only at hcompression
  have hlift : ∀ k, liftSpectralFibers lam direction (z k) = y k := by
    simpa [direction, z] using hcompression.2.2
  refine ⟨uLift, vLift, ?_, ?_⟩
  · have ht := tendsto_liftSpectralFibers
      (lam := lam) (direction := direction) hu
    change Tendsto
      (fun n ↦ liftSpectralFibers lam direction (z (2 * n))) atTop
      (nhds (liftSpectralFibers lam direction u)) at ht
    have hseq :
        (fun n ↦ liftSpectralFibers lam direction (z (2 * n))) =
          fun n ↦ y (2 * n) := by
      funext n
      exact hlift (2 * n)
    rw [hseq] at ht
    simpa [uLift] using ht
  · have ht := tendsto_liftSpectralFibers
      (lam := lam) (direction := direction) hv
    change Tendsto
      (fun n ↦ liftSpectralFibers lam direction (z (2 * n + 1))) atTop
      (nhds (liftSpectralFibers lam direction v)) at ht
    have hseq :
        (fun n ↦ liftSpectralFibers lam direction (z (2 * n + 1))) =
          fun n ↦ y (2 * n + 1) := by
      funext n
      exact hlift (2 * n + 1)
    rw [hseq] at ht
    simpa [vLift] using ht

end

end ProofProject
