module

public import ProofProject.ThreeStepSmallPersistentSupport
public import ProofProject.ThreeStepSpectralCompression

@[expose] public section


/-!
# Global reduction to the persistent large-support restart-three core

All finite deletions and repeated spectral values can be removed before the
six-node analysis.  The only input left abstract in this file is convergence
of an injectively indexed orbit whose coordinates never vanish and whose
finite index type has at least six elements.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter

universe u

/-- If every injective persistent orbit on at least six nodes converges by
parity, then every injective finite orbit converges by parity. -/
theorem threeStepOrbit_even_odd_tendsto_of_largePersistentCore
    (hlarge :
      ∀ {κ : Type} [Fintype κ] (lam : κ → ℝ),
        Function.Injective lam →
        ∀ (y : ℕ → κ → ℝ),
          (∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) →
          (∀ k i, y k i ≠ 0) →
          6 ≤ Fintype.card κ →
          ∃ u v : κ → ℝ,
            Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
            Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v))
    {ι : Type} [Fintype ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) :
    ∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
      Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  classical
  obtain ⟨N, S, hS, hin, hout⟩ :=
    threeStepOrbit_exists_persistent_support hblock
  by_cases hsmall : S.card ≤ 5
  · apply threeStepOrbit_even_odd_tendsto_of_eventual_active_card_le_five
      hlam hblock
    refine ⟨N, ?_⟩
    simpa [hS] using hsmall
  · have hlargeCard : 6 ≤ S.card := by omega
    let M := 2 * N
    let lamS : {i // i ∈ S} → ℝ := fun i ↦ lam i
    let yS : ℕ → {i // i ∈ S} → ℝ := fun k i ↦ y (M + k) i
    have hNM : N ≤ M := by dsimp [M]; omega
    have hlamS : Function.Injective lamS :=
      hlam.comp Subtype.val_injective
    have hblockS : ∀ k,
        IsThreeStepSpectralBlock lamS (yS k) (yS (k + 1)) := by
      intro k
      have hrestrict := isThreeStepSpectralBlock_restrict_support
        (hblock (M + k)) (hout (M + k) (by omega))
      simpa [lamS, yS, Nat.add_assoc] using hrestrict
    have hnonzeroS : ∀ k i, yS k i ≠ 0 := by
      intro k i
      exact hin (M + k) (by omega) i i.property
    have hcardSubtype : 6 ≤ Fintype.card {i // i ∈ S} := by
      simpa using hlargeCard
    obtain ⟨uS, vS, huS, hvS⟩ :=
      hlarge (κ := {i // i ∈ S}) lamS hlamS yS hblockS hnonzeroS
        hcardSubtype
    let u := extendFinsetSubtype S uS
    let v := extendFinsetSubtype S vS
    have houtTail : ∀ k i, i ∉ S → y (M + k) i = 0 := by
      intro k i hi
      exact hout (M + k) (by omega) i hi
    have huTail : Tendsto (fun n ↦ y (M + 2 * n)) atTop (nhds u) := by
      apply tendsto_extendFinsetSubtype_of_restrict
        (S := S) (u := uS) (f := fun n ↦ y (M + 2 * n))
      · intro n i hi
        exact houtTail (2 * n) i hi
      · simpa [yS] using huS
    have hvTail : Tendsto (fun n ↦ y (M + (2 * n + 1))) atTop
        (nhds v) := by
      apply tendsto_extendFinsetSubtype_of_restrict
        (S := S) (u := vS) (f := fun n ↦ y (M + (2 * n + 1)))
      · intro n i hi
        exact houtTail (2 * n + 1) i hi
      · simpa [yS] using hvS
    refine ⟨u, v, ?_, ?_⟩
    · apply (tendsto_add_atTop_iff_nat N).mp
      simpa [M, Nat.mul_add, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using huTail
    · apply (tendsto_add_atTop_iff_nat N).mp
      simpa [M, Nat.mul_add, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using hvTail

/-- Compression to distinct spectral values reduces the arbitrary finite
spectral theorem to the injective persistent core. -/
theorem threeStepSpectralOrbit_even_odd_tendsto_of_largePersistentCore
    (hlarge :
      ∀ {κ : Type} [Fintype κ] (lam : κ → ℝ),
        Function.Injective lam →
        ∀ (y : ℕ → κ → ℝ),
          (∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) →
          (∀ k i, y k i ≠ 0) →
          6 ≤ Fintype.card κ →
          ∃ u v : κ → ℝ,
            Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
            Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v))
    {ι : Type u} [Fintype ι]
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) :
    ∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
      Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  let z : ℕ → SpectralNode lam → ℝ :=
    fun k ↦ compressSignedSpectral lam (y 0) (y k)
  have hcompression := threeStepSpectralOrbit_compression hblock
  dsimp only at hcompression
  have hzblock : ∀ k,
      IsThreeStepSpectralBlock spectralNodeValue (z k) (z (k + 1)) := by
    simpa [z] using hcompression.2.1
  obtain ⟨u, v, hu, hv⟩ :=
    threeStepOrbit_even_odd_tendsto_of_largePersistentCore
      hlarge (spectralNodeValue_injective lam) hzblock
  let direction := spectralFiberDirection lam (y 0)
  let uLift := liftSpectralFibers lam direction u
  let vLift := liftSpectralFibers lam direction v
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
