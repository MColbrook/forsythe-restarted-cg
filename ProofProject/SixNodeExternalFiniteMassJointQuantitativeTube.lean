module

public import ProofProject.SixNodeExternalFiniteMassJointEndpointSigns

@[expose] public section


/-!
# Uniform quantitative derivative bounds on a joint six-node tube

Compactness upgrades the strict selected-neutral endpoint signs to one
positive lower slope and bounds every remaining external slope from below.
This supplies exactly the constants consumed by stable-mode absorption.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A nonempty compact fixed-sheet family with strictly positive selected
partials admits a smaller closed regular tube, one uniform selected lower
slope `k0 > 0`, and one finite lower bound `-L` for every external slope. -/
theorem IsCompact.exists_cthickening_sixNodeExternal_joint_derivative_bounds
    {lam : Fin 6 → ℝ} (eta : κ → ℝ)
    (hlam : Function.Injective lam) {S : Finset κ}
    {K U : Set (SixNodeExternalReturnPoint κ)}
    (hK : IsCompact K) (hKne : K.Nonempty) (hSne : S.Nonempty)
    (hU : IsOpen U) (hKU : K ⊆ U)
    (hregular : ∀ p ∈ U,
      SixNodeExternalReturnedJointRegular lam eta p)
    (hpos : ∀ p ∈ K, ∀ k ∈ S,
      0 < (fderiv ℝ
        (sixNodeExternalReturnedNormalJointEval lam eta) p)
          (sixNodeExternalJointDirection k)) :
    ∃ delta k0 L : ℝ,
      0 < delta ∧ 0 < k0 ∧ 0 ≤ L ∧
      Metric.cthickening delta K ⊆ U ∧
      (∀ p ∈ Metric.cthickening delta K, ∀ k ∈ S,
        k0 ≤ (fderiv ℝ
          (sixNodeExternalReturnedNormalJointEval lam eta) p)
            (sixNodeExternalJointDirection k)) ∧
      (∀ p ∈ Metric.cthickening delta K, ∀ k : κ,
        -L ≤ (fderiv ℝ
          (sixNodeExternalReturnedNormalJointEval lam eta) p)
            (sixNodeExternalJointDirection k)) := by
  obtain ⟨delta0, hdelta0, htubeU, htubePos⟩ :=
    IsCompact.exists_thickening_sixNodeExternal_joint_selected_partial_pos
      eta hlam hK hU hKU hregular hpos
  let delta := delta0 / 2
  let C : Set (SixNodeExternalReturnPoint κ) :=
    Metric.cthickening delta K
  have hdelta : 0 < delta := by dsimp [delta]; linarith
  have hdeltaLt : delta < delta0 := by dsimp [delta]; linarith
  have hCU : C ⊆ U := by
    exact (Metric.cthickening_subset_thickening'
      hdelta0 hdeltaLt K).trans htubeU
  have hCcompact : IsCompact C := hK.cthickening
  have hCne : C.Nonempty := by
    obtain ⟨p, hp⟩ := hKne
    exact ⟨p, Metric.self_subset_cthickening K hp⟩
  let g : κ → SixNodeExternalReturnPoint κ → ℝ := fun k p ↦
    (fderiv ℝ (sixNodeExternalReturnedNormalJointEval lam eta) p)
      (sixNodeExternalJointDirection k)
  have hg : ∀ k, ContinuousOn (g k) C := by
    intro k
    exact
      (continuousOn_sixNodeExternalReturnedNormalJointEval_fderiv_apply
        eta hlam hregular k).mono hCU
  have hCpos : ∀ p ∈ C, ∀ k ∈ S, 0 < g k p := by
    intro p hp k hk
    exact htubePos p
      (Metric.cthickening_subset_thickening'
        hdelta0 hdeltaLt K hp) k hk
  have hselectedMin (k : {k // k ∈ S}) :
      ∃ p ∈ C, IsMinOn (g k.1) C p :=
    hCcompact.exists_isMinOn hCne (hg k.1)
  choose selectedPoint hselectedPoint hselectedIsMin using hselectedMin
  let m : {k // k ∈ S} → ℝ := fun k ↦ g k.1 (selectedPoint k)
  have hmpos (k : {k // k ∈ S}) : 0 < m k := by
    exact hCpos (selectedPoint k) (hselectedPoint k) k.1 k.2
  have hmLower (k : {k // k ∈ S}) (p : SixNodeExternalReturnPoint κ)
      (hp : p ∈ C) : m k ≤ g k.1 p := by
    exact hselectedIsMin k hp
  let k0 : ℝ := (∑ k : {k // k ∈ S}, (m k)⁻¹)⁻¹
  have hsubtypeNonempty :
      (Finset.univ : Finset {k // k ∈ S}).Nonempty := by
    obtain ⟨k, hk⟩ := hSne
    exact ⟨⟨k, hk⟩, Finset.mem_univ _⟩
  have hsumInvPos : 0 < ∑ k : {k // k ∈ S}, (m k)⁻¹ := by
    exact Finset.sum_pos (fun k _ ↦ inv_pos.mpr (hmpos k))
      hsubtypeNonempty
  have hk0pos : 0 < k0 := inv_pos.mpr hsumInvPos
  have hk0le (k : {k // k ∈ S}) : k0 ≤ m k := by
    have hterm : (m k)⁻¹ ≤ ∑ j : {j // j ∈ S}, (m j)⁻¹ :=
      Finset.single_le_sum (fun j _ ↦ (inv_pos.mpr (hmpos j)).le)
        (Finset.mem_univ k)
    exact inv_le_of_inv_le₀ (hmpos k) hterm
  have hallMin (k : κ) : ∃ p ∈ C, IsMinOn (g k) C p :=
    hCcompact.exists_isMinOn hCne (hg k)
  choose allPoint hallPoint hallIsMin using hallMin
  let ell : κ → ℝ := fun k ↦ g k (allPoint k)
  have hellLower (k : κ) (p : SixNodeExternalReturnPoint κ)
      (hp : p ∈ C) : ell k ≤ g k p := by
    exact hallIsMin k hp
  let L : ℝ := ∑ k, |ell k|
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hminusL (k : κ) : -L ≤ ell k := by
    have habs : |ell k| ≤ L := by
      exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (ell j))
        (Finset.mem_univ k)
    exact (neg_le_neg habs).trans (neg_abs_le (ell k))
  refine ⟨delta, k0, L, hdelta, hk0pos, hL, hCU, ?_, ?_⟩
  · intro p hp k hk
    exact (hk0le ⟨k, hk⟩).trans (hmLower ⟨k, hk⟩ p hp)
  · intro p hp k
    exact (hminusL k).trans (hellLower k p hp)

end

end ProofProject
