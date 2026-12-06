module

public import ProofProject.SixNodeExternalMovingRootEndpointSigns
public import ProofProject.SixNodeExternalFiniteMassEventualBarrier

@[expose] public section


/-!
# Compact finite-mass continuation for moving returned roots

This module supplies the analytic continuation layer for the intrinsic
moving-root normals.  It is generic in the compactness step:
any joint scalar map with continuous external partials gets one common
selected positive slope and one lower bound for all remaining slopes.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-! ## Continuous external partials -/

theorem continuousOn_sixNodeExternalReturnedMovingLowerNormalJoint_fderiv_apply
    {lam : Fin 6 → ℝ} (eta : κ → ℝ)
    (hlam : Function.Injective lam)
    {U : Set (SixNodeExternalReturnPoint κ)}
    (hregular : ∀ p ∈ U,
      SixNodeExternalReturnedMovingRootRegular lam eta p) (k : κ) :
    ContinuousOn
      (fun p ↦ (fderiv ℝ
        (sixNodeExternalReturnedMovingLowerNormalJoint lam eta) p)
          (sixNodeExternalJointDirection k)) U := by
  intro p hp
  have hC := contDiffAt_sixNodeExternalReturnedMovingLowerNormalJoint
    eta hlam (hregular p hp)
  exact (hC.continuousAt_fderiv (by simp)).clm_apply
    (by fun_prop : ContinuousAt
      (fun _ : SixNodeExternalReturnPoint κ ↦
        sixNodeExternalJointDirection k) p)
    |>.continuousWithinAt

theorem continuousOn_sixNodeExternalReturnedMovingUpperNormalJoint_fderiv_apply
    {lam : Fin 6 → ℝ} (eta : κ → ℝ)
    (hlam : Function.Injective lam)
    {U : Set (SixNodeExternalReturnPoint κ)}
    (hregular : ∀ p ∈ U,
      SixNodeExternalReturnedMovingRootRegular lam eta p) (k : κ) :
    ContinuousOn
      (fun p ↦ (fderiv ℝ
        (sixNodeExternalReturnedMovingUpperNormalJoint lam eta) p)
          (sixNodeExternalJointDirection k)) U := by
  intro p hp
  have hC := contDiffAt_sixNodeExternalReturnedMovingUpperNormalJoint
    eta hlam (hregular p hp)
  exact (hC.continuousAt_fderiv (by simp)).clm_apply
    (by fun_prop : ContinuousAt
      (fun _ : SixNodeExternalReturnPoint κ ↦
        sixNodeExternalJointDirection k) p)
    |>.continuousWithinAt

/-! ## Joint versus fixed-base external derivatives -/

/-- Restricting a differentiable joint map to a fixed core/endpoint slice
preserves each pure external-coordinate derivative. -/
theorem fderiv_jointMap_apply_external_eq_slice
    (M : SixNodeExternalReturnPoint κ → ℝ)
    (w : Fin 6 → ℝ) (t : ℝ) (E : κ → ℝ)
    (hM : DifferentiableAt ℝ M ((w, t), E)) (k : κ) :
    (fderiv ℝ M ((w, t), E)) (sixNodeExternalJointDirection k) =
      (fderiv ℝ (fun Z : κ → ℝ ↦ M ((w, t), Z)) E)
        (Pi.single k 1) := by
  let embed : (κ → ℝ) → SixNodeExternalReturnPoint κ :=
    fun Z ↦ ((w, t), id Z)
  have hembed : HasFDerivAt embed sixNodeExternalJointInclusion E := by
    simpa only [embed, sixNodeExternalJointInclusion] using
      ((hasFDerivAt_const (x := E) (w, t)).prodMk
        (hasFDerivAt_id E))
  have hchain : HasFDerivAt (M ∘ embed)
      ((fderiv ℝ M ((w, t), E)).comp
        sixNodeExternalJointInclusion) E :=
    hM.hasFDerivAt.comp E hembed
  have heq : (fun Z : κ → ℝ ↦ M ((w, t), Z)) = M ∘ embed := by
    rfl
  have hslice : DifferentiableAt ℝ
      (fun Z : κ → ℝ ↦ M ((w, t), Z)) E := by
    rw [heq]
    exact hM.comp E hembed.differentiableAt
  have hchainSlice : HasFDerivAt
      (fun Z : κ → ℝ ↦ M ((w, t), Z))
      ((fderiv ℝ M ((w, t), E)).comp
        sixNodeExternalJointInclusion) E := by
    rw [heq]
    exact hchain
  have hlinear := hchainSlice.unique hslice.hasFDerivAt
  have happ := congrArg (fun L : (κ → ℝ) →L[ℝ] ℝ ↦
    L (Pi.single k 1)) hlinear
  simpa only [ContinuousLinearMap.comp_apply,
    sixNodeExternalJointDirection] using happ

/-! ## A generic compact quantitative tube -/

/-- On a nonempty compact set, finitely many continuous external partials
that are positive on selected coordinates admit one positive selected lower
bound and one finite lower bound for every coordinate on a smaller closed
tube. -/
theorem IsCompact.exists_cthickening_external_jointMap_derivative_bounds
    (M : SixNodeExternalReturnPoint κ → ℝ) {S : Finset κ}
    {K U : Set (SixNodeExternalReturnPoint κ)}
    (hK : IsCompact K) (hKne : K.Nonempty) (hSne : S.Nonempty)
    (hU : IsOpen U) (hKU : K ⊆ U)
    (hcontinuous : ∀ k : κ, ContinuousOn
      (fun p ↦ (fderiv ℝ M p) (sixNodeExternalJointDirection k)) U)
    (hpos : ∀ p ∈ K, ∀ k ∈ S,
      0 < (fderiv ℝ M p) (sixNodeExternalJointDirection k)) :
    ∃ delta k0 L : ℝ,
      0 < delta ∧ 0 < k0 ∧ 0 ≤ L ∧
      Metric.cthickening delta K ⊆ U ∧
      (∀ p ∈ Metric.cthickening delta K, ∀ k ∈ S,
        k0 ≤ (fderiv ℝ M p) (sixNodeExternalJointDirection k)) ∧
      (∀ p ∈ Metric.cthickening delta K, ∀ k : κ,
        -L ≤ (fderiv ℝ M p) (sixNodeExternalJointDirection k)) := by
  let g : κ → SixNodeExternalReturnPoint κ → ℝ := fun k p ↦
    (fderiv ℝ M p) (sixNodeExternalJointDirection k)
  obtain ⟨delta0, hdelta0, htubeU, htubePos⟩ :=
    IsCompact.exists_thickening_subset_forall_pos_of_continuousOn_open
      (ι := {k // k ∈ S}) hK hU hKU
      (fun k ↦ hcontinuous k.1)
      (fun p hp k ↦ hpos p hp k.1 k.2)
  let delta := delta0 / 2
  let C : Set (SixNodeExternalReturnPoint κ) :=
    Metric.cthickening delta K
  have hdelta : 0 < delta := by dsimp [delta]; linarith
  have hdeltaLt : delta < delta0 := by dsimp [delta]; linarith
  have hCU : C ⊆ U :=
    (Metric.cthickening_subset_thickening'
      hdelta0 hdeltaLt K).trans htubeU
  have hCcompact : IsCompact C := hK.cthickening
  have hCne : C.Nonempty := by
    obtain ⟨p, hp⟩ := hKne
    exact ⟨p, Metric.self_subset_cthickening K hp⟩
  have hg : ∀ k, ContinuousOn (g k) C := fun k ↦
    (hcontinuous k).mono hCU
  have hCpos : ∀ p ∈ C, ∀ k ∈ S, 0 < g k p := by
    intro p hp k hk
    exact htubePos p
      (Metric.cthickening_subset_thickening'
        hdelta0 hdeltaLt K hp) ⟨k, hk⟩
  have hselectedMin (k : {k // k ∈ S}) :
      ∃ p ∈ C, IsMinOn (g k.1) C p :=
    hCcompact.exists_isMinOn hCne (hg k.1)
  choose selectedPoint hselectedPoint hselectedIsMin using hselectedMin
  let m : {k // k ∈ S} → ℝ := fun k ↦ g k.1 (selectedPoint k)
  have hmpos (k : {k // k ∈ S}) : 0 < m k := by
    exact hCpos (selectedPoint k) (hselectedPoint k) k.1 k.2
  have hmLower (k : {k // k ∈ S}) (p : SixNodeExternalReturnPoint κ)
      (hp : p ∈ C) : m k ≤ g k.1 p := hselectedIsMin k hp
  let k0 : ℝ := (∑ k : {k // k ∈ S}, (m k)⁻¹)⁻¹
  have hsubtypeNonempty :
      (Finset.univ : Finset {k // k ∈ S}).Nonempty := by
    obtain ⟨k, hk⟩ := hSne
    exact ⟨⟨k, hk⟩, Finset.mem_univ _⟩
  have hsumInvPos : 0 < ∑ k : {k // k ∈ S}, (m k)⁻¹ :=
    Finset.sum_pos (fun k _ ↦ inv_pos.mpr (hmpos k)) hsubtypeNonempty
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
      (hp : p ∈ C) : ell k ≤ g k p := hallIsMin k hp
  let L : ℝ := ∑ k, |ell k|
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hminusL (k : κ) : -L ≤ ell k := by
    have habs : |ell k| ≤ L :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (ell j))
        (Finset.mem_univ k)
    exact (neg_le_neg habs).trans (neg_abs_le (ell k))
  refine ⟨delta, k0, L, hdelta, hk0pos, hL, hCU, ?_, ?_⟩
  · intro p hp k hk
    exact (hk0le ⟨k, hk⟩).trans (hmLower ⟨k, hk⟩ p hp)
  · intro p hp k
    exact (hminusL k).trans (hellLower k p hp)

/-- Finitely many continuous external partials are uniformly bounded in
absolute value on a sufficiently small closed tube around a nonempty compact
set.  This is the unsigned companion to
`exists_cthickening_external_jointMap_derivative_bounds`; it is used when the
linear external contribution is estimated in absolute value rather than by
its selected conormal sign. -/
theorem IsCompact.exists_cthickening_external_jointMap_derivative_abs_bound
    (M : SixNodeExternalReturnPoint κ → ℝ)
    {K U : Set (SixNodeExternalReturnPoint κ)}
    (hK : IsCompact K) (hKne : K.Nonempty)
    (hU : IsOpen U) (hKU : K ⊆ U)
    (hcontinuous : ∀ k : κ, ContinuousOn
      (fun p ↦ (fderiv ℝ M p) (sixNodeExternalJointDirection k)) U) :
    ∃ delta L : ℝ,
      0 < delta ∧ 0 ≤ L ∧
      Metric.cthickening delta K ⊆ U ∧
      ∀ p ∈ Metric.cthickening delta K, ∀ k : κ,
        |(fderiv ℝ M p) (sixNodeExternalJointDirection k)| ≤ L := by
  obtain ⟨delta, hdelta, htubeU⟩ :=
    hK.exists_cthickening_subset_open hU hKU
  let C : Set (SixNodeExternalReturnPoint κ) :=
    Metric.cthickening delta K
  have hCcompact : IsCompact C := hK.cthickening
  have hCne : C.Nonempty := by
    obtain ⟨p, hp⟩ := hKne
    exact ⟨p, Metric.self_subset_cthickening K hp⟩
  let g : κ → SixNodeExternalReturnPoint κ → ℝ := fun k p ↦
    |(fderiv ℝ M p) (sixNodeExternalJointDirection k)|
  have hg : ∀ k, ContinuousOn (g k) C := fun k ↦
    ((hcontinuous k).mono htubeU).abs
  have hmax (k : κ) : ∃ p ∈ C, IsMaxOn (g k) C p :=
    hCcompact.exists_isMaxOn hCne (hg k)
  choose point hpoint hpointMax using hmax
  let b : κ → ℝ := fun k ↦ g k (point k)
  let L : ℝ := ∑ k, b k
  have hb_nonneg (k : κ) : 0 ≤ b k := by
    dsimp [b, g]
    exact abs_nonneg _
  have hL : 0 ≤ L := Finset.sum_nonneg fun k _ ↦ hb_nonneg k
  refine ⟨delta, L, hdelta, hL, htubeU, ?_⟩
  intro p hp k
  calc
    g k p ≤ b k := hpointMax k hp
    _ ≤ L := Finset.single_le_sum
      (fun j _ ↦ hb_nonneg j) (Finset.mem_univ k)

/-- Compact quantitative continuation for the intrinsic lower returned
normal. -/
theorem IsCompact.exists_cthickening_sixNodeExternal_movingLower_derivative_bounds
    {lam : Fin 6 → ℝ} (eta : κ → ℝ)
    (hlam : Function.Injective lam) {S : Finset κ}
    {K U : Set (SixNodeExternalReturnPoint κ)}
    (hK : IsCompact K) (hKne : K.Nonempty) (hSne : S.Nonempty)
    (hU : IsOpen U) (hKU : K ⊆ U)
    (hregular : ∀ p ∈ U,
      SixNodeExternalReturnedMovingRootRegular lam eta p)
    (hpos : ∀ p ∈ K, ∀ k ∈ S,
      0 < (fderiv ℝ
        (sixNodeExternalReturnedMovingLowerNormalJoint lam eta) p)
          (sixNodeExternalJointDirection k)) :
    ∃ delta k0 L : ℝ,
      0 < delta ∧ 0 < k0 ∧ 0 ≤ L ∧
      Metric.cthickening delta K ⊆ U ∧
      (∀ p ∈ Metric.cthickening delta K, ∀ k ∈ S,
        k0 ≤ (fderiv ℝ
          (sixNodeExternalReturnedMovingLowerNormalJoint lam eta) p)
            (sixNodeExternalJointDirection k)) ∧
      (∀ p ∈ Metric.cthickening delta K, ∀ k : κ,
        -L ≤ (fderiv ℝ
          (sixNodeExternalReturnedMovingLowerNormalJoint lam eta) p)
            (sixNodeExternalJointDirection k)) := by
  exact IsCompact.exists_cthickening_external_jointMap_derivative_bounds
    (sixNodeExternalReturnedMovingLowerNormalJoint lam eta)
      hK hKne hSne hU hKU
      (continuousOn_sixNodeExternalReturnedMovingLowerNormalJoint_fderiv_apply
        eta hlam hregular) hpos

/-- Reflected compact continuation for the upper returned normal. -/
theorem IsCompact.exists_cthickening_sixNodeExternal_movingUpper_derivative_bounds
    {lam : Fin 6 → ℝ} (eta : κ → ℝ)
    (hlam : Function.Injective lam) {S : Finset κ}
    {K U : Set (SixNodeExternalReturnPoint κ)}
    (hK : IsCompact K) (hKne : K.Nonempty) (hSne : S.Nonempty)
    (hU : IsOpen U) (hKU : K ⊆ U)
    (hregular : ∀ p ∈ U,
      SixNodeExternalReturnedMovingRootRegular lam eta p)
    (hpos : ∀ p ∈ K, ∀ k ∈ S,
      0 < (fderiv ℝ
        (sixNodeExternalReturnedMovingUpperNormalJoint lam eta) p)
          (sixNodeExternalJointDirection k)) :
    ∃ delta k0 L : ℝ,
      0 < delta ∧ 0 < k0 ∧ 0 ≤ L ∧
      Metric.cthickening delta K ⊆ U ∧
      (∀ p ∈ Metric.cthickening delta K, ∀ k ∈ S,
        k0 ≤ (fderiv ℝ
          (sixNodeExternalReturnedMovingUpperNormalJoint lam eta) p)
            (sixNodeExternalJointDirection k)) ∧
      (∀ p ∈ Metric.cthickening delta K, ∀ k : κ,
        -L ≤ (fderiv ℝ
          (sixNodeExternalReturnedMovingUpperNormalJoint lam eta) p)
            (sixNodeExternalJointDirection k)) := by
  exact IsCompact.exists_cthickening_external_jointMap_derivative_bounds
    (sixNodeExternalReturnedMovingUpperNormalJoint lam eta)
      hK hKne hSne hU hKU
      (continuousOn_sixNodeExternalReturnedMovingUpperNormalJoint_fderiv_apply
        eta hlam hregular) hpos

end

end ProofProject
