module

public import ProofProject.FiveNodeExternalFiniteMassSmoothBarrier

@[expose] public section


/-!
# Quantitative compact tubes for the five-node external response

Strict oriented Uvarov signs on a compact zero-mass fixed sheet persist on a
single closed regular tube.  Compactness also supplies one positive selected
slope and one finite lower bound for every remaining external slope.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A nonempty compact family with strictly positive oriented selected
partials admits one closed regular tube and uniform quantitative derivative
bounds. -/
theorem IsCompact.exists_cthickening_fiveNodeExternal_joint_oriented_derivative_bounds
    (lam : Fin 5 → ℝ) (eta : κ → ℝ) (C0 orientation : ℝ)
    {selected : Finset κ}
    {K U : Set (FiveNodeExternalReturnPoint κ)}
    (hK : IsCompact K) (hKne : K.Nonempty)
    (hselected : selected.Nonempty)
    (hU : IsOpen U) (hKU : K ⊆ U)
    (hregular : ∀ p ∈ U,
      FiveNodeExternalReturnedJointRegular lam eta C0 p)
    (hpos : ∀ p ∈ K, ∀ k ∈ selected,
      0 < orientation *
        (fderiv ℝ
          (fiveNodeExternalReturnedRescaledRegularNormalJoint
            lam eta C0) p) (fiveNodeExternalJointDirection k)) :
    ∃ delta k0 L : ℝ,
      0 < delta ∧ 0 < k0 ∧ 0 ≤ L ∧
      Metric.cthickening delta K ⊆ U ∧
      (∀ p ∈ Metric.cthickening delta K, ∀ k ∈ selected,
        k0 ≤ orientation *
          (fderiv ℝ
            (fiveNodeExternalReturnedRescaledRegularNormalJoint
              lam eta C0) p) (fiveNodeExternalJointDirection k)) ∧
      (∀ p ∈ Metric.cthickening delta K, ∀ k : κ,
        -L ≤ orientation *
          (fderiv ℝ
            (fiveNodeExternalReturnedRescaledRegularNormalJoint
              lam eta C0) p) (fiveNodeExternalJointDirection k)) := by
  let g : κ → FiveNodeExternalReturnPoint κ → ℝ := fun k p ↦
    orientation *
      (fderiv ℝ
        (fiveNodeExternalReturnedRescaledRegularNormalJoint
          lam eta C0) p) (fiveNodeExternalJointDirection k)
  have hgU : ∀ k, ContinuousOn (g k) U := by
    intro k
    exact continuousOn_const.mul
      (continuousOn_fiveNodeExternalReturnedRescaledRegularNormalJoint_fderiv_apply
        lam eta C0 hregular k)
  obtain ⟨delta0, hdelta0, htubeU, htubePos⟩ :=
    IsCompact.exists_thickening_subset_forall_pos_of_continuousOn_open
      (ι := {k // k ∈ selected}) hK hU hKU
      (fun k ↦ hgU k.1)
      (fun p hp k ↦ hpos p hp k.1 k.2)
  let delta := delta0 / 2
  let C : Set (FiveNodeExternalReturnPoint κ) :=
    Metric.cthickening delta K
  have hdelta : 0 < delta := by
    dsimp [delta]
    linarith
  have hdeltaLt : delta < delta0 := by
    dsimp [delta]
    linarith
  have hCU : C ⊆ U :=
    (Metric.cthickening_subset_thickening'
      hdelta0 hdeltaLt K).trans htubeU
  have hCcompact : IsCompact C := hK.cthickening
  have hCne : C.Nonempty := by
    obtain ⟨p, hp⟩ := hKne
    exact ⟨p, Metric.self_subset_cthickening K hp⟩
  have hgC : ∀ k, ContinuousOn (g k) C := fun k ↦
    (hgU k).mono hCU
  have hCpos : ∀ p ∈ C, ∀ k ∈ selected, 0 < g k p := by
    intro p hp k hk
    exact htubePos p
      (Metric.cthickening_subset_thickening'
        hdelta0 hdeltaLt K hp) ⟨k, hk⟩
  have hselectedMin (k : {k // k ∈ selected}) :
      ∃ p ∈ C, IsMinOn (g k.1) C p :=
    hCcompact.exists_isMinOn hCne (hgC k.1)
  choose selectedPoint hselectedPoint hselectedIsMin using hselectedMin
  let m : {k // k ∈ selected} → ℝ := fun k ↦
    g k.1 (selectedPoint k)
  have hmpos (k : {k // k ∈ selected}) : 0 < m k :=
    hCpos (selectedPoint k) (hselectedPoint k) k.1 k.2
  have hmLower (k : {k // k ∈ selected})
      (p : FiveNodeExternalReturnPoint κ) (hp : p ∈ C) :
      m k ≤ g k.1 p :=
    hselectedIsMin k hp
  let k0 : ℝ := (∑ k : {k // k ∈ selected}, (m k)⁻¹)⁻¹
  have hsubtypeNonempty :
      (Finset.univ : Finset {k // k ∈ selected}).Nonempty := by
    obtain ⟨k, hk⟩ := hselected
    exact ⟨⟨k, hk⟩, Finset.mem_univ _⟩
  have hsumInvPos : 0 < ∑ k : {k // k ∈ selected}, (m k)⁻¹ :=
    Finset.sum_pos (fun k _ ↦ inv_pos.mpr (hmpos k))
      hsubtypeNonempty
  have hk0pos : 0 < k0 := inv_pos.mpr hsumInvPos
  have hk0le (k : {k // k ∈ selected}) : k0 ≤ m k := by
    have hterm : (m k)⁻¹ ≤ ∑ j : {j // j ∈ selected}, (m j)⁻¹ :=
      Finset.single_le_sum (fun j _ ↦ (inv_pos.mpr (hmpos j)).le)
        (Finset.mem_univ k)
    exact inv_le_of_inv_le₀ (hmpos k) hterm
  have hallMin (k : κ) : ∃ p ∈ C, IsMinOn (g k) C p :=
    hCcompact.exists_isMinOn hCne (hgC k)
  choose allPoint hallPoint hallIsMin using hallMin
  let ell : κ → ℝ := fun k ↦ g k (allPoint k)
  have hellLower (k : κ) (p : FiveNodeExternalReturnPoint κ)
      (hp : p ∈ C) : ell k ≤ g k p :=
    hallIsMin k hp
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

/-- Sequence-level consumer of the quantitative tube.  It proves eventual
oriented nonnegativity of the actual finite-external returned regular normal;
the unforced value and little-oh comparison are the only sequence inputs. -/
theorem eventually_oriented_nonneg_fiveNodeExternalReturnedRescaledRegularNormal_of_jointTube
    (lam : Fin 5 → ℝ) (eta : κ → ℝ) (C0 orientation : ℝ)
    (selected : Finset κ)
    {K : Set (FiveNodeExternalReturnPoint κ)} {delta k0 L : ℝ}
    (hk0 : 0 < k0) (hL : 0 ≤ L)
    (htubeRegular : ∀ p ∈ Metric.cthickening delta K,
      FiveNodeExternalReturnedJointRegular lam eta C0 p)
    (htubeSelected : ∀ p ∈ Metric.cthickening delta K,
      ∀ k ∈ selected,
        k0 ≤ orientation *
          (fderiv ℝ
            (fiveNodeExternalReturnedRescaledRegularNormalJoint
              lam eta C0) p) (fiveNodeExternalJointDirection k))
    (htubeAll : ∀ p ∈ Metric.cthickening delta K, ∀ k : κ,
      -L ≤ orientation *
        (fderiv ℝ
          (fiveNodeExternalReturnedRescaledRegularNormalJoint
            lam eta C0) p) (fiveNodeExternalJointDirection k))
    (w : ℕ → Fin 5 → ℝ) (E : ℕ → κ → ℝ)
    (hE : ∀ n k, 0 ≤ E n k)
    (hboxTube : ∀ᶠ n in atTop, ∀ Z : κ → ℝ,
      (∀ k, Z k ∈ Icc 0 (E n k)) →
        (w n, Z) ∈ Metric.cthickening delta K)
    (hzero : ∀ᶠ n in atTop,
      0 ≤ orientation *
        fiveNodeExternalReturnedRescaledRegularNormal
          lam eta (w n) C0 0)
    (hlittle : ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ n in atTop,
      (∑ k, if k ∈ selected then 0 else E n k) ≤
        epsilon * (∑ k, if k ∈ selected then E n k else 0)) :
    ∀ᶠ n in atTop,
      0 ≤ orientation *
        fiveNodeExternalReturnedRescaledRegularNormal
          lam eta (w n) C0 (E n) := by
  let stable : ℕ → ℝ := fun n ↦
    ∑ k, if k ∈ selected then 0 else E n k
  let neutral : ℕ → ℝ := fun n ↦
    ∑ k, if k ∈ selected then E n k else 0
  have hneutralNonneg (n : ℕ) : 0 ≤ neutral n :=
    Finset.sum_nonneg fun k _ ↦ by
      by_cases hk : k ∈ selected <;> simp [neutral, hk, hE n k]
  have habsorb : ∀ᶠ n in atTop,
      L * stable n ≤ k0 * neutral n := by
    by_cases hLzero : L = 0
    · filter_upwards [] with n
      rw [hLzero, zero_mul]
      exact mul_nonneg hk0.le (hneutralNonneg n)
    · have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hLzero)
      have hepsilon : 0 < k0 / L := div_pos hk0 hLpos
      filter_upwards [hlittle (k0 / L) hepsilon] with n hn
      calc
        L * stable n ≤ L * ((k0 / L) * neutral n) := by
          apply mul_le_mul_of_nonneg_left
          · simpa [stable, neutral] using hn
          · exact hL
        _ = k0 * neutral n := by field_simp [hLzero]
  filter_upwards [hboxTube, hzero, habsorb] with n hbox hzeroN habsorbN
  apply
    fiveNodeExternalReturnedRescaledRegularNormal_oriented_nonneg_of_commonBox
      lam eta (w n) C0 orientation (E n) selected
  · exact hE n
  · exact hzeroN
  · intro Z hZ
    exact (contDiffAt_fiveNodeExternalReturnedRescaledRegularNormal_of_jointRegular
      lam eta (w n) C0 (htubeRegular _ (hbox Z hZ))).of_le (by norm_num)
  · intro Z hZ k hk
    rw [←
      fderiv_fiveNodeExternalReturnedRescaledRegularNormalJoint_apply_external_eq_fixed
        lam eta C0 (w n) Z (htubeRegular _ (hbox Z hZ)) k]
    exact htubeSelected _ (hbox Z hZ) k hk
  · intro Z hZ k hk
    rw [←
      fderiv_fiveNodeExternalReturnedRescaledRegularNormalJoint_apply_external_eq_fixed
        lam eta C0 (w n) Z (htubeRegular _ (hbox Z hZ)) k]
    exact htubeAll _ (hbox Z hZ) k
  · simpa [stable, neutral] using habsorbN

end

end ProofProject
