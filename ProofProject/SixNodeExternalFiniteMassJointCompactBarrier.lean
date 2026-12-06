module

public import ProofProject.SixNodeExternalFiniteMassJointDerivatives

@[expose] public section


/-!
# Compact-uniform selected-coordinate barrier for six-node external mass

Strict one-node response signs on a compact moving core/root family persist
on one common joint tube.  Within that tube, selected good-side neutral
coordinates can be turned on while all other coordinates—including stable
external modes on either side—remain fixed.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Joint regularity is independent of the endpoint at which the returned
affine normal is evaluated. -/
theorem sixNodeExternalReturnedJointRegular_endpoint_iff
    (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (w : Fin 6 → ℝ) (E : κ → ℝ) (t s : ℝ) :
    SixNodeExternalReturnedJointRegular lam eta ((w, t), E) ↔
      SixNodeExternalReturnedJointRegular lam eta ((w, s), E) := by
  rfl

/-- A compact family of strictly positive selected joint external partials
has a single regular tube on which every selected partial stays positive.
The compact set may simultaneously vary the core weight, endpoint, and
background external masses. -/
theorem IsCompact.exists_thickening_sixNodeExternal_joint_selected_partial_pos
    {lam : Fin 6 → ℝ} (eta : κ → ℝ)
    (hlam : Function.Injective lam) {S : Finset κ}
    {K U : Set (SixNodeExternalReturnPoint κ)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hregular : ∀ p ∈ U,
      SixNodeExternalReturnedJointRegular lam eta p)
    (hpos : ∀ p ∈ K, ∀ k ∈ S,
      0 < (fderiv ℝ
        (sixNodeExternalReturnedNormalJointEval lam eta) p)
          (sixNodeExternalJointDirection k)) :
    ∃ delta : ℝ, 0 < delta ∧
      Metric.thickening delta K ⊆ U ∧
      ∀ p ∈ Metric.thickening delta K, ∀ k ∈ S,
        0 < (fderiv ℝ
          (sixNodeExternalReturnedNormalJointEval lam eta) p)
            (sixNodeExternalJointDirection k) := by
  let g : {k // k ∈ S} → SixNodeExternalReturnPoint κ → ℝ :=
    fun k p ↦ (fderiv ℝ
      (sixNodeExternalReturnedNormalJointEval lam eta) p)
        (sixNodeExternalJointDirection k.1)
  have hg : ∀ k, ContinuousOn (g k) U := by
    intro k
    exact continuousOn_sixNodeExternalReturnedNormalJointEval_fderiv_apply
      eta hlam hregular k.1
  obtain ⟨delta, hdelta, htubeU, htubePos⟩ :=
    IsCompact.exists_thickening_subset_forall_pos_of_continuousOn_open
      (ι := {k // k ∈ S}) hK hU hKU hg
        (fun p hp k ↦ hpos p hp k.1 k.2)
  exact ⟨delta, hdelta, htubeU,
    fun p hp k hk ↦ htubePos p hp ⟨k, hk⟩⟩

/-- Compact-uniform analytic consumer for the lower or upper endpoint.
At a fixed member of the moving core/endpoint family, turn on only selected
good-side coordinates. Stable background coordinates are unchanged. If
the entire coordinate box lies in the common regular tube and its joint
selected partials are nonnegative, the returned endpoint normal
can only increase. -/
theorem sixNodeExternalReturnedNormalJointEval_le_of_selected_box
    {lam : Fin 6 → ℝ} (eta : κ → ℝ)
    (hlam : Function.Injective lam) {S : Finset κ}
    (w : Fin 6 → ℝ) (t : ℝ) {E₀ E₁ : κ → ℝ}
    (hE : ∀ k, E₀ k ≤ E₁ k)
    (hfixedBackground : ∀ k ∉ S, E₁ k = E₀ k)
    (hregular : ∀ E : κ → ℝ,
      (∀ k, E k ∈ Icc (E₀ k) (E₁ k)) →
        SixNodeExternalReturnedJointRegular lam eta ((w, t), E))
    (hpartial : ∀ E : κ → ℝ,
      (∀ k, E k ∈ Icc (E₀ k) (E₁ k)) →
      ∀ k ∈ S,
        0 ≤ (fderiv ℝ
          (sixNodeExternalReturnedNormalJointEval lam eta) ((w, t), E))
            (sixNodeExternalJointDirection k)) :
    sixNodeExternalReturnedNormalJointEval lam eta ((w, t), E₀) ≤
      sixNodeExternalReturnedNormalJointEval lam eta ((w, t), E₁) := by
  change sixNodeExternalReturnedNormalChartEval lam eta w t E₀ ≤
    sixNodeExternalReturnedNormalChartEval lam eta w t E₁
  apply sixNodeExternalReturnedNormalChartEval_le_of_selected_box
    eta w t hlam hE hfixedBackground
  · intro E hbox
    exact (hregular E hbox).2.2
  · intro E hbox k hk
    rw [←
      fderiv_sixNodeExternalReturnedNormalJointEval_apply_external_eq_fixed
        eta w t E hlam (hregular E hbox) k]
    exact hpartial E hbox k hk

/-- One common positive-partial tube immediately supplies all fixed-base
selected-coordinate comparisons whose coordinate boxes remain in that
tube.  This is the finite-mass continuation statement used after compact
Jacobi-chart endpoint signs. -/
theorem sixNodeExternalReturnedNormalJointEval_le_of_selected_box_in_tube
    {lam : Fin 6 → ℝ} (eta : κ → ℝ)
    (hlam : Function.Injective lam) {S : Finset κ}
    {K : Set (SixNodeExternalReturnPoint κ)} {delta : ℝ}
    (htubeRegular : ∀ p ∈ Metric.thickening delta K,
      SixNodeExternalReturnedJointRegular lam eta p)
    (htubePos : ∀ p ∈ Metric.thickening delta K, ∀ k ∈ S,
      0 < (fderiv ℝ
        (sixNodeExternalReturnedNormalJointEval lam eta) p)
          (sixNodeExternalJointDirection k))
    (w : Fin 6 → ℝ) (t : ℝ) {E₀ E₁ : κ → ℝ}
    (hE : ∀ k, E₀ k ≤ E₁ k)
    (hfixedBackground : ∀ k ∉ S, E₁ k = E₀ k)
    (hboxTube : ∀ E : κ → ℝ,
      (∀ k, E k ∈ Icc (E₀ k) (E₁ k)) →
        ((w, t), E) ∈ Metric.thickening delta K) :
    sixNodeExternalReturnedNormalJointEval lam eta ((w, t), E₀) ≤
      sixNodeExternalReturnedNormalJointEval lam eta ((w, t), E₁) := by
  apply sixNodeExternalReturnedNormalJointEval_le_of_selected_box
    eta hlam w t hE hfixedBackground
  · intro E hbox
    exact htubeRegular _ (hboxTube E hbox)
  · intro E hbox k hk
    exact (htubePos _ (hboxTube E hbox) k hk).le

end

end ProofProject
