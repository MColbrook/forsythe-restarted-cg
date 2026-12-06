module

public import ProofProject.ThreeStepLimitChord

@[expose] public section


/-!
# Localization of restart-three cluster points

The exact two-block recurrence and the vanishing same-parity chord imply
that every active cluster coordinate has limiting multiplier one.  Thus its
spectral value lies on the fixed degree-six completion polynomial.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter

variable {ι : Type*} [Fintype ι]

/-- Abstract multiplier-one lemma along any cofinal subsequence. -/
theorem threeStepOrbit_cluster_active_twoBlockProduct_eq_energy
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {H : ℝ} (hHpos : 0 < H)
    (hH : Tendsto (threeStepOrbitEnergy lam y) atTop (nhds H))
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop)
    {u : ι → ℝ} (hu : Tendsto (fun n ↦ y (ψ n)) atTop (nhds u))
    (i : ι) (hui : u i ≠ 0) {Q : ℝ}
    (hq : Tendsto
      (fun n ↦ threeStepBlockProduct lam (y (ψ n)) (y (ψ n + 1)) (lam i))
      atTop (nhds Q)) :
    Q = H := by
  let E := threeStepOrbitEnergy lam y
  have hdiff :=
    (threeStepOrbit_sameParity_difference_tendsto_zero hblock).comp hψ
  have hunext : Tendsto (fun n ↦ y (ψ n + 2)) atTop (nhds u) := by
    have hadd := hdiff.add hu
    convert hadd using 1
    · ext n i
      simp [Pi.sub_apply]
    · simp
  have hE0 : Tendsto (fun n ↦ E (ψ n)) atTop (nhds H) := hH.comp hψ
  have hE1 : Tendsto (fun n ↦ E (ψ n + 1)) atTop (nhds H) := by
    exact hH.comp ((tendsto_add_atTop_nat 1).comp hψ)
  have hden : Tendsto
      (fun n ↦ Real.sqrt (E (ψ n) * E (ψ n + 1)))
      atTop (nhds H) := by
    have hsqrt := (Real.continuous_sqrt.tendsto (H * H)).comp (hE0.mul hE1)
    have hval : Real.sqrt (H * H) = H := by
      rw [show H * H = H ^ 2 by ring, Real.sqrt_sq_eq_abs,
        abs_of_pos hHpos]
    change Tendsto
      (fun n ↦ Real.sqrt (E (ψ n) * E (ψ n + 1))) atTop
        (nhds (Real.sqrt (H * H))) at hsqrt
    rw [hval] at hsqrt
    exact hsqrt
  have hleft : Tendsto
      (fun n ↦ y (ψ n + 2) i *
        Real.sqrt (E (ψ n) * E (ψ n + 1)))
      atTop (nhds (u i * H)) :=
    (tendsto_pi_nhds.1 hunext i).mul hden
  have hright : Tendsto
      (fun n ↦ threeStepBlockProduct lam (y (ψ n)) (y (ψ n + 1)) (lam i) *
        y (ψ n) i)
      atTop (nhds (Q * u i)) :=
    hq.mul (tendsto_pi_nhds.1 hu i)
  have heq : ∀ n,
      y (ψ n + 2) i * Real.sqrt (E (ψ n) * E (ψ n + 1)) =
        threeStepBlockProduct lam (y (ψ n)) (y (ψ n + 1)) (lam i) *
          y (ψ n) i := by
    intro n
    have hrec := threeStep_two_block_recurrence
      (hblock (ψ n)) (hblock (ψ n + 1)) i
    have hdenne : Real.sqrt (E (ψ n) * E (ψ n + 1)) ≠ 0 := by
      apply (Real.sqrt_pos.2 ?_).ne'
      exact mul_pos (threeStepOrbit_energy_pos hblock (ψ n))
        (threeStepOrbit_energy_pos hblock (ψ n + 1))
    apply (eq_div_iff hdenne).mp
    simpa [E, threeStepOrbitEnergy, Nat.add_assoc] using hrec
  have hlimEq : u i * H = Q * u i :=
    tendsto_nhds_unique hleft
      (hright.congr' (Eventually.of_forall fun n ↦ (heq n).symm))
  apply (mul_left_cancel₀ hui)
  simpa [mul_comm] using hlimEq.symm

theorem threeStepOrbit_evenCluster_active_completion
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {cEven cOdd : Fin 3 → ℝ} {H : ℝ} (hHpos : 0 < H)
    (hH : Tendsto (threeStepOrbitEnergy lam y) atTop (nhds H))
    (hqEven : ∀ t : ℝ, Tendsto
      (fun n ↦ threeStepBlockProduct lam (y (2 * n)) (y (2 * n + 1)) t)
      atTop (nhds (threeStepLimitEval cEven t * threeStepLimitEval cOdd t)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {u : ι → ℝ}
    (hu : Tendsto (fun n ↦ y (2 * φ n)) atTop (nhds u)) :
    threeStepActiveSpectralValues lam u ⊆
      threeStepCompletionValues lam cEven cOdd H := by
  intro t ht
  rw [threeStepActiveSpectralValues, Finset.mem_image] at ht
  obtain ⟨i, hi, rfl⟩ := ht
  rw [threeStepCompletionValues, Finset.mem_image]
  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
  have hui : u i ≠ 0 := (Finset.mem_filter.mp hi).2
  have hq : Tendsto
      (fun n ↦ threeStepBlockProduct lam (y (2 * φ n))
        (y (2 * φ n + 1)) (lam i)) atTop
      (nhds (threeStepLimitEval cEven (lam i) *
        threeStepLimitEval cOdd (lam i))) :=
    (hqEven (lam i)).comp hφ.tendsto_atTop
  exact threeStepOrbit_cluster_active_twoBlockProduct_eq_energy
    hblock hHpos hH
      ((hφ.const_mul (by omega : 0 < 2)).tendsto_atTop) hu i hui hq

theorem threeStepOrbit_oddCluster_active_completion
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {cEven cOdd : Fin 3 → ℝ} {H : ℝ} (hHpos : 0 < H)
    (hH : Tendsto (threeStepOrbitEnergy lam y) atTop (nhds H))
    (hqOdd : ∀ t : ℝ, Tendsto
      (fun n ↦ threeStepBlockProduct lam (y (2 * n + 1)) (y (2 * n + 2)) t)
      atTop (nhds (threeStepLimitEval cEven t * threeStepLimitEval cOdd t)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {u : ι → ℝ}
    (hu : Tendsto (fun n ↦ y (2 * φ n + 1)) atTop (nhds u)) :
    threeStepActiveSpectralValues lam u ⊆
      threeStepCompletionValues lam cEven cOdd H := by
  intro t ht
  rw [threeStepActiveSpectralValues, Finset.mem_image] at ht
  obtain ⟨i, hi, rfl⟩ := ht
  rw [threeStepCompletionValues, Finset.mem_image]
  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
  have hui : u i ≠ 0 := (Finset.mem_filter.mp hi).2
  have hq : Tendsto
      (fun n ↦ threeStepBlockProduct lam (y (2 * φ n + 1))
        (y (2 * φ n + 2)) (lam i)) atTop
      (nhds (threeStepLimitEval cEven (lam i) *
        threeStepLimitEval cOdd (lam i))) :=
    (hqOdd (lam i)).comp hφ.tendsto_atTop
  exact threeStepOrbit_cluster_active_twoBlockProduct_eq_energy
    hblock hHpos hH
      (((hφ.const_mul (by omega : 0 < 2)).add_const 1).tendsto_atTop)
      hu i hui (by simpa [Nat.add_assoc] using hq)

theorem threeStepOrbit_evenCluster_active_values_card_le_six
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {cEven cOdd : Fin 3 → ℝ} {H : ℝ} (hHpos : 0 < H)
    (hH : Tendsto (threeStepOrbitEnergy lam y) atTop (nhds H))
    (hqEven : ∀ t : ℝ, Tendsto
      (fun n ↦ threeStepBlockProduct lam (y (2 * n)) (y (2 * n + 1)) t)
      atTop (nhds (threeStepLimitEval cEven t * threeStepLimitEval cOdd t)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {u : ι → ℝ}
    (hu : Tendsto (fun n ↦ y (2 * φ n)) atTop (nhds u)) :
    (threeStepActiveSpectralValues lam u).card ≤ 6 :=
  (Finset.card_le_card
    (threeStepOrbit_evenCluster_active_completion
      hblock hHpos hH hqEven hφ hu)).trans
    (threeStepCompletionValues_card_le_six lam cEven cOdd H)

theorem threeStepOrbit_oddCluster_active_values_card_le_six
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {cEven cOdd : Fin 3 → ℝ} {H : ℝ} (hHpos : 0 < H)
    (hH : Tendsto (threeStepOrbitEnergy lam y) atTop (nhds H))
    (hqOdd : ∀ t : ℝ, Tendsto
      (fun n ↦ threeStepBlockProduct lam (y (2 * n + 1)) (y (2 * n + 2)) t)
      atTop (nhds (threeStepLimitEval cEven t * threeStepLimitEval cOdd t)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {u : ι → ℝ}
    (hu : Tendsto (fun n ↦ y (2 * φ n + 1)) atTop (nhds u)) :
    (threeStepActiveSpectralValues lam u).card ≤ 6 :=
  (Finset.card_le_card
    (threeStepOrbit_oddCluster_active_completion
      hblock hHpos hH hqOdd hφ hu)).trans
    (threeStepCompletionValues_card_le_six lam cEven cOdd H)

end

end ProofProject
