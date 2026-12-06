module

public import ProofProject.TwoStepOmegaCycle

@[expose] public section


/-!
# Uniform late nondegeneracy of restart-two orbits
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter

variable {ι : Type*} [Fintype ι]

theorem twoStepOrbit_eventually_det_ge
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1))) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ k in atTop, δ ≤ twoMomentDet lam (spectralWeight (y k)) := by
  by_contra hbound
  have hchoose (n : ℕ) : ∃ k : ℕ, n ≤ k ∧
      twoMomentDet lam (spectralWeight (y k)) < (1 : ℝ) / (n + 1) := by
    by_contra hnone
    push Not at hnone
    have hev : ∀ᶠ k in atTop,
        (1 : ℝ) / (n + 1) ≤ twoMomentDet lam (spectralWeight (y k)) := by
      filter_upwards [eventually_ge_atTop n] with k hk
      exact hnone k hk
    exact hbound ⟨(1 : ℝ) / (n + 1), by positivity, hev⟩
  choose φ hφge hφsmall using hchoose
  have hφtop : Tendsto φ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    exact ⟨N, fun n hn ↦ hn.trans (hφge n)⟩
  have hunit (n : ℕ) : ∑ i, y (φ n) i ^ 2 = 1 := (hblock (φ n)).1
  obtain ⟨yStar, θ, hθ, hyStar⟩ :=
    unitSequence_has_convergent_subsequence hunit
  have hψtop : Tendsto (fun n ↦ φ (θ n)) atTop atTop :=
    hφtop.comp hθ.tendsto_atTop
  have hynot : ¬ HasAtMostTwoActiveSpectralValues lam yStar :=
    twoStepOrbit_cluster_not_atMostTwo_of_tendsto hblock hψtop hyStar
  have hyunit : ∑ i, yStar i ^ 2 = 1 :=
    sum_sq_eq_one_of_tendsto (fun n ↦ hunit (θ n)) hyStar
  have hydet : twoMomentDet lam (spectralWeight yStar) ≠ 0 :=
    twoMomentDet_ne_zero_of_not_atMostTwo hyunit hynot
  have hdettend : Tendsto
      (fun n ↦ twoMomentDet lam (spectralWeight (y (φ (θ n))))) atTop
      (𝓝 (twoMomentDet lam (spectralWeight yStar))) :=
    tendsto_twoMomentDet_spectralWeight hyStar lam
  have hsmalltend : Tendsto (fun n ↦ (1 : ℝ) / (θ n + 1)) atTop (𝓝 0) := by
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      hθ.tendsto_atTop
    change Tendsto (fun n ↦ (1 : ℝ) / (θ n + 1)) atTop (𝓝 0) at ht
    exact ht
  have hdetzero : Tendsto
      (fun n ↦ twoMomentDet lam (spectralWeight (y (φ (θ n))))) atTop
      (𝓝 0) := by
    apply squeeze_zero
    · intro n
      have hu : ∑ i, spectralWeight (y (φ (θ n))) i = 1 := by
        simpa [spectralWeight] using hunit (θ n)
      exact twoMomentDet_nonneg (fun i ↦ sq_nonneg _) hu
    · intro n
      exact (hφsmall (θ n)).le
    · exact hsmalltend
  exact hydet (tendsto_nhds_unique hdettend hdetzero)

end

end ProofProject
