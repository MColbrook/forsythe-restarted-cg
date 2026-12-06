module

public import ProofProject.ThreeStepOmega
public import ProofProject.ThreeStepContinuity
public import ProofProject.TwoStepContinuity

@[expose] public section


/-!
# Uniform late nondegeneracy of restart-three orbits

Every cluster point uses more than three spectral values, hence its
degree-three moment Gram determinant is nonzero.  Compactness of the signed
unit cube upgrades that pointwise omega-limit fact to one positive determinant
lower bound on the whole tail.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter

variable {ι : Type*} [Fintype ι]

theorem threeStepOrbit_eventually_det_ge
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop,
      δ ≤ (finiteMomentGram 3 lam (spectralWeight (y k))).det := by
  by_contra hbound
  have hchoose (n : ℕ) : ∃ k : ℕ, n ≤ k ∧
      (finiteMomentGram 3 lam (spectralWeight (y k))).det <
        (1 : ℝ) / (n + 1) := by
    by_contra hnone
    push Not at hnone
    have hev : ∀ᶠ k in atTop,
        (1 : ℝ) / (n + 1) ≤
          (finiteMomentGram 3 lam (spectralWeight (y k))).det := by
      filter_upwards [eventually_ge_atTop n] with k hk
      exact hnone k hk
    exact hbound ⟨(1 : ℝ) / (n + 1), by positivity, hev⟩
  choose φ hφge hφsmall using hchoose
  have hφtop : Tendsto φ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    exact ⟨N, fun n hn ↦ hn.trans (hφge n)⟩
  have hunit (n : ℕ) : ∑ i, y (φ n) i ^ 2 = 1 :=
    isThreeStepSpectralBlock_source_unit (hblock (φ n))
  obtain ⟨yStar, θ, hθ, hyStar⟩ :=
    unitSequence_has_convergent_subsequence hunit
  have hψtop : Tendsto (fun n ↦ φ (θ n)) atTop atTop :=
    hφtop.comp hθ.tendsto_atTop
  have hynot : ¬ HasAtMostThreeActiveSpectralValues lam yStar :=
    threeStepOrbit_cluster_not_atMostThree_of_tendsto hblock hψtop hyStar
  have hyunit : ∑ i, yStar i ^ 2 = 1 :=
    sum_sq_eq_one_of_tendsto (fun n ↦ hunit (θ n)) hyStar
  have hydet : (finiteMomentGram 3 lam (spectralWeight yStar)).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_not_atMostThree hyunit hynot
  have hdettend : Tendsto
      (fun n ↦ (finiteMomentGram 3 lam
        (spectralWeight (y (φ (θ n))))).det) atTop
      (𝓝 ((finiteMomentGram 3 lam (spectralWeight yStar)).det)) :=
    (continuous_det_finiteMomentGram_spectralWeight 3 lam).continuousAt.tendsto.comp
      hyStar
  have hsmalltend : Tendsto (fun n ↦ (1 : ℝ) / (θ n + 1)) atTop (𝓝 0) := by
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      hθ.tendsto_atTop
    change Tendsto (fun n ↦ (1 : ℝ) / (θ n + 1)) atTop (𝓝 0) at ht
    exact ht
  have hdetzero : Tendsto
      (fun n ↦ (finiteMomentGram 3 lam
        (spectralWeight (y (φ (θ n))))).det) atTop (𝓝 0) := by
    apply squeeze_zero
    · intro n
      exact (isThreeStepSpectralBlock_gram_posDef
        (hblock (φ (θ n)))).det_pos.le
    · intro n
      exact (hφsmall (θ n)).le
    · exact hsmalltend
  exact hydet (tendsto_nhds_unique hdettend hdetzero)

end

end ProofProject
