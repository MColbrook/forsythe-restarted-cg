module

public import ProofProject.ThreeStepLimitFactors

@[expose] public section


/-!
# Vanishing same-parity chords for restart three
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter

variable {ι : Type*} [Fintype ι]

/-- Consecutive points on either parity have vanishing squared chord length. -/
theorem threeStepOrbit_sameParity_sqDistance_tendsto_zero
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) :
    Tendsto (fun k ↦ ∑ i, (y (k + 2) i - y k i) ^ 2)
      atTop (nhds 0) := by
  obtain ⟨Hlim, hHlimPos, hHlim⟩ :=
    threeStepOrbit_exists_energy_limit hblock
  let H := threeStepOrbitEnergy lam y
  have hHs : Tendsto (fun k ↦ Real.sqrt (H k)) atTop
      (nhds (Real.sqrt Hlim)) :=
    (Real.continuous_sqrt.tendsto Hlim).comp hHlim
  have hHsucc : Tendsto (fun k ↦ Real.sqrt (H (k + 1))) atTop
      (nhds (Real.sqrt Hlim)) :=
    hHs.comp (tendsto_add_atTop_nat 1)
  have hdiff : Tendsto
      (fun k ↦ Real.sqrt (H (k + 1)) - Real.sqrt (H k))
      atTop (nhds 0) := by
    convert hHsucc.sub hHs using 1 <;> ring
  have hden : Tendsto (fun k ↦ 2 / Real.sqrt (H (k + 1))) atTop
      (nhds (2 / Real.sqrt Hlim)) :=
    tendsto_const_nhds.div hHsucc (Real.sqrt_pos.2 hHlimPos).ne'
  have hprod : Tendsto
      (fun k ↦ (2 / Real.sqrt (H (k + 1))) *
        (Real.sqrt (H (k + 1)) - Real.sqrt (H k)))
      atTop (nhds 0) := by
    convert hden.mul hdiff using 1 <;> ring
  apply hprod.congr'
  filter_upwards [] with k
  have hc := threeStep_same_parity_chord (hblock k) (hblock (k + 1))
  change Real.sqrt (H (k + 1)) - Real.sqrt (H k) =
    Real.sqrt (H (k + 1)) / 2 *
      ∑ i, (y (k + 2) i - y k i) ^ 2 at hc
  have hs :=
    (Real.sqrt_pos.2 (threeStepOrbit_energy_pos hblock (k + 1))).ne'
  symm
  calc
    ∑ i, (y (k + 2) i - y k i) ^ 2 =
        (2 * (Real.sqrt (H (k + 1)) - Real.sqrt (H k))) /
          Real.sqrt (H (k + 1)) := by
      apply (eq_div_iff hs).2
      nlinarith [hc]
    _ = (2 / Real.sqrt (H (k + 1))) *
        (Real.sqrt (H (k + 1)) - Real.sqrt (H k)) := by
      field_simp [hs]

/-- Vector-valued same-parity differences tend to zero. -/
theorem threeStepOrbit_sameParity_difference_tendsto_zero
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) :
    Tendsto (fun k ↦ y (k + 2) - y k) atTop (nhds 0) := by
  apply tendsto_pi_nhds.2
  intro i
  have hsq : Tendsto (fun k ↦ (y (k + 2) i - y k i) ^ 2)
      atTop (nhds 0) := by
    apply squeeze_zero (fun k ↦ sq_nonneg (y (k + 2) i - y k i))
    · intro k
      exact Finset.single_le_sum
        (fun j _ ↦ sq_nonneg (y (k + 2) j - y k j))
        (Finset.mem_univ i)
    · exact threeStepOrbit_sameParity_sqDistance_tendsto_zero hblock
  have habs : Tendsto (fun k ↦ |y (k + 2) i - y k i|)
      atTop (nhds 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    change Tendsto
      (fun k ↦ Real.sqrt ((y (k + 2) i - y k i) ^ 2)) atTop
      (nhds (Real.sqrt 0)) at hsqrt
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsqrt
  simpa [Pi.sub_apply] using (tendsto_zero_iff_abs_tendsto_zero _).2 habs

end

end ProofProject
