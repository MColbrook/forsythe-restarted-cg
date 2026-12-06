module

public import ProofProject.TwoStepEnergy

@[expose] public section


/-!
# Compactness input for restart-two spectral orbits
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter Set

variable {ι : Type*} [Fintype ι]

def twoStepOrbitEnergy (lam : ι → ℝ) (y : ℕ → ι → ℝ) (k : ℕ) : ℝ :=
  twoMonicEnergy lam (spectralWeight (y k))

theorem twoStepOrbit_energy_pos {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1))) (k : ℕ) :
    0 < twoStepOrbitEnergy lam y k := by
  have h := hblock k
  dsimp [IsTwoStepSpectralBlock] at h
  exact h.2.2.2.1

theorem twoStepOrbit_energy_mono {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1))) :
    Monotone (twoStepOrbitEnergy lam y) := by
  apply monotone_nat_of_le_succ
  intro k
  exact twoStep_energy_mono (hblock k) (hblock (k + 1))

theorem twoStepOrbit_energy_le_spectral_bound {lam : ι → ℝ}
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1))) (k : ℕ) :
    twoStepOrbitEnergy lam y k ≤ ∑ i, lam i ^ 4 := by
  have hk := hblock k
  have hk' := hk
  dsimp [IsTwoStepSpectralBlock] at hk'
  obtain ⟨hy, hdet, -, -, -⟩ := hk'
  have hw : ∀ i, 0 ≤ spectralWeight (y k) i := fun i ↦ by
    exact sq_nonneg _
  calc
    twoStepOrbitEnergy lam y k ≤
        ∑ i, spectralWeight (y k) i * lam i ^ 4 := by
      exact twoMonicEnergy_le_fourthMoment hw hdet
    _ ≤ ∑ i, lam i ^ 4 := by
      apply Finset.sum_le_sum
      intro i _
      have hwi : spectralWeight (y k) i ≤ 1 := by
        calc
          spectralWeight (y k) i ≤ ∑ j, spectralWeight (y k) j := by
            exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (y k j)) (Finset.mem_univ i)
          _ = 1 := by simpa [spectralWeight] using hy
      nlinarith [sq_nonneg (lam i ^ 2)]

theorem twoStepOrbit_exists_energy_limit {lam : ι → ℝ}
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1))) :
    ∃ h : ℝ, 0 < h ∧
      Tendsto (twoStepOrbitEnergy lam y) atTop (𝓝 h) := by
  let H := twoStepOrbitEnergy lam y
  have hmono : Monotone H := twoStepOrbit_energy_mono hblock
  have hbdd : BddAbove (Set.range H) := by
    refine ⟨∑ i, lam i ^ 4, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact twoStepOrbit_energy_le_spectral_bound hblock k
  let h := sSup (Set.range H)
  have htend : Tendsto H atTop (𝓝 h) := tendsto_atTop_ciSup hmono hbdd
  refine ⟨h, ?_, htend⟩
  have h0 : H 0 ≤ h := (isLUB_ciSup hbdd).1 ⟨0, rfl⟩
  exact lt_of_lt_of_le (twoStepOrbit_energy_pos hblock 0) h0

theorem twoStepOrbit_sameParity_sqDistance_tendsto_zero {lam : ι → ℝ}
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1))) :
    Tendsto (fun k ↦ ∑ i, (y (k + 2) i - y k i) ^ 2) atTop (𝓝 0) := by
  obtain ⟨h, hh, hH⟩ := twoStepOrbit_exists_energy_limit hblock
  let H := twoStepOrbitEnergy lam y
  have hHs : Tendsto (fun k ↦ Real.sqrt (H k)) atTop (𝓝 (Real.sqrt h)) :=
    (Real.continuous_sqrt.tendsto h).comp hH
  have hHsucc : Tendsto (fun k ↦ Real.sqrt (H (k + 1))) atTop (𝓝 (Real.sqrt h)) :=
    hHs.comp (tendsto_add_atTop_nat 1)
  have hdiff : Tendsto (fun k ↦ Real.sqrt (H (k + 1)) - Real.sqrt (H k))
      atTop (𝓝 0) := by
    convert hHsucc.sub hHs using 1 <;> ring
  have hden : Tendsto (fun k ↦ 2 / Real.sqrt (H (k + 1))) atTop
      (𝓝 (2 / Real.sqrt h)) := by
    exact tendsto_const_nhds.div hHsucc (Real.sqrt_pos.2 hh).ne'
  have hprod : Tendsto
      (fun k ↦ (2 / Real.sqrt (H (k + 1))) *
        (Real.sqrt (H (k + 1)) - Real.sqrt (H k))) atTop (𝓝 0) := by
    convert hden.mul hdiff using 1 <;> ring
  apply hprod.congr'
  filter_upwards [] with k
  have hc := twoStep_same_parity_chord (hblock k) (hblock (k + 1))
  change Real.sqrt (H (k + 1)) - Real.sqrt (H k) =
    Real.sqrt (H (k + 1)) / 2 *
      ∑ i, (y (k + 2) i - y k i) ^ 2 at hc
  have hs := (Real.sqrt_pos.2 (twoStepOrbit_energy_pos hblock (k + 1))).ne'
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

end

end ProofProject
