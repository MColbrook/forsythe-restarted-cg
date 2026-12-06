module

public import ProofProject.RegularWeightCompact
public import ProofProject.TwoStepUniform

@[expose] public section


/-!
# Uniform late regularity of an exact restart-two orbit

The actual orbit eventually lies in a compact transition set with doubled
determinant and energy margins.  Those doubled margins are reserved for the
endpoint-uniform stability radius used by the retracted pseudo-orbit.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem spectralWeight_mem_stdSimplex_of_twoStepOrbit
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
    (k : ℕ) : spectralWeight (y k) ∈ stdSimplex ℝ ι := by
  exact ⟨fun i ↦ sq_nonneg _, by
    simpa [spectralWeight] using (hblock k).1⟩

theorem twoStepOrbit_eventually_even_mem_strong_transitionCompact
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1))) :
    ∃ delta energy : ℝ, 0 < delta ∧ 0 < energy ∧
      ∀ᶠ n in atTop,
        spectralWeight (y (2 * n)) ∈
          twoStepTransitionCompact lam (2 * delta) (2 * energy) := by
  obtain ⟨d, hd, hdet⟩ := twoStepOrbit_eventually_det_ge hblock
  obtain ⟨h, hh, hH⟩ := twoStepOrbit_exists_energy_limit hblock
  have henergy : ∀ᶠ k in atTop,
      h / 2 ≤ twoStepOrbitEnergy lam y k := by
    apply hH.eventually
    exact eventually_ge_nhds (by linarith)
  have heven : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
    (strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop
  have hodd : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
    ((strictMono_id.const_mul (by omega : 0 < 2)).add_const 1).tendsto_atTop
  have hdetEven := heven.eventually hdet
  have hdetOdd := hodd.eventually hdet
  have henergyEven := heven.eventually henergy
  have henergyOdd := hodd.eventually henergy
  refine ⟨d / 2, h / 4, half_pos hd, by positivity, ?_⟩
  filter_upwards [hdetEven, hdetOdd, henergyEven, henergyOdd] with
      n hdE hdO hHE hHO
  have hregE : spectralWeight (y (2 * n)) ∈
      twoStepRegularCompact lam d (h / 2) :=
    ⟨⟨spectralWeight_mem_stdSimplex_of_twoStepOrbit hblock (2 * n), hdE⟩,
      by simpa [twoStepOrbitEnergy] using hHE⟩
  have hregO : spectralWeight (y (2 * n + 1)) ∈
      twoStepRegularCompact lam d (h / 2) :=
    ⟨⟨spectralWeight_mem_stdSimplex_of_twoStepOrbit hblock (2 * n + 1), hdO⟩,
      by simpa [twoStepOrbitEnergy] using hHO⟩
  have htransition : spectralWeight (y (2 * n)) ∈
      twoStepTransitionCompact lam d (h / 2) := by
    refine ⟨hregE, ?_⟩
    change twoStepWeightMap lam (spectralWeight (y (2 * n))) ∈
      twoStepRegularCompact lam d (h / 2)
    rw [← spectralWeight_eq_twoStepWeightMap (hblock (2 * n))]
    exact hregO
  simpa only [show 2 * (d / 2) = d by ring,
    show 2 * (h / 4) = h / 2 by ring] using htransition

end

end ProofProject
