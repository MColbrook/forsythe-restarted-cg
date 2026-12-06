module

public import ProofProject.ThreeStepCompletionExternalModes
public import ProofProject.FiveNodeCompletionActualMultiplierExpansion

@[expose] public section


/-!
# Quadratic exterior mass on a five-node completion tail

This isolates the consequence from all later moving-root and
transverse modules, so every quadratic face comparison can reuse it without
creating an import cycle.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In the nonempty-neutral branch, all mass outside the completion is
quadratic in the remaining even energy defect. -/
theorem eventually_fiveNodeCompletion_outsideMass_quadratic_for_pseudodefect
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      weightOutsideMass data.completion (spectralWeight (y (2 * n))) ≤
        K * fiveNodeCompletionEnergyDefect data n ^ 2 := by
  obtain ⟨K0, hK0, hneutralMass⟩ :=
    data.neutral_even_mass_quadratic hblock hnonzero
  have hstableMass :=
    data.stable_even_mass_isLittleO_neutral_even_mass
      hblock hnonzero hneutral 1 (by norm_num)
  let K := 2 * K0 / data.energy
  have hK : 0 < K := div_pos (mul_pos (by norm_num) hK0) data.energy_pos
  refine ⟨K, hK, ?_⟩
  filter_upwards [hneutralMass, hstableMass] with n hn hs
  let E := threeStepOrbitEnergy lam y (2 * n)
  let a := Real.sqrt data.energy
  let b := Real.sqrt E
  let X := fiveNodeCompletionEnergyDefect data n
  have hmono : Monotone (threeStepOrbitEnergy lam y) :=
    threeStepOrbit_energy_mono hblock
  have hEH : E ≤ data.energy := by
    dsimp only [E]
    apply ge_of_tendsto data.energy_tendsto
    exact eventually_atTop.mpr ⟨2 * n, fun m hm ↦ hmono hm⟩
  have hE0 : 0 ≤ E := (threeStepOrbit_energy_pos hblock (2 * n)).le
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = data.energy := Real.sq_sqrt data.energy_pos.le
  have hb2 : b ^ 2 = E := Real.sq_sqrt hE0
  have hX : X = (a - b) * (a + b) := by
    dsimp only [X, fiveNodeCompletionEnergyDefect]
    change data.energy - E = (a - b) * (a + b)
    rw [← ha2, ← hb2]
    ring
  have hden : data.energy ≤ (a + b) ^ 2 := by
    rw [← ha2]
    nlinarith
  have hsqrtSq : data.energy * (a - b) ^ 2 ≤ X ^ 2 := by
    calc
      data.energy * (a - b) ^ 2 ≤
          (a + b) ^ 2 * (a - b) ^ 2 :=
        mul_le_mul_of_nonneg_right hden (sq_nonneg _)
      _ = X ^ 2 := by rw [hX]; ring
  have hneutralEnergy :
      threeStepCompletionNeutralMass data (y (2 * n)) ≤
        (K0 / data.energy) * X ^ 2 := by
    calc
      threeStepCompletionNeutralMass data (y (2 * n)) ≤
          K0 * (a - b) ^ 2 := by
        simpa [a, b, E] using hn
      _ ≤ (K0 / data.energy) * X ^ 2 := by
        rw [show (K0 / data.energy) * X ^ 2 =
          (K0 * X ^ 2) / data.energy by ring]
        apply (le_div_iff₀ data.energy_pos).2
        calc
          K0 * (a - b) ^ 2 * data.energy =
              K0 * (data.energy * (a - b) ^ 2) := by ring
          _ ≤ K0 * X ^ 2 :=
            mul_le_mul_of_nonneg_left hsqrtSq hK0.le
  rw [data.outsideMass_eq_stableMass_add_neutralMass hblock hnonzero]
  calc
    threeStepCompletionStableMass data (y (2 * n)) +
          threeStepCompletionNeutralMass data (y (2 * n)) ≤
        2 * threeStepCompletionNeutralMass data (y (2 * n)) := by
      have hs' : threeStepCompletionStableMass data (y (2 * n)) ≤
          threeStepCompletionNeutralMass data (y (2 * n)) := by
        simpa using hs
      linarith
    _ ≤ 2 * ((K0 / data.energy) * X ^ 2) :=
      mul_le_mul_of_nonneg_left hneutralEnergy (by norm_num)
    _ = K * fiveNodeCompletionEnergyDefect data n ^ 2 := by
      dsimp only [K, X]
      ring

end

end ProofProject
