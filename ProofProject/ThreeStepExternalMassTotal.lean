module

public import ProofProject.ThreeStepExternalMass

@[expose] public section


/-!
# Total summability outside the restart-three completion face

The variance estimate gives summability one coordinate at a time.  This file
packages the finite sum and its immediate vanishing consequence for both
parities.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter

variable {ι : Type*} [Fintype ι]

private theorem summable_finset_sum_of_summable
    {T : Finset ι} {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ T, Summable (f i)) :
    Summable (fun n ↦ ∑ i ∈ T, f i n) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i T)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- The total even squared mass outside the limiting completion is summable. -/
theorem threeStepOrbit_external_even_mass_summable
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {cEven cOdd : Fin 3 → ℝ} {H : ℝ}
    (hqEven : ∀ t : ℝ, Tendsto
      (fun n ↦ threeStepBlockProduct lam (y (2 * n)) (y (2 * n + 1)) t)
      atTop
      (nhds (threeStepLimitEval cEven t * threeStepLimitEval cOdd t)))
    (hH : Tendsto (threeStepOrbitEnergy lam y) atTop (nhds H)) :
    Summable (fun n ↦
      threeStepExternalMass lam cEven cOdd H (y (2 * n))) := by
  classical
  unfold threeStepExternalMass
  apply summable_finset_sum_of_summable
  intro i hi
  exact threeStepOrbit_external_even_weight_summable hblock hqEven hH i
    (Finset.mem_filter.mp hi).2

/-- The total odd squared mass outside the limiting completion is summable. -/
theorem threeStepOrbit_external_odd_mass_summable
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {cEven cOdd : Fin 3 → ℝ} {H : ℝ}
    (hqOdd : ∀ t : ℝ, Tendsto
      (fun n ↦ threeStepBlockProduct lam (y (2 * n + 1)) (y (2 * n + 2)) t)
      atTop
      (nhds (threeStepLimitEval cEven t * threeStepLimitEval cOdd t)))
    (hH : Tendsto (threeStepOrbitEnergy lam y) atTop (nhds H)) :
    Summable (fun n ↦
      threeStepExternalMass lam cEven cOdd H (y (2 * n + 1))) := by
  classical
  unfold threeStepExternalMass
  apply summable_finset_sum_of_summable
  intro i hi
  exact threeStepOrbit_external_odd_weight_summable hblock hqOdd hH i
    (Finset.mem_filter.mp hi).2

theorem threeStepOrbit_external_even_mass_tendsto_zero
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {cEven cOdd : Fin 3 → ℝ} {H : ℝ}
    (hqEven : ∀ t : ℝ, Tendsto
      (fun n ↦ threeStepBlockProduct lam (y (2 * n)) (y (2 * n + 1)) t)
      atTop
      (nhds (threeStepLimitEval cEven t * threeStepLimitEval cOdd t)))
    (hH : Tendsto (threeStepOrbitEnergy lam y) atTop (nhds H)) :
    Tendsto (fun n ↦
      threeStepExternalMass lam cEven cOdd H (y (2 * n))) atTop (nhds 0) :=
  (threeStepOrbit_external_even_mass_summable hblock hqEven hH).tendsto_atTop_zero

theorem threeStepOrbit_external_odd_mass_tendsto_zero
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {cEven cOdd : Fin 3 → ℝ} {H : ℝ}
    (hqOdd : ∀ t : ℝ, Tendsto
      (fun n ↦ threeStepBlockProduct lam (y (2 * n + 1)) (y (2 * n + 2)) t)
      atTop
      (nhds (threeStepLimitEval cEven t * threeStepLimitEval cOdd t)))
    (hH : Tendsto (threeStepOrbitEnergy lam y) atTop (nhds H)) :
    Tendsto (fun n ↦
      threeStepExternalMass lam cEven cOdd H (y (2 * n + 1))) atTop (nhds 0) :=
  (threeStepOrbit_external_odd_mass_summable hblock hqOdd hH).tendsto_atTop_zero

end

end ProofProject
