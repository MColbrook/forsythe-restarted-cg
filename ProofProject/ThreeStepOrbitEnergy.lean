module

public import ProofProject.ThreeStepDynamics

@[expose] public section


/-!
# Orbit-level restart-three energy
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter

variable {ι : Type*} [Fintype ι]

def threeStepOrbitEnergy (lam : ι → ℝ) (y : ℕ → ι → ℝ) (k : ℕ) : ℝ :=
  threeStepEnergy lam (y k)

theorem threeStep_energy_variance_sum {lam y z u : ι → ℝ}
    (hyz : IsThreeStepSpectralBlock lam y z)
    (hzu : IsThreeStepSpectralBlock lam z u) :
    ∑ i, spectralWeight y i *
        (threeStepBlockProduct lam y z (lam i) - threeStepEnergy lam z) ^ 2 =
      threeStepEnergy lam z * (threeStepEnergy lam z - threeStepEnergy lam y) := by
  let w := spectralWeight y
  let q : ι → ℝ := fun i ↦ threeStepBlockProduct lam y z (lam i)
  let H := threeStepEnergy lam y
  let J := threeStepEnergy lam z
  have hwsum : ∑ i, w i = 1 := by
    simpa [w, spectralWeight] using isThreeStepSpectralBlock_source_unit hyz
  have hmean : ∑ i, w i * q i = H := by
    simpa [w, q, H] using threeStep_product_mean hyz
  have hsecond : ∑ i, w i * q i ^ 2 = H * J := by
    simpa [w, q, H, J] using threeStep_product_second_moment hyz
  change ∑ i, w i * (q i - J) ^ 2 = J * (J - H)
  rw [weighted_centered_sq_sum, hsecond, hmean, hwsum]
  ring

theorem threeStepOrbit_energy_pos
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) (k : ℕ) :
    0 < threeStepOrbitEnergy lam y k := by
  exact isThreeStepSpectralBlock_energy_pos (hblock k)

theorem threeStepOrbit_energy_mono
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) :
    Monotone (threeStepOrbitEnergy lam y) := by
  intro k l hkl
  induction l, hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih =>
      exact ih.trans (threeStep_energy_mono (hblock l) (hblock (l + 1)))

theorem threeStepEnergy_le_sixthMoment {lam y z : ι → ℝ}
    (h : IsThreeStepSpectralBlock lam y z) :
    threeStepEnergy lam y ≤ ∑ i, spectralWeight y i * lam i ^ 6 := by
  have hdet : (finiteMomentGram 3 lam (spectralWeight y)).det ≠ 0 :=
    ((isThreeStepSpectralBlock_gram_posDef h).det_pos).ne'
  have hmin := generalMonicEnergy_minimal 3 lam (spectralWeight y)
    (0 : Fin 3 → ℝ) hdet (fun i ↦ sq_nonneg (y i))
  change generalMonicEnergy 3 lam (spectralWeight y)
      (generalMonicCoefficients 3 lam (spectralWeight y)) ≤ _
  calc
    _ ≤ generalMonicEnergy 3 lam (spectralWeight y) (0 : Fin 3 → ℝ) := hmin
    _ = ∑ i, spectralWeight y i * lam i ^ 6 := by
      have hzero (t : ℝ) : lowerPolynomialEval (0 : Fin 3 → ℝ) t = 0 := by
        unfold lowerPolynomialEval
        simp
      unfold generalMonicEnergy
      apply Finset.sum_congr rfl
      intro i _
      rw [show generalMonicEval 3 (0 : Fin 3 → ℝ) (lam i) = lam i ^ 3 by
        simp only [generalMonicEval, hzero, add_zero]]
      ring

theorem threeStepEnergy_uniform_upper {lam y z : ι → ℝ}
    (h : IsThreeStepSpectralBlock lam y z) :
    threeStepEnergy lam y ≤ ∑ i, |lam i| ^ 6 := by
  refine (threeStepEnergy_le_sixthMoment h).trans ?_
  have hy := isThreeStepSpectralBlock_source_unit h
  apply Finset.sum_le_sum
  intro i _
  have hy_le : y i ^ 2 ≤ 1 := by
    calc
      y i ^ 2 ≤ ∑ j, y j ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (y j)) (Finset.mem_univ i)
      _ = 1 := hy
  unfold spectralWeight
  rw [show lam i ^ 6 = |lam i| ^ 6 by
    rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ lam i ^ 6)]]
  exact mul_le_of_le_one_left (by positivity) hy_le

theorem threeStepOrbit_exists_energy_limit
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) :
    ∃ H : ℝ, 0 < H ∧
      Tendsto (threeStepOrbitEnergy lam y) atTop (nhds H) := by
  have hmono := threeStepOrbit_energy_mono hblock
  have hbound : BddAbove (Set.range (threeStepOrbitEnergy lam y)) := by
    refine ⟨∑ i, |lam i| ^ 6, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact threeStepEnergy_uniform_upper (hblock k)
  let H := ⨆ k, threeStepOrbitEnergy lam y k
  have hlim : Tendsto (threeStepOrbitEnergy lam y) atTop (nhds H) :=
    tendsto_atTop_ciSup hmono hbound
  refine ⟨H, ?_, hlim⟩
  exact (threeStepOrbit_energy_pos hblock 0).trans_le
    (le_ciSup hbound 0)

end

end ProofProject
