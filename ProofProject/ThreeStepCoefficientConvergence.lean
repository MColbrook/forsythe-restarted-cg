module

public import ProofProject.ThreeStepUniform
public import ProofProject.ThreeStepBounds
public import ProofProject.GeneralParityConvergence

@[expose] public section


/-!
# Summable cubic-coefficient increments

The degree-independent double-orthogonality solve is instantiated only here,
at degree three.  The compact regularity work supplies a single evaluation
bound and a single inverse-Gram bound, after which the energy increments
sum telescopically.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter

variable {ι : Type*} [Fintype ι]

theorem threeStepOrbit_eventually_coefficient_increment_bound
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, ∀ j : Fin 3,
      |threeStepCoefficients lam (y (k + 2)) j -
          threeStepCoefficients lam (y k) j| ≤
        C * (threeStepOrbitEnergy lam y (k + 1) -
          threeStepOrbitEnergy lam y k) := by
  obtain ⟨δ, hδ, hδlate⟩ := threeStepOrbit_eventually_det_ge hblock
  have hunit (k : ℕ) : ∑ i, y k i ^ 2 = 1 :=
    isThreeStepSpectralBlock_source_unit (hblock k)
  obtain ⟨B, hB, hBlate⟩ :=
    threeStepOrbit_eventually_evaluation_bound_of_det_ge hunit hδ hδlate
  obtain ⟨Rbound, hRbound, hRlate⟩ :=
    threeStepOrbit_eventually_inverse_bound_of_det_ge hunit hδ hδlate
  let Hbase := threeStepOrbitEnergy lam y 0
  have hHbase : 0 < Hbase := threeStepOrbit_energy_pos hblock 0
  let C := Rbound * (B / Hbase)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  have hRshift : ∀ᶠ k in atTop,
      (finiteMomentGram 3 lam (spectralWeight (y (k + 2))))⁻¹ *
          finiteMomentGram 3 lam (spectralWeight (y (k + 2))) = 1 ∧
      matrixAbsSum
          (finiteMomentGram 3 lam (spectralWeight (y (k + 2))))⁻¹ ≤ Rbound := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hRlate
    exact eventually_atTop.mpr ⟨N, fun k hk ↦ hN (k + 2) (by omega)⟩
  filter_upwards [hBlate, hRshift] with k hkB hkR
  intro j
  let w₀ := spectralWeight (y k)
  let w₁ := spectralWeight (y (k + 1))
  let w₂ := spectralWeight (y (k + 2))
  let c₀ := threeStepCoefficients lam (y k)
  let c₁ := threeStepCoefficients lam (y (k + 1))
  let c₂ := threeStepCoefficients lam (y (k + 2))
  let H₀ := threeStepOrbitEnergy lam y k
  let H₁ := threeStepOrbitEnergy lam y (k + 1)
  let R := (finiteMomentGram 3 lam w₂)⁻¹
  have hH₀ : 0 < H₀ := threeStepOrbit_energy_pos hblock k
  have hH₁ : 0 < H₁ := threeStepOrbit_energy_pos hblock (k + 1)
  have hmono := threeStepOrbit_energy_mono hblock
  have hHbase_le : Hbase ≤ H₀ := hmono (Nat.zero_le k)
  have hdH : 0 ≤ H₁ - H₀ := sub_nonneg.mpr (hmono (Nat.le_succ k))
  have hraw : |c₂ j - c₀ j| ≤
      matrixAbsSum R * (B / H₀ * (H₁ - H₀)) := by
    apply general_coefficient_increment_bound_of_variance
      (r := 3) (lam := lam) (w₀ := w₀) (w₁ := w₁) (w₂ := w₂)
      (c₀ := c₀) (c₁ := c₁) (c₂ := c₂)
      (H₀ := H₀) (H₁ := H₁) (B := B) (R := R)
    · intro i
      simpa [w₀, w₁, c₀, H₀, threeStepOrbitEnergy,
        threeStepEval, threeStepCoefficients] using
        isThreeStepSpectralBlock_weight_update (hblock k) i
    · intro i
      simpa [w₁, w₂, c₁, H₁, threeStepOrbitEnergy,
        threeStepEval, threeStepCoefficients] using
        isThreeStepSpectralBlock_weight_update (hblock (k + 1)) i
    · exact hH₀
    · exact hH₁
    · intro q
      simpa [w₀, c₀, threeStepEval, threeStepCoefficients] using
        isThreeStepSpectralBlock_orthogonal (hblock k) q
    · intro q
      simpa [w₁, c₁, threeStepEval, threeStepCoefficients] using
        isThreeStepSpectralBlock_orthogonal (hblock (k + 1)) q
    · intro q
      simpa [w₂, c₂, threeStepEval, threeStepCoefficients] using
        isThreeStepSpectralBlock_orthogonal (hblock (k + 2)) q
    · intro i
      exact sq_nonneg _
    · exact hB.le
    · intro i q
      exact (abs_threeStepEval_mul_pow_le_evaluationBoundFunctional
        lam (y k) i q).trans hkB
    · simpa [w₀, c₀, c₁, H₀, H₁, threeStepOrbitEnergy,
        threeStepBlockProduct, threeStepEval, threeStepCoefficients] using
        threeStep_energy_variance_sum (hblock k) (hblock (k + 1))
    · exact hmono (Nat.le_succ k)
    · simpa [R, w₂] using hkR.1
  change |threeStepCoefficients lam (y (k + 2)) j -
      threeStepCoefficients lam (y k) j| ≤
    C * (threeStepOrbitEnergy lam y (k + 1) -
      threeStepOrbitEnergy lam y k)
  calc
    |c₂ j - c₀ j| ≤ matrixAbsSum R * (B / H₀ * (H₁ - H₀)) := hraw
    _ ≤ Rbound * (B / H₀ * (H₁ - H₀)) := by
      apply mul_le_mul_of_nonneg_right
      · simpa [R, w₂] using hkR.2
      · positivity
    _ ≤ Rbound * (B / Hbase * (H₁ - H₀)) := by
      gcongr
    _ = C * (threeStepOrbitEnergy lam y (k + 1) -
        threeStepOrbitEnergy lam y k) := by
      dsimp [C, H₀, H₁]
      ring

theorem threeStepOrbit_energy_increment_hasSum
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {h : ℝ} (hlim : Tendsto (threeStepOrbitEnergy lam y) atTop (𝓝 h)) :
    HasSum (fun k ↦ threeStepOrbitEnergy lam y (k + 1) -
      threeStepOrbitEnergy lam y k) (h - threeStepOrbitEnergy lam y 0) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg
    (fun k ↦ sub_nonneg.mpr
      (threeStepOrbit_energy_mono hblock (Nat.le_succ k))) _).2
  simpa only [Finset.sum_range_sub] using hlim.sub tendsto_const_nhds

theorem threeStepOrbit_summable_coefficient_increments
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) :
    ∀ j : Fin 3, Summable (fun k ↦
      |threeStepCoefficients lam (y (k + 2)) j -
        threeStepCoefficients lam (y k) j|) := by
  obtain ⟨C, hC, hbound⟩ :=
    threeStepOrbit_eventually_coefficient_increment_bound hblock
  obtain ⟨h, -, hlim⟩ := threeStepOrbit_exists_energy_limit hblock
  have hd : Summable (fun k ↦ threeStepOrbitEnergy lam y (k + 1) -
      threeStepOrbitEnergy lam y k) :=
    (threeStepOrbit_energy_increment_hasSum hblock hlim).summable
  obtain ⟨K, hK⟩ := eventually_atTop.mp hbound
  intro j
  have hshift : Summable (fun n ↦ C *
      (threeStepOrbitEnergy lam y (n + K + 1) -
        threeStepOrbitEnergy lam y (n + K))) := by
    have hi : Function.Injective (fun n : ℕ ↦ n + K) := by
      intro a b hab
      exact Nat.add_right_cancel hab
    simpa [Function.comp_def, Nat.add_assoc] using
      (hd.comp_injective hi).mul_left C
  apply (summable_nat_add_iff K).1
  refine Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _) (fun n ↦ ?_) hshift
  simpa [Nat.add_assoc] using hK (n + K) (by omega) j

theorem threeStepOrbit_coefficients_converge_by_parity
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) :
    ∃ cEven cOdd : Fin 3 → ℝ,
      Tendsto (fun n ↦ threeStepCoefficients lam (y (2 * n)))
        atTop (𝓝 cEven) ∧
      Tendsto (fun n ↦ threeStepCoefficients lam (y (2 * n + 1)))
        atTop (𝓝 cOdd) := by
  exact finiteVector_tendsto_by_parity_of_summable_twoStep
    (fun k ↦ threeStepCoefficients lam (y k))
    (threeStepOrbit_summable_coefficient_increments hblock)

end

end ProofProject
