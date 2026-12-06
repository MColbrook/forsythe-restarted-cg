module

public import ProofProject.TwoStepLinearSolve

@[expose] public section


/-!
# Summable coefficient increments for restart two
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter

variable {ι : Type*} [Fintype ι]

theorem twoStepOrbit_eventually_coefficient_increment_bound
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
      |twoMonicLinearCoeff lam (spectralWeight (y (k + 2))) -
          twoMonicLinearCoeff lam (spectralWeight (y k))| ≤
          C * (twoStepOrbitEnergy lam y (k + 1) - twoStepOrbitEnergy lam y k) ∧
      |twoMonicConstantCoeff lam (spectralWeight (y (k + 2))) -
          twoMonicConstantCoeff lam (spectralWeight (y k))| ≤
          C * (twoStepOrbitEnergy lam y (k + 1) - twoStepOrbitEnergy lam y k) := by
  obtain ⟨δ, hδ, hδlate⟩ := twoStepOrbit_eventually_det_ge hblock
  obtain ⟨B, hB, hBlate⟩ := twoStepOrbit_eventually_evaluation_bound hblock
  let H₀ := twoStepOrbitEnergy lam y 0
  have hH₀ : 0 < H₀ := twoStepOrbit_energy_pos hblock 0
  let M := twoStepMomentEnvelope lam
  have hM : 0 < M := twoStepMomentEnvelope_pos lam
  let C := 2 * M * (B / H₀) / δ
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  have hδshift : ∀ᶠ k in atTop,
      δ ≤ twoMomentDet lam (spectralWeight (y (k + 2))) := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hδlate
    exact eventually_atTop.mpr ⟨N, fun k hk ↦ hN (k + 2) (by omega)⟩
  filter_upwards [hBlate, hδshift] with k hkB hkδ
  let w := spectralWeight (y (k + 2))
  let v := spectralWeight (y k)
  let da := twoMonicLinearCoeff lam w - twoMonicLinearCoeff lam v
  let db := twoMonicConstantCoeff lam w - twoMonicConstantCoeff lam v
  let e₀ := ∑ i, w i *
    (twoMonicEval lam w (lam i) - twoMonicEval lam v (lam i))
  let e₁ := ∑ i, w i *
    (twoMonicEval lam w (lam i) - twoMonicEval lam v (lam i)) * lam i
  let dH := twoStepOrbitEnergy lam y (k + 1) - twoStepOrbitEnergy lam y k
  let E := (B / H₀) * dH
  have hmono := twoStepOrbit_energy_mono hblock
  have hHk : H₀ ≤ twoStepOrbitEnergy lam y k := hmono (Nat.zero_le k)
  have hdH : 0 ≤ dH := sub_nonneg.mpr (hmono (Nat.le_succ k))
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have he₀ : |e₀| ≤ E := by
    have hraw := twoStep_double_orthogonality_abs_le
      (hblock k) (hblock (k + 1)) (hblock (k + 2)) 0 1 hB.le
      (fun i ↦ by
        simpa using (abs_twoMonicEval_le_evaluationBoundFunctional lam (y k) i).trans hkB)
    dsimp [e₀, w, v, E, dH, H₀]
    calc
      _ ≤ (B / twoStepOrbitEnergy lam y k) *
          (twoStepOrbitEnergy lam y (k + 1) - twoStepOrbitEnergy lam y k) := by
        simpa [twoStepOrbitEnergy] using hraw
      _ ≤ (B / twoStepOrbitEnergy lam y 0) *
          (twoStepOrbitEnergy lam y (k + 1) - twoStepOrbitEnergy lam y k) := by
        gcongr
  have he₁ : |e₁| ≤ E := by
    have hraw := twoStep_double_orthogonality_abs_le
      (hblock k) (hblock (k + 1)) (hblock (k + 2)) 1 0 hB.le
      (fun i ↦ by
        simpa using
          (abs_twoMonicEval_mul_lam_le_evaluationBoundFunctional lam (y k) i).trans hkB)
    dsimp [e₁, w, v, E, dH, H₀]
    calc
      _ ≤ (B / twoStepOrbitEnergy lam y k) *
          (twoStepOrbitEnergy lam y (k + 1) - twoStepOrbitEnergy lam y k) := by
        simpa [twoStepOrbitEnergy] using hraw
      _ ≤ (B / twoStepOrbitEnergy lam y 0) *
          (twoStepOrbitEnergy lam y (k + 1) - twoStepOrbitEnergy lam y k) := by
        gcongr
  have hm := twoStep_moment_bounds lam (y (k + 2))
    (isTwoStepSpectralBlock_unit (hblock (k + 1)))
  have heq := twoMonicCoeffDiff_moment_equations lam w v
  have hcr := two_by_two_cramer_bound
    (spectralMoment lam w 0) (spectralMoment lam w 1) (spectralMoment lam w 2)
    da db e₀ e₁ δ M E hδ hkδ hm.1 hm.2.1 hm.2.2 hE he₀ he₁ heq.1 heq.2
  dsimp [C, M, E, dH, da, db, w, v]
  constructor
  · calc
      _ ≤ 2 * twoStepMomentEnvelope lam *
          ((B / twoStepOrbitEnergy lam y 0) *
            (twoStepOrbitEnergy lam y (k + 1) - twoStepOrbitEnergy lam y k)) / δ := hcr.1
      _ = (2 * twoStepMomentEnvelope lam * (B / twoStepOrbitEnergy lam y 0) / δ) *
          (twoStepOrbitEnergy lam y (k + 1) - twoStepOrbitEnergy lam y k) := by ring
  · calc
      _ ≤ 2 * twoStepMomentEnvelope lam *
          ((B / twoStepOrbitEnergy lam y 0) *
            (twoStepOrbitEnergy lam y (k + 1) - twoStepOrbitEnergy lam y k)) / δ := hcr.2
      _ = (2 * twoStepMomentEnvelope lam * (B / twoStepOrbitEnergy lam y 0) / δ) *
          (twoStepOrbitEnergy lam y (k + 1) - twoStepOrbitEnergy lam y k) := by ring

theorem twoStepOrbit_energy_increment_hasSum
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
    {h : ℝ} (hlim : Tendsto (twoStepOrbitEnergy lam y) atTop (𝓝 h)) :
    HasSum (fun k ↦ twoStepOrbitEnergy lam y (k + 1) -
      twoStepOrbitEnergy lam y k) (h - twoStepOrbitEnergy lam y 0) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg
    (fun k ↦ sub_nonneg.mpr
      (twoStepOrbit_energy_mono hblock (Nat.le_succ k))) _).2
  simpa only [Finset.sum_range_sub] using hlim.sub tendsto_const_nhds

theorem twoStepOrbit_summable_coefficient_increments
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1))) :
    Summable (fun k ↦
      |twoMonicLinearCoeff lam (spectralWeight (y (k + 2))) -
        twoMonicLinearCoeff lam (spectralWeight (y k))|) ∧
    Summable (fun k ↦
      |twoMonicConstantCoeff lam (spectralWeight (y (k + 2))) -
        twoMonicConstantCoeff lam (spectralWeight (y k))|) := by
  obtain ⟨C, hC, hbound⟩ :=
    twoStepOrbit_eventually_coefficient_increment_bound hblock
  obtain ⟨h, -, hlim⟩ := twoStepOrbit_exists_energy_limit hblock
  have hd : Summable (fun k ↦ twoStepOrbitEnergy lam y (k + 1) -
      twoStepOrbitEnergy lam y k) :=
    (twoStepOrbit_energy_increment_hasSum hblock hlim).summable
  obtain ⟨K, hK⟩ := eventually_atTop.mp hbound
  have hshift : Summable (fun n ↦ C *
      (twoStepOrbitEnergy lam y (n + K + 1) -
        twoStepOrbitEnergy lam y (n + K))) := by
    have hi : Function.Injective (fun n : ℕ ↦ n + K) := by
      intro a b hab
      exact Nat.add_right_cancel hab
    simpa [Function.comp_def, Nat.add_assoc] using (hd.comp_injective hi).mul_left C
  constructor
  · apply (summable_nat_add_iff K).1
    refine Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _) (fun n ↦ ?_) hshift
    simpa [Nat.add_assoc] using (hK (n + K) (by omega)).1
  · apply (summable_nat_add_iff K).1
    refine Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _) (fun n ↦ ?_) hshift
    simpa [Nat.add_assoc] using (hK (n + K) (by omega)).2

theorem twoStepOrbit_coefficients_converge_by_parity
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1))) :
    ∃ aEven bEven aOdd bOdd : ℝ,
      Tendsto (fun n ↦ twoMonicLinearCoeff lam (spectralWeight (y (2 * n))))
        atTop (𝓝 aEven) ∧
      Tendsto (fun n ↦ twoMonicConstantCoeff lam (spectralWeight (y (2 * n))))
        atTop (𝓝 bEven) ∧
      Tendsto (fun n ↦ twoMonicLinearCoeff lam (spectralWeight (y (2 * n + 1))))
        atTop (𝓝 aOdd) ∧
      Tendsto (fun n ↦ twoMonicConstantCoeff lam (spectralWeight (y (2 * n + 1))))
        atTop (𝓝 bOdd) := by
  obtain ⟨ha, hb⟩ := twoStepOrbit_summable_coefficient_increments hblock
  let a : ℕ → ℝ := fun k ↦ twoMonicLinearCoeff lam (spectralWeight (y k))
  let b : ℕ → ℝ := fun k ↦ twoMonicConstantCoeff lam (spectralWeight (y k))
  have hinjEven : Function.Injective (fun n : ℕ ↦ 2 * n) := by
    intro p q hpq
    dsimp at hpq
    omega
  have hinjOdd : Function.Injective (fun n : ℕ ↦ 2 * n + 1) := by
    intro p q hpq
    dsimp at hpq
    omega
  have haEven : Summable (fun n ↦ dist (a (2 * n)) (a (2 * (n + 1)))) := by
    refine (ha.comp_injective hinjEven).congr (fun n ↦ ?_)
    dsimp [Function.comp_def, a]
    rw [Real.dist_eq, abs_sub_comm]
    congr 2 <;> omega
  have hbEven : Summable (fun n ↦ dist (b (2 * n)) (b (2 * (n + 1)))) := by
    refine (hb.comp_injective hinjEven).congr (fun n ↦ ?_)
    dsimp [Function.comp_def, b]
    rw [Real.dist_eq, abs_sub_comm]
    congr 2 <;> omega
  have haOdd : Summable (fun n ↦ dist (a (2 * n + 1)) (a (2 * (n + 1) + 1))) := by
    refine (ha.comp_injective hinjOdd).congr (fun n ↦ ?_)
    dsimp [Function.comp_def, a]
    rw [Real.dist_eq, abs_sub_comm]
    congr 2 <;> omega
  have hbOdd : Summable (fun n ↦ dist (b (2 * n + 1)) (b (2 * (n + 1) + 1))) := by
    refine (hb.comp_injective hinjOdd).congr (fun n ↦ ?_)
    dsimp [Function.comp_def, b]
    rw [Real.dist_eq, abs_sub_comm]
    congr 2 <;> omega
  obtain ⟨aEven, haEvenLim⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist haEven)
  obtain ⟨bEven, hbEvenLim⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hbEven)
  obtain ⟨aOdd, haOddLim⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist haOdd)
  obtain ⟨bOdd, hbOddLim⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hbOdd)
  exact ⟨aEven, bEven, aOdd, bOdd, haEvenLim, hbEvenLim, haOddLim, hbOddLim⟩

end

end ProofProject
