module

public import RestartedCG.QuarticExampleRawRestartJetStatement
public import RestartedCG.QuarticExampleRawDerivatives
public import RestartedCG.QuarticExampleLocalDerivativeCalculus
public import RestartedCG.QuarticExampleReciprocalDerivatives

@[expose] public section


open scoped ContDiff

namespace ForsytheCG

open ProofProject

theorem prescribedScalarReciprocalAboveMargin (x : ℝ) (hx : supplementDyadic (-80) < x)
    (k : ℕ) (hk : k ≤ 5) :
    ‖iteratedFDeriv ℝ k (fun t : ℝ ↦ 1 / t) x‖ ≤ supplementDyadic 487 := by
  have hδ : 0 < supplementDyadic (-80) := zpow_pos (by norm_num) _
  have hx₀ : 0 < x := hδ.trans hx
  have hinv : x⁻¹ ≤ supplementDyadic 80 := by
    have hh := (inv_le_inv₀ hx₀ hδ).mpr hx.le
    simpa [supplementDyadic, ← zpow_neg] using hh
  have hD : 1 ≤ supplementDyadic 80 := by
    change (1 : ℝ) ≤ (2 : ℝ) ^ (80 : ℤ)
    rw [← zpow_zero (2 : ℝ)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hpow : |x|⁻¹ ^ (k + 1) ≤ supplementDyadic 480 := by
    rw [abs_of_pos hx₀]
    apply (pow_le_pow_left₀ (inv_nonneg.mpr hx₀.le) hinv _).trans
    apply (pow_le_pow_right₀ hD (show k + 1 ≤ 6 by omega)).trans
    unfold supplementDyadic
    rw [← zpow_natCast, ← zpow_mul]
    exact le_rfl
  have heq := iteratedDerivWithin_one_div (𝕜 := ℝ) k isOpen_univ (Set.mem_univ x)
  rw [iteratedDerivWithin_univ] at heq
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, heq]
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
  rw [show (-1 : ℤ) - (k : ℤ) = -((k + 1 : ℕ) : ℤ) by omega, abs_zpow, zpow_neg,
    zpow_natCast, ← inv_pow]
  have hfac : (k.factorial : ℝ) ≤ supplementDyadic 7 := by
    apply (show (k.factorial : ℝ) ≤ (Nat.factorial 5 : ℝ) by exact_mod_cast Nat.factorial_le hk).trans
    norm_num [supplementDyadic, Nat.factorial]
  apply (mul_le_mul hfac hpow (by positivity) (zpow_pos (by norm_num) _).le).trans
  unfold supplementDyadic
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  exact le_rfl

set_option maxHeartbeats 1000000 in
theorem prescribedJointRawRestartSharpJet : PrescribedJointRawRestartSharpJet := by
  intro q hq w hw hdet hden
  let x := (q, w)
  let N := prescribedJointRawNumerator
  let Z := prescribedJointRawNormalization
  let r := fun y ↦ 1 / Z y
  let B := supplementDyadic 40020
  have hB : 1 ≤ B := by
    change (1 : ℝ) ≤ (2 : ℝ) ^ (40020 : ℤ)
    rw [← zpow_zero (2 : ℝ)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hB₀ := zero_le_one.trans hB
  have hZ : 0 < Z x := (show 0 < supplementDyadic (-80) by unfold supplementDyadic; positivity).trans hden
  obtain ⟨_, hnum, hZsmooth, hZbound⟩ := prescribedJointRawDerivativeBounds q hq w hw hdet
  have hR : ContDiffAt ℝ 5 r x := contDiffAt_const.div hZsmooth hZ.ne'
  have hS (i : Fin 8) :
      ContDiffAt ℝ 5 (fun y ↦ prescribedJointRawRestart y i) x := (hnum i).1.div hZsmooth hZ.ne'
  have hAll : ContDiffAt ℝ 5 prescribedJointRawRestart x := contDiffAt_pi.mpr hS
  refine ⟨hAll, ?_⟩
  intro k hk
  have hRecip (l : ℕ) (hl : l ≤ 5) : ‖iteratedFDeriv ℝ l r x‖ ≤ supplementDyadic 500 * B ^ l := by
    apply (localOneDivDerivativeBounds Z x hZsmooth hZ.ne'
      (supplementDyadic 487) B hB (prescribedScalarReciprocalAboveMargin (Z x) hden)
      (fun j hj ↦ (hZbound j hj).le) l hl).trans
    have hfac : (l.factorial : ℝ) ≤ supplementDyadic 7 := by
      apply (show (l.factorial : ℝ) ≤ (Nat.factorial 5 : ℝ) by exact_mod_cast Nat.factorial_le hl).trans
      norm_num [supplementDyadic, Nat.factorial]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hB₀ _)
    apply (mul_le_mul_of_nonneg_right hfac (zpow_pos (by norm_num) _).le).trans
    unfold supplementDyadic
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hN (i : Fin 8) (l : ℕ) (hl : l ≤ 5) :
      ‖iteratedFDeriv ℝ l (N i) x‖ ≤ B * (1 : ℝ) ^ l := by
    simpa only [one_pow, mul_one] using ((hnum i).2 l hl).le
  have hCoord (i : Fin 8) :
      ‖iteratedFDeriv ℝ k (fun y ↦ prescribedJointRawRestart y i) x‖ ≤
        supplementDyadic (40520 + 40021 * (k : ℤ)) := by
    simp only [prescribedJointRawRestart, div_eq_mul_inv]
    have hh := prescribedLocalWeightedDerivativeProduct _ (N i) r x 5 B (supplementDyadic 500)
      1 B (hnum i).1 hR hB₀ (zpow_pos (by norm_num) _).le zero_le_one hB₀ (hN i) hRecip k hk
    have hdef : (fun y ↦ prescribedJointRawNumerator i y *
        (prescribedJointRawNormalization y)⁻¹) = (fun y ↦ N i y * r y) := by
      funext y
      simp [r, N, Z]
    rw [hdef]
    apply hh.trans
    have hBsum : 1 + B ≤ supplementDyadic 40021 := by
      apply (add_le_add hB (le_refl B)).trans
      rw [← two_mul, ← show supplementDyadic 1 = (2 : ℝ) by norm_num [supplementDyadic]]
      dsimp only [B, supplementDyadic]
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact le_rfl
    have hpow : (1 + B) ^ k ≤ supplementDyadic (40021 * (k : ℤ)) := by
      apply (pow_le_pow_left₀ (by positivity) hBsum k).trans
      unfold supplementDyadic
      rw [← zpow_natCast, ← zpow_mul]
    apply (mul_le_mul_of_nonneg_left hpow (mul_nonneg hB₀ (zpow_pos (by norm_num) _).le)).trans
    dsimp only [B, supplementDyadic]
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact le_rfl
  apply ContinuousMultilinearMap.opNorm_le_bound (zpow_pos (by norm_num) _).le
  intro m
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (zpow_pos (by norm_num) _).le
    (Finset.prod_nonneg fun j _ ↦ norm_nonneg (m j)))).mpr ?_
  intro i
  let L : (Fin 8 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h := L.iteratedFDeriv_comp_left hAll (show (k : ℕ∞ω) ≤ 5 by exact_mod_cast hk)
  have heq : (iteratedFDeriv ℝ k prescribedJointRawRestart x m) i =
      iteratedFDeriv ℝ k (fun y ↦ prescribedJointRawRestart y i) x m := by
    have hm := DFunLike.congr_fun h m
    exact hm.symm
  rw [heq]
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hCoord i) (Finset.prod_nonneg fun j _ ↦ norm_nonneg (m j)))

theorem prescribedJointRawRestartDerivativeBounds : PrescribedJointRawRestartDerivativeBounds := by
  intro q hq w hw hdet hden
  obtain ⟨hs, hb⟩ := prescribedJointRawRestartSharpJet q hq w hw hdet hden
  refine ⟨hs, fun k hk ↦ (hb k hk).trans_lt ?_⟩
  exact zpow_lt_zpow_right₀ (by norm_num) (by omega)

end ForsytheCG