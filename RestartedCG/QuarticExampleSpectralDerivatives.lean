module

public import RestartedCG.QuarticExampleSpectralDerivativesStatement
public import RestartedCG.QuarticExampleRootJetBounds

@[expose] public section


namespace ForsytheCG

open ProofProject

private theorem shiftedRootDerivativeBound
    (x : ℝ → ℝ) (q : ℝ)
    (hBox : x q ∈ Set.Ioo (-4 : ℝ) 5)
    (hAn : AnalyticAt ℝ x q)
    (h1 : |deriv x q| < supplementDyadic 58)
    (h2 : |rootJet x 2 q| < supplementDyadic 175)
    (h3 : |rootJet x 3 q| < supplementDyadic 294)
    (h4 : |rootJet x 4 q| < supplementDyadic 420)
    (h5 : |rootJet x 5 q| < supplementDyadic 550) :
    (fun t ↦ x t + 5) q ∈ Set.Ioo (1 : ℝ) 10 ∧
    AnalyticAt ℝ (fun t ↦ x t + 5) q ∧
    (∀ k ≤ 5, ‖iteratedFDeriv ℝ k (fun t ↦ x t + 5) q‖ ≤ 16 * (supplementDyadic 120) ^ k) := by
  have hval : (fun t ↦ x t + 5) q ∈ Set.Ioo (1 : ℝ) 10 := by
    exact ⟨by linarith only [hBox.1], by linarith only [hBox.2]⟩
  refine ⟨hval, hAn.add analyticAt_const, ?_⟩
  intro k hk
  have hR : 16 * (supplementDyadic 120) ^ k = supplementDyadic (4 + 120 * (k : ℤ)) := by
    unfold supplementDyadic
    rw [show (16 : ℝ) = 2 ^ (4 : ℤ) by norm_num, ← zpow_natCast, ← zpow_mul,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [hR, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  cases k with
  | zero =>
    simp only [iteratedDeriv_zero, Nat.cast_zero, mul_zero, add_zero]
    rw [abs_of_pos (zero_lt_one.trans hval.1)]
    exact hval.2.le.trans (by norm_num [supplementDyadic])
  | succ k =>
    have hs : iteratedDeriv (k + 1) (fun t ↦ x t + 5) q = rootJet x (k + 1) q := by
      have hshift : deriv (fun t ↦ x t + 5) = deriv x := by
        funext t
        simp
      rw [iteratedDeriv_eq_iterate, rootJet, Function.iterate_succ_apply, Function.iterate_succ_apply, hshift]
    rw [hs]
    have hk' : k ≤ 4 := by omega
    interval_cases k
    · exact (show |rootJet x 1 q| ≤ supplementDyadic 58 by simpa [rootJet] using h1.le).trans
        (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    · exact h2.le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    · exact h3.le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    · exact h4.le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    · exact h5.le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))

theorem prescribedSpectralDerivativeBounds : PrescribedSpectralDerivativeBounds := by
  intro q hq i
  let j := prescribedSelectedIndex i
  by_cases hi : i.val < 6
  · let x := fun t ↦ restartFourMinusRootBranch t j
    have hval : x q ∈ Set.Ioo (-4 : ℝ) 5 := by
      have hb := (restartFourMinusRootBranch_spec hq j).1
      have hc (k : Fin 8) :
          (-4 : ℝ) ≤ restartFourMinusRootLower k ∧ restartFourMinusRootUpper k ≤ 5 := by
        fin_cases k <;> norm_num [restartFourMinusRootLower, restartFourMinusRootUpper]
      exact ⟨(hc j).1.trans_lt hb.1, hb.2.trans_le (hc j).2⟩
    obtain ⟨h2, h3, h4, h5⟩ := prescribedRootHigherDerivativeBounds q hq j x (Or.inl rfl)
    have h := shiftedRootDerivativeBound x q hval (restartFourMinusRootBranch_analyticOnNhd j q hq)
      (prescribedRootFirstDerivative q hq j).2.2.1 h2 h3 h4 h5
    have he : prescribedParametricNode i = (fun t ↦ x t + 5) := by
      funext t
      simp [prescribedParametricNode, hi, x, j]
    rw [he]
    exact h
  · let x := fun t ↦ restartFourPlusRootBranch t j
    have hval : x q ∈ Set.Ioo (-4 : ℝ) 5 := by
      have hb := (restartFourPlusRootBranch_spec hq j).1
      have hc (k : Fin 8) :
          (-4 : ℝ) ≤ restartFourPlusRootLower k ∧ restartFourPlusRootUpper k ≤ 5 := by
        fin_cases k <;> norm_num [restartFourPlusRootLower, restartFourPlusRootUpper]
      exact ⟨(hc j).1.trans_lt hb.1, hb.2.trans_le (hc j).2⟩
    obtain ⟨h2, h3, h4, h5⟩ := prescribedRootHigherDerivativeBounds q hq j x (Or.inr rfl)
    have h := shiftedRootDerivativeBound x q hval (restartFourPlusRootBranch_analyticOnNhd j q hq)
      (prescribedRootFirstDerivative q hq j).2.2.2 h2 h3 h4 h5
    have he : prescribedParametricNode i = (fun t ↦ x t + 5) := by
      funext t
      simp [prescribedParametricNode, hi, x, j]
    rw [he]
    exact h

end ForsytheCG