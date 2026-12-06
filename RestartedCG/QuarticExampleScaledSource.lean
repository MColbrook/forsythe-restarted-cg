module

public import RestartedCG.QuarticExampleScaledSourceStatement
public import RestartedCG.QuarticExamplePositivity

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open ProofProject

private theorem dyadicMul (a b : ℤ) :
    supplementDyadic a * supplementDyadic b = supplementDyadic (a + b) :=
  (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) a b).symm

private theorem dyadicMono {a b : ℤ} (h : a ≤ b) :
    supplementDyadic a ≤ supplementDyadic b := zpow_le_zpow_right₀ (by norm_num) h

theorem prescribedScaledRawSource : PrescribedScaledRawSource := by
  intro d hd q hq a t vStar V Ehat ha hcenter hV hE ht
  have hv₀ : ‖vStar‖ ≤ supplementDyadic 500001 := by
    linarith only [hcenter, abs_nonneg (d.amplitude q 0), abs_nonneg (d.amplitude q 1)]
  have hc (g : Fin 2) : |d.amplitude q g| ≤ supplementDyadic 500001 := by
    fin_cases g
    · change |d.amplitude q 0| ≤ supplementDyadic 500001
      linarith only [hcenter, norm_nonneg vStar, abs_nonneg (d.amplitude q 1)]
    · change |d.amplitude q 1| ≤ supplementDyadic 500001
      linarith only [hcenter, norm_nonneg vStar, abs_nonneg (d.amplitude q 0)]
  have hB : (1 : ℝ) ≤ supplementDyadic 500001 := by
    simpa only [supplementDyadic, zpow_zero] using (dyadicMono (a := 0) (b := 500001) (by norm_num))
  have hTwin : 1 + supplementDyadic 500001 ≤ supplementDyadic 500002 := by
    apply (add_le_add hB le_rfl).trans
    rw [← two_mul, ← show supplementDyadic 1 = (2 : ℝ) by norm_num [supplementDyadic]]
    exact (dyadicMul 1 500001).le
  have hVsize : ‖V‖ ≤ supplementDyadic 500002 := by
    calc
      _ = ‖(V - vStar) + vStar‖ := by rw [sub_add_cancel]
      _ ≤ ‖V - vStar‖ + ‖vStar‖ := norm_add_le _ _
      _ ≤ 1 + supplementDyadic 500001 := add_le_add hV hv₀
      _ ≤ _ := hTwin
  have hEsize (g : Fin 2) : |Ehat g| ≤ supplementDyadic 500002 := by
    have hh := abs_add_le (Ehat g - d.amplitude q g) (d.amplitude q g)
    rw [sub_add_cancel] at hh
    have hδ : supplementDyadic (-20) ≤ 1 := by norm_num [supplementDyadic]
    exact hh.trans ((add_le_add ((hE g).trans hδ) (hc g)).trans hTwin)
  have ht1 : |t| ≤ 1 := ht.trans (by
    simpa only [supplementDyadic, zpow_zero] using
      (dyadicMono (a := -2000000) (b := 0) (by norm_num)))
  have hVscaled : ‖(fun j ↦ t * V j)‖ ≤ supplementDyadic (-1499998) := by
    change ‖t • V‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul ht hVsize (norm_nonneg _) (zpow_pos (by norm_num) _).le).trans_eq
      (dyadicMul (-2000000) 500002)
  have hEscaled (g : Fin 2) : |t ^ 2 * Ehat g| ≤ supplementDyadic (-1499998) := by
    rw [abs_mul, abs_pow]
    have htpow : |t| ^ 2 ≤ supplementDyadic (-2000000) := by
      rw [pow_two]
      have hp : |t| * |t| ≤ |t| := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left ht1 (abs_nonneg t)
      exact hp.trans ht
    exact (mul_le_mul htpow (hEsize g) (abs_nonneg _) (zpow_pos (by norm_num) _).le).trans_eq
      (dyadicMul (-2000000) 500002)
  refine ⟨?_, ?_⟩
  · apply (add_le_add (add_le_add hVscaled (hEscaled 0)) (hEscaled 1)).trans
    have hsum : supplementDyadic (-1499998) + supplementDyadic (-1499998) +
        supplementDyadic (-1499998) ≤ supplementDyadic 2 * supplementDyadic (-1499998) := by
      rw [show supplementDyadic 2 = (4 : ℝ) by norm_num [supplementDyadic]]
      have hh : 0 < supplementDyadic (-1499998) := zpow_pos (by norm_num) _
      linarith only [hh]
    apply hsum.trans
    rw [dyadicMul]
    exact dyadicMono (by norm_num)
  · intro ht₀
    have htmax : t ≤ supplementDyadic (-2000000) := by simpa only [abs_of_pos ht₀] using ht
    refine prescribedScaledWeightPositivity d hd q hq a t vStar V Ehat ha ht₀ htmax ?_ hc ?_ hE
    · intro i
      have hvi : |vStar i| ≤ ‖vStar‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm vStar i
      exact hvi.trans hv₀
    · intro i
      have hh := (norm_le_pi_norm (V - vStar) i).trans hV
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using hh

end ForsytheCG