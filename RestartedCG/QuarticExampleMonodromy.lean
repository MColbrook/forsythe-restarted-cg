module

public import RestartedCG.QuarticExampleMonodromyStatement
public import RestartedCG.MonodromyPerturbation
public import RestartedCG.ProjectorExponential

@[expose] public section


open Set NormedSpace

namespace ForsytheCG

private theorem mulDyadic (u v : ℤ) :
    supplementDyadic u * supplementDyadic v = supplementDyadic (u+v) :=
  (zpow_add₀ (show (2 : ℝ) ≠ 0 by norm_num) _ _).symm

theorem prescribedMonodromyComparison : PrescribedMonodromyComparison := by
  intro A _ _ _ J P ω T E X hT hT₂ hSum hJP hPprod hP hE hX₀ hODE hBound
  let C := supplementDyadic 18100009
  let ε := supplementDyadic (-300000000)
  have hC : 0 < C := zpow_pos (by norm_num) _
  have hε : 0 < ε := zpow_pos (by norm_num) _
  have hV (t : ℝ) (ht : t ∈ Icc 0 T) : ‖exp (t • J)‖ ≤ C := by
    have hEq : (t : ℂ) • J = t • J := rfl
    rw [← hEq]
    exact (prescribedComparisonGrowth A J P ω hSum hJP hPprod hP).1 t ⟨ht.1, ht.2.trans hT₂.le⟩
  have hSmall : C * ε * T ≤ 1 / 2 := by
    calc
      _ ≤ C * ε * 2 := mul_le_mul_of_nonneg_left hT₂.le (mul_nonneg hC.le hε.le)
      _ = supplementDyadic (-281899990) := by
        dsimp only [C, ε]
        rw [show (2 : ℝ) = supplementDyadic 1 from (zpow_one _).symm, mulDyadic, mulDyadic]
        norm_num
      _ ≤ supplementDyadic (-1) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = _ := by norm_num [supplementDyadic]
  have hDiff := (monodromyPerturbation A J E X T C ε hT hC.le hε.le hSmall hE hX₀ hODE hV hBound).2.2
  have hRate : ‖X T - exp (T • J)‖ < 4 * C ^ 2 * ε := by
    apply hDiff.trans_lt
    calc
      2 * C ^ 2 * ε * T < 2 * C ^ 2 * ε * 2 :=
        mul_lt_mul_of_pos_left hT₂ (by positivity)
      _ = _ := by ring
  refine ⟨hRate, hRate.trans ?_⟩
  calc
    4 * C ^ 2 * ε = supplementDyadic (-263799980) := by
      dsimp only [C, ε]
      rw [show (4 : ℝ) = supplementDyadic 2 by norm_num [supplementDyadic], pow_two]
      simp only [mulDyadic]
      norm_num
    _ < _ := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)

end ForsytheCG
