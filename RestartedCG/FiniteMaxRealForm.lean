module

public import RestartedCG.FiniteMaxRealFormStatement

@[expose] public section


namespace ForsytheCG

theorem finiteMaxRealForm : FiniteMaxRealForm := by
  intro n I Re C
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x
    funext i
    exact Complex.ofReal_re (x i)
  · intro x
    funext i
    exact Complex.conj_ofReal (x i)
  · intro z hz
    funext i
    have he := congrFun hz i
    change (starRingEnd ℂ) (z i) = z i at he
    have hi : -(z i).im = (z i).im := congrArg Complex.im he
    change (↑(z i).re : ℂ) = z i
    apply Complex.ext
    · exact Complex.ofReal_re _
    · rw [Complex.ofReal_im]
      linarith
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2
    intro i
    change ‖(↑(x i) : ℂ)‖ ≤ ‖x‖
    rw [Complex.norm_real]
    exact norm_le_pi_norm x i
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [one_mul]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2
    intro i
    change ‖(z i).re‖ ≤ ‖z‖
    exact (Complex.abs_re_le_norm (z i)).trans (norm_le_pi_norm z i)
  · intro a z
    funext i
    exact map_mul (starRingEnd ℂ) a (z i)

end ForsytheCG
